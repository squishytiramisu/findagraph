use std::env;
use findagraph::adaptive::Constraint;
use findagraph::cli::{format_result, parse_spec, tokenize};
use findagraph::conjecture::{find_formula_counterexample, find_min_n, format_conjecture, ConjectureOutcome};
use findagraph::cospectral::smallest_cospectral_connected_pair;
use findagraph::bits::Bits;
use findagraph::cat::kind_search::{find_structure, KindQuery};
use findagraph::cat::structure::{Kind, Structure};
use findagraph::cat::functor::FUNCTORS;
use findagraph::cat::parameter::{Applied, Value};
use findagraph::cat::{evaluate, listed_name, parameters, resolve_for};
use findagraph::formula::{parse_formula_for, FormulaConstraint, Subject};
use findagraph::graph::{check_vertex_count, BitGraph, Graph, MAX_VERTICES};
use findagraph::graph6::{decode_graph6, encode_graph6, graph6_vertex_count};
use findagraph::joint;
use findagraph::portfolio::{find, Answer, Query};
use findagraph::propagator::{check_feasibility, check_feasibility_with};
use findagraph::query_planner::{compile_plan, explain_plan};
use findagraph::registry::{all_properties, list_by_category, PropertyKind};
use findagraph::schema::{SearchResult, Spec};
use findagraph::search::{solve, solve_on_threads, verify_spec};
use findagraph::snark::{chromatic_index, find_snark, is_bridgeless};
use findagraph::spectral::{optimize_spectral_gap_regular, spectral_gap};
use findagraph::theory::requirement;
use findagraph::topology::{hamiltonian_path_between, is_k_vertex_connected, is_planar, tutte_fragment, tutte_graph};
use findagraph::with_row_type;
use findagraph::witness::{chromatic_number, clique_number, find_ramsey_witness, independence_number, mycielski};

fn run_bench() {
    let cases = vec![
        ("B1: n=12, 3-regular, connected, bipartite", Spec {
            n: 12, regular: Some(3), connected: true, bipartite: true, ..Default::default()
        }, 50_000, 42),
        ("B2: n=10, m=17, planar, bipartite (expect UNSAT)", Spec {
            n: 10, m: Some(17), planar: true, bipartite: true, ..Default::default()
        }, 1_000, 42),
        ("B3: n=14, 3-regular, connected, triangle-free, girth >= 5", Spec {
            n: 14, regular: Some(3), connected: true, triangle_free: true, min_girth: Some(5), ..Default::default()
        }, 200_000, 123),
        ("B4: n=12, diameter=2, max_degree=4, triangle-free", Spec {
            n: 12, connected: true, triangle_free: true, exact_diameter: Some(2), max_degree: Some(4), ..Default::default()
        }, 300_000, 777),
    ];

    for (name, spec, iters, seed) in cases {
        println!("=== {} ===", name);
        println!("{}\n", format_result(&solve::<u128>(&spec, iters, seed)));
    }

    // B5: Mycielski / Grötzsch graph (reference construction: n=11, omega=2, chi=4)
    let mut c5 = BitGraph::empty(5);
    for i in 0..5 {
        c5.add_edge(i, (i + 1) % 5);
    }
    let grotzsch = mycielski(&c5);
    println!("=== B5: n=11, chi=4, omega=2 [reference construction: Mycielski(C5)] ===");
    println!("FOUND: n={}, m={}, omega={}, chi={}\n",
        grotzsch.n(), grotzsch.m(), clique_number(&grotzsch), chromatic_number(&grotzsch));

    // B6: Spectral gap maximization (n=12, 3-regular)
    println!("=== B6: n=12, 3-regular, maximize spectral gap [spectral optimizer] ===");
    if let Some((g, gap)) = optimize_spectral_gap_regular::<u128>(12, 3, 2_000, 42) {
        println!("FOUND: n={}, m={}, connected={}, spectral_gap={:.4} (verify={:.4})\n",
            g.n(), g.m(), g.is_connected(), gap, spectral_gap(&g));
    }

    // B7: Snark (n=10, cubic, bridgeless, chi'=4)
    println!("=== B7: n=10, cubic, bridgeless, chi'=4 [snark search] ===");
    if let Some(g) = find_snark::<u128>(10, 50_000, 42) {
        println!("FOUND: n={}, m={}, bridgeless={}, girth={:?}, chi'={}\n",
            g.n(), g.m(), is_bridgeless(&g), g.girth(), chromatic_index(&g));
    }

    // B8: Smallest cospectral non-isomorphic connected pair
    println!("=== B8: Smallest cospectral non-isomorphic connected pair [pair search] ===");
    if let Some((n, a, b)) = smallest_cospectral_connected_pair(6, 20_000, 42) {
        println!("FOUND: n={}, m_a={}, m_b={}\n", n, a.m(), b.m());
    }

    // B9: Ramsey witness R(3,5) > 13 (n=13, omega<=2, alpha<=4)
    println!("=== B9: n=13, omega<=2, alpha<=4 [ramsey search] ===");
    if let Some(g) = find_ramsey_witness::<u128>(13, 2, 4, 200_000, 42) {
        println!("FOUND: n={}, m={}, omega={}, alpha={}\n",
            g.n(), g.m(), clique_number(&g), independence_number(&g));
    }

    // B10: Tait counterexample (reference construction: Tutte graph)
    println!("=== B10: Cubic, 3-connected, planar, non-Hamiltonian [reference construction: Tutte graph] ===");
    let tutte = tutte_graph();
    let frag = tutte_fragment();
    let frag_bc_ham = hamiltonian_path_between(&frag, 13, 14).is_some();
    println!("FOUND: n={}, m={}, 3-connected={}, planar={}, fragment_BC_ham_path={}\n",
        tutte.n(), tutte.m(), is_k_vertex_connected(&tutte, 3), is_planar(&tutte), frag_bc_ham);
}

/// Decide for all graphs up to a carving width whether one with given degrees avoids some cycle lengths.
fn run_cycle_closure(query: &str) {
    use findagraph::cat::cycle_closure::{decide, Decision, Limits, Question};
    let tokens = tokenize(query);
    let (mut wanted, mut numbers, mut limits) = (Vec::new(), Vec::new(), Limits::default());
    for &token in &tokens {
        let is_known = ["no_cycles=", "min_degree=", "max_degree=", "regular=", "cubic"].iter().any(|k| token.starts_with(k));
        if is_known {
            wanted.push(token);
        } else if let Some(size) = token.strip_prefix("memory=") {
            let megabytes: usize = size.parse().unwrap_or_else(|_| usage_error("memory= needs a whole number of megabytes"));
            limits.memory = megabytes.saturating_mul(1 << 20);
        } else {
            numbers.push(token.parse::<u64>().unwrap_or_else(|_| usage_error(&format!("--closure does not know '{token}'"))));
        }
    }
    let width = match numbers[..] {
        [width] => width as usize,
        [width, joins] => {
            limits.joins = joins;
            width as usize
        }
        _ => usage_error("--closure no_cycles=<lengths> requires <width>"),
    };
    let mut spec = parse_spec(&format!("n=0 {}", wanted.join(" "))).unwrap_or_else(|e| usage_error(&e));
    let Some(min_degree) = spec.regular.or(spec.min_degree) else {
        usage_error("--closure no_cycles=<lengths> requires regular=<d> or min_degree=<d>")
    };
    if spec.regular.is_some() && (spec.min_degree.is_some() || spec.max_degree.is_some()) {
        usage_error("regular= already gives all degrees");
    }
    spec.no_cycles.sort_unstable();
    spec.no_cycles.dedup();
    let question =
        Question { lengths: spec.no_cycles.clone(), min_degree, max_degree: spec.regular.or(spec.max_degree), width };
    let report = decide(&question, limits).unwrap_or_else(|e| usage_error(&e));
    let (degrees, lengths) = (question.degrees(), question.any_length());
    match report.decision {
        Decision::Smallest { n, edges } => {
            spec.n = n;
            spec.connected = true;
            with_row_type!(n, B => {
                let mut graph = Graph::<B>::empty(n);
                edges.iter().for_each(|&(u, v)| { graph.add_edge(u, v); });
                let certificates = verify_spec(&graph, &spec);
                assert!(certificates.iter().all(|c| c.satisfied) && graph.m() == edges.len(), "a wrong graph: {certificates:?}");
                let graph6 = encode_graph6(&graph);
                println!("{}", format_result(&SearchResult::Found { graph, certificates }));
                println!("graph6: {graph6}");
            });
            println!("Smallest: every graph with carving width at most {width}, {degrees} and no cycle of length {lengths} has at least {n} vertices.");
        }
        Decision::None { largest } => {
            println!("Status: None, of any size");
            println!("Every graph with carving width at most {width} and {degrees} has a cycle of length {lengths}.");
            println!("Largest piece kept: {largest} vertices");
        }
        Decision::Undecided { none_up_to, reason } => {
            println!("Status: Undecided, stopped by {reason}");
            println!("Every graph with carving width at most {width}, {degrees} and no cycle of length {lengths} has at least {} vertices.", none_up_to + 1);
        }
    }
    println!("Pieces by open edges: {:?}, after {} joins", report.pieces, report.joins);
}

/// Decide a question for all graphs up to a carving width at once.
fn run_closure(args: &[String]) {
    if args.first().is_some_and(|a| a.starts_with("no_cycles=")) {
        return run_cycle_closure(&args.join(" "));
    }
    use findagraph::cat::multipole::{BergeFulkerson, FanRaspaud, FourCover};
    use findagraph::cat::multipole_closure::{close, Closure, FiveCycleDoubleCover, PetersenColouring, ThreeEdgeColouring};
    let [name, width, rest @ ..] = args else { usage_error("--closure requires <labelling> <width>, or no_cycles=<lengths> <width> and degrees") };
    let width = width.parse().unwrap_or_else(|_| usage_error("the width needs a whole number"));
    let joins = rest.first().map_or(u64::MAX, |x| x.parse().unwrap_or_else(|_| usage_error("joins needs a whole number")));
    let closure = match name.as_str() {
        "three_edge_colouring" => close(&ThreeEdgeColouring, width, joins),
        "four_cover" => close(&FourCover, width, joins),
        "fan_raspaud" => close(&FanRaspaud, width, joins),
        "berge_fulkerson" => close(&BergeFulkerson, width, joins),
        "petersen_colouring" => close(&PetersenColouring, width, joins),
        "five_cycle_double_cover" => close(&FiveCycleDoubleCover, width, joins),
        _ => usage_error(
            "the labelling is one of three_edge_colouring, four_cover, fan_raspaud, berge_fulkerson, five_cycle_double_cover, petersen_colouring",
        ),
    };
    match closure.unwrap_or_else(|e| usage_error(&e)) {
        Closure::Complete { pieces, joins } => {
            println!("Every bridgeless cubic graph with carving width at most {width} has a {name} labelling.");
            println!("Pieces by open edges: {pieces:?}, after {joins} joins");
        }
        Closure::Counterexample(edges) => println!("No {name} labelling, and no bridge: {edges:?}"),
        Closure::Stopped { pieces, joins } => {
            println!("Not decided after {joins} joins. Pieces by open edges so far: {pieces:?}");
        }
    }
}

fn usage_error(msg: &str) -> ! {
    eprintln!("Query error: {}", msg);
    eprintln!("Usage: findagraph [--bench | --list-props | --eval <graph6> <prop1,prop2,...> | --structure \"<kind> <n>: <cells>\" <prop1,prop2,...> | --formula <n> <formula> | --combination <name=value,...> | --find-kind <kind> <n> <formula> [labels=<lo>..<hi>] [cells=<m>] | --conjecture <min_n> <max_n> <assume_query> --claim <formula> | --explain <query> | --closure <labelling> <width> [<joins>] | --closure no_cycles=<k>+<k>+... <width> (regular=<d> | min_degree=<d> [max_degree=<d>]) [memory=<megabytes>] [<joins>] | --adaptive <query> | --min-n <min> <max> <query> | <query>]");
    std::process::exit(1);
}

/// How long and how widely to search for the graph of a query, and the query without that.
struct SearchOptions {
    query: String,
    steps: usize,
    seed: u64,
    threads: usize,
}

impl SearchOptions {
    /// Take `steps=`, `seed=` and `threads=` out of a query.
    fn take(query: &str) -> Self {
        let mut out = SearchOptions { query: String::new(), steps: 300_000, seed: 42, threads: 1 };
        for token in tokenize(query) {
            let number = |text: &str| {
                text.parse::<u64>().unwrap_or_else(|_| usage_error(&format!("'{token}' needs a whole number")))
            };
            match token.split_once('=') {
                Some(("steps", value)) => out.steps = number(value) as usize,
                Some(("seed", value)) => out.seed = number(value),
                Some(("threads", value)) => out.threads = (number(value) as usize).clamp(1, 256),
                _ => {
                    out.query.push_str(&token);
                    out.query.push(' ');
                }
            }
        }
        out
    }
}

/// Exit with a clear error if `n` is larger than the solver supports.
fn require_vertex_count(n: usize) {
    check_vertex_count(n).unwrap_or_else(|e| usage_error(&e));
}

fn inject_n_if_missing(raw_query: &str, n: usize) -> String {
    let has_n = raw_query
        .split(|c: char| c.is_whitespace() || c == ',')
        .any(|tok| tok.starts_with("n="));
    if has_n {
        raw_query.to_string()
    } else {
        format!("n={n} {raw_query}")
    }
}

fn run_eval<B: Bits>(graph6: &str, raw_props: &str) {
    let g: Graph<B> =
        decode_graph6(graph6).unwrap_or_else(|e| usage_error(&format!("invalid graph6: {e}")));
    print_values(&Structure::from_graph(&g), raw_props);
}

/// Print the value of every property in the list.
fn print_values(s: &Structure, raw_props: &str) {
    for prop in split_props(raw_props) {
        let (name, kind) = resolve_for(s.kind, prop).unwrap_or_else(|e| usage_error(&e));
        let value = match kind {
            PropertyKind::Numeric => s.num(&name).map(|x| x.to_string()),
            PropertyKind::Boolean => s.flag(&name).map(|b| b.to_string()),
        };
        let value = value.unwrap_or_else(|| {
            let too_large = Applied::parse(&name).is_ok_and(|a| evaluate(s, &a) == Some(Value::TooLarge));
            if too_large { "too large to compute" } else { "undefined" }.to_string()
        });
        println!("{prop} = {value}");
    }
}

/// Split a list at commas that are not inside parentheses, as in `num_colorings(line(G),3),size`.
fn split_props(raw: &str) -> Vec<&str> {
    let mut depth = 0;
    raw.split(|c| {
        depth += i32::from(c == '(') - i32::from(c == ')');
        c == ',' && depth == 0
    })
    .map(str::trim)
    .filter(|s| !s.is_empty())
    .collect()
}

fn run_structure(text: &str, raw_props: &str) {
    let s = Structure::parse(text).unwrap_or_else(|e| usage_error(&format!("invalid structure: {e}")));
    print_values(&s, raw_props);
}

fn run_find_kind(args: &[String]) {
    let kind = Kind::from_name(&args[0]).unwrap_or_else(|| {
        usage_error(&format!("unknown kind '{}'; use one of {}", args[0], Kind::ALL.map(Kind::name).join(", ")))
    });
    let n: usize = args[1].parse().unwrap_or_else(|_| usage_error("invalid <n> vertex count"));
    require_vertex_count(n);
    let is_option = |a: &&String| a.starts_with("labels=") || a.starts_with("cells=");
    let formula: Vec<&str> = args[2..].iter().filter(|a| !is_option(a)).map(String::as_str).collect();
    let formula = parse_formula_for(kind, &formula.join(" "))
        .unwrap_or_else(|e| usage_error(&format!("invalid formula: {e}")));
    let mut query = KindQuery::new(kind, n, formula);
    for option in args[2..].iter().filter(is_option) {
        if let Some(m) = option.strip_prefix("cells=") {
            query.cells = Some(m.parse().unwrap_or_else(|_| usage_error("cells= needs a whole number")));
        } else if let Some((lo, hi)) = option.strip_prefix("labels=").and_then(|r| r.split_once("..")) {
            match (lo.parse(), hi.parse()) {
                (Ok(lo), Ok(hi)) => query.labels = (lo, hi),
                _ => usage_error("labels= needs two whole numbers, e.g. labels=0..3"),
            }
        } else {
            usage_error("labels= needs a range, e.g. labels=0..3");
        }
    }
    let res = find_structure(&query);
    if let Some(reason) = &res.refusal {
        println!("Status: NotSearched");
        println!("Reason: {reason}");
        return;
    }
    println!("Status: {}", if res.found { "Found" } else { "BudgetExhausted" });
    println!("Iterations: {}", res.iterations);
    println!("Structure: {}", res.structure);
    println!("Certificates:");
    for c in &res.certificates {
        let tag = if c.satisfied { "PASS" } else { "FAIL" };
        println!("  - [{tag}] {}: {}", c.property, c.evidence);
    }
}

fn run_formula<B: Bits>(n: usize, fcs: Vec<FormulaConstraint>) {
    let formulas: Vec<_> = fcs.iter().map(|c| requirement(c.expr().clone())).collect();
    let constraints: Vec<Box<dyn Constraint<B>>> =
        fcs.into_iter().map(|c| Box::new(c) as Box<dyn Constraint<B>>).collect();
    let spec = Spec { n, ..Default::default() };
    let answer = find(&Query { constraints: &constraints, spec: &spec, formulas: &formulas, steps: 200_000, seed: 42, stop: None });
    let (found, graph, steps) = match answer {
        Answer::Impossible(refusal) => {
            println!("{}", format_result(&refusal));
            return;
        }
        Answer::Found { graph, steps, .. } => (true, graph, steps),
        Answer::NotFound { graph, steps, .. } => (false, graph, steps),
    };
    println!("Status: {}", if found { "Found" } else { "BudgetExhausted" });
    println!("Iterations: {steps}");
    println!("Graph: n={}, m={}, degrees={:?}", graph.n(), graph.m(), graph.degrees());
    println!("graph6: {}", encode_graph6(&graph));
    println!("Certificates:");
    for c in constraints.iter().map(|c| c.verify(&graph)) {
        let tag = if c.satisfied { "PASS" } else { "FAIL" };
        println!("  - [{tag}] {}: {}", c.property, c.evidence);
    }
}

fn run_conjecture<B: Bits>(min_n: usize, max_n: usize, spec: &Spec, claim: &str) {
    let search = find_formula_counterexample::<B>(min_n, max_n, spec, claim, 100_000, 42)
        .unwrap_or_else(|e| usage_error(&format!("invalid claim formula: {e}")));
    print!("{}", format_conjecture(&search.outcome));
    if let ConjectureOutcome::Counterexample { graph, .. } = &search.outcome {
        println!("graph6: {}", encode_graph6(graph));
    } else if let Some(reason) = &search.undefined_reason {
        println!(
            "  note: the claim was undefined in {} checks, which were skipped (first reason: {reason})",
            search.undefined_checks
        );
    }
}

fn run_min_n<B: Bits>(min_n: usize, max_n: usize, spec: &Spec) {
    match find_min_n::<B>(min_n, max_n, spec, 100_000, 42) {
        Some((n, res)) => {
            println!("MIN_N={n}");
            println!("{}", format_result(&res));
        }
        None => {
            println!("NO_GRAPH_FOUND in range [{min_n}, {max_n}]");
        }
    }
}

fn main() {
    // Exact solvers recurse once per vertex with vertex sets on the stack, which overflows the
    // default stack on large graphs. The memory is only reserved, not used, until it is needed.
    #[cfg(target_pointer_width = "64")]
    const STACK_BYTES: usize = 4 << 30;
    #[cfg(not(target_pointer_width = "64"))]
    const STACK_BYTES: usize = 64 << 20;

    let handle = std::thread::Builder::new()
        .stack_size(STACK_BYTES)
        .spawn(run)
        .expect("start solver thread");
    if handle.join().is_err() {
        // The panic message is already printed.
        std::process::exit(101);
    }
}

fn run() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || (args.len() == 1 && args[0] == "--bench") {
        run_bench();
        return;
    }

    if args[0] == "--list-props" {
        for (cat, props) in list_by_category() {
            println!("[{}] ({})", cat, props.len());
            for p in props {
                println!("  {p}");
            }
        }
        println!("Total: {} properties", all_properties().len());
        println!();
        println!("Constructions, for use inside a property, as in chromatic_number(line(G)):");
        for (name, _, description) in FUNCTORS {
            println!("  {name}(G): {description}");
        }
        println!();
        println!("Other kinds of graphs (--structure, --find-kind). Properties above apply to their simple graph.");
        for kind in Kind::ALL.into_iter().filter(|&k| k != Kind::Simple) {
            let own: Vec<_> = parameters().filter(|p| p.kind == kind).collect();
            println!("[{}] ({})", kind.name(), own.len());
            for p in own {
                println!("  {}", listed_name(p));
            }
        }
        return;
    }

    if args[0] == "--eval" {
        if args.len() < 3 {
            usage_error("--eval requires <graph6> <prop1,prop2,...>");
        }
        let n = graph6_vertex_count(&args[1])
            .unwrap_or_else(|e| usage_error(&format!("invalid graph6: {e}")));
        require_vertex_count(n);
        with_row_type!(n, B => run_eval::<B>(&args[1], &args[2..].join(",")));
        return;
    }

    if args[0] == "--closure" {
        run_closure(&args[1..]);
        return;
    }

    if args[0] == "--combination" {
        if args.len() < 2 {
            usage_error("--combination requires <name=value,...>");
        }
        let answer = joint::parse_values(&args[1..].join(",")).and_then(|values| joint::explain(&values));
        println!("{}", answer.unwrap_or_else(|e| usage_error(&e)));
        return;
    }

    if args[0] == "--structure" {
        if args.len() < 3 {
            usage_error("--structure requires <structure> <prop1,prop2,...>");
        }
        run_structure(&args[1], &args[2..].join(","));
        return;
    }

    if args[0] == "--find-kind" {
        if args.len() < 4 {
            usage_error("--find-kind requires <kind> <n> <formula>");
        }
        run_find_kind(&args[1..]);
        return;
    }

    if args[0] == "--formula" {
        if args.len() < 3 {
            usage_error("--formula requires <n> <formula>");
        }
        let n: usize = args[1].parse().unwrap_or_else(|_| usage_error("invalid <n> vertex count"));
        let formula_str = args[2..].join(" ");
        let fcs = FormulaConstraint::split_conjuncts(&formula_str)
            .unwrap_or_else(|e| usage_error(&format!("invalid formula: {e}")));
        if n > MAX_VERTICES {
            // Impossibility proofs hold at any size.
            let requirements: Vec<_> = fcs.iter().map(|c| requirement(c.expr().clone())).collect();
            if let Some(refusal) = check_feasibility_with(&Spec { n, ..Default::default() }, &requirements) {
                println!("{}", format_result(&refusal));
                return;
            }
        }
        require_vertex_count(n);
        with_row_type!(n, B => run_formula::<B>(n, fcs));
        return;
    }

    if args[0] == "--conjecture" {
        if args.len() < 6 {
            usage_error("--conjecture requires <min_n> <max_n> <assume_query> --claim <formula>");
        }
        let min_n: usize = args[1].parse().unwrap_or_else(|_| usage_error("invalid <min_n> vertex count"));
        let max_n: usize = args[2].parse().unwrap_or_else(|_| usage_error("invalid <max_n> vertex count"));
        require_vertex_count(min_n.max(max_n));
        let claim_pos = args[3..]
            .iter()
            .position(|a| a == "--claim")
            .map(|p| p + 3)
            .unwrap_or_else(|| usage_error("--conjecture requires --claim <formula>"));
        let raw_assume = args[3..claim_pos].join(" ");
        let claim_str = args[claim_pos + 1..].join(" ");
        if raw_assume.trim().is_empty() || claim_str.trim().is_empty() {
            usage_error("--conjecture requires non-empty <assume_query> and <formula>");
        }
        let assume_query = inject_n_if_missing(&raw_assume, min_n);
        let spec = parse_spec(&assume_query).unwrap_or_else(|e| usage_error(&e));
        with_row_type!(max_n, B => run_conjecture::<B>(min_n, max_n, &spec, &claim_str));
        return;
    }

    if args[0] == "--min-n" {
        if args.len() < 4 {
            usage_error("--min-n requires <min> <max> <query>");
        }
        let min_n: usize = args[1].parse().unwrap_or_else(|_| usage_error("invalid <min> vertex count"));
        let max_n: usize = args[2].parse().unwrap_or_else(|_| usage_error("invalid <max> vertex count"));
        require_vertex_count(min_n.max(max_n));
        let raw_query = args[3..].join(" ");
        let query = inject_n_if_missing(&raw_query, min_n);
        let spec = parse_spec(&query).unwrap_or_else(|e| usage_error(&e));
        with_row_type!(max_n, B => run_min_n::<B>(min_n, max_n, &spec));
        return;
    }

    let explain_only = args[0] == "--explain";
    let adaptive_mode = args[0] == "--adaptive";
    let query = if explain_only || adaptive_mode {
        args[1..].join(" ")
    } else {
        args.join(" ")
    };

    let options = SearchOptions::take(&query);
    match parse_spec(&options.query) {
        Ok(spec) => {
            // Impossibility proofs hold at any size, so only reject sizes that need a search.
            if spec.n > MAX_VERTICES && check_feasibility(&spec).is_none() {
                require_vertex_count(spec.n);
            }
            if explain_only || adaptive_mode {
                println!("{}", explain_plan(&compile_plan(&spec)));
            }
            if explain_only {
                return;
            }
            if adaptive_mode {
                println!();
            }
            with_row_type!(spec.n.min(MAX_VERTICES), B => {
                println!("{}", format_result(&solve_on_threads::<B>(&spec, options.steps, options.seed, options.threads)))
            });
        }
        Err(err) => usage_error(&err),
    }
}
