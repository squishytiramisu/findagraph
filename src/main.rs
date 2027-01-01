use std::env;
use findagraph::search::constraints::Constraint;
use findagraph::query::text::{format_result, parse_spec, tokenize};
use findagraph::search::conjecture::{find_counterexample, find_min_n};
use findagraph::graph::isomorphism::smallest_cospectral_connected_pair;
use findagraph::graph::bits::Bits;
use findagraph::cat::kind_search::{find_structure, KindQuery};
use findagraph::cat::structure::{Kind, Structure};
use findagraph::cat::functor::FUNCTORS;
use findagraph::cat::parameter::{Applied, Value};
use findagraph::cat::{evaluate, listed_name, parameters, resolve_for};
use findagraph::query::formula::{parse_formula_for, FormulaConstraint, Subject};
use findagraph::graph::{check_vertex_count, Graph, MAX_VERTICES};
use findagraph::graph::graph6::{decode_graph6, encode_graph6, graph6_vertex_count};
use findagraph::proof::joint;
use findagraph::search::portfolio::{find, Answer, Query};
use findagraph::proof::propagator::{check_feasibility, check_feasibility_with};
use findagraph::props::registry::{all_properties, list_by_category, PropertyKind};
use findagraph::query::spec::{Certificate, SearchResult, Spec};
use findagraph::search::{solve_on_threads, verify_spec};
use findagraph::proof::theory::requirement;
use findagraph::with_row_type;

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
    use findagraph::cat::multipole::closure::{close, Closure, FiveCycleDoubleCover, PetersenColouring, ThreeEdgeColouring};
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

const USAGE: &str = "\
Usage: findagraph <query>                      find a graph, or prove that there is none
       findagraph --formula <n> <formula>
       findagraph --min-n <min> <max> <query>  the smallest graph
       findagraph --conjecture <min_n> <max_n> <assumptions> --claim <formula>
       findagraph --cospectral <max_n>         the smallest two connected graphs with one spectrum
       findagraph --find-kind <kind> <n> <formula> [labels=<lo>..<hi>] [cells=<m>]
       findagraph --eval <graph6> <property,...>
       findagraph --structure \"<kind> <n>: <cells>\" <property,...>
       findagraph --combination <name=value,...>
       findagraph --closure <labelling> <width> [<joins>]
       findagraph --closure no_cycles=<k>+<k>+... <width> (regular=<d> | min_degree=<d> [max_degree=<d>])
                  [memory=<megabytes>] [<joins>]
       findagraph --list-props

A query is a list such as \"n=10, regular=3, girth>=5\". It can set steps=, seed= and threads=.";

fn usage_error(msg: &str) -> ! {
    eprintln!("Error: {msg}\n\n{USAGE}");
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
                    out.query.push_str(token);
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
    print_certificates(&res.certificates);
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
    print_certificates(&constraints.iter().map(|c| c.verify(&graph)).collect::<Vec<_>>());
}

fn run_conjecture<B: Bits>(min_n: usize, max_n: usize, spec: &Spec, claim: &str) {
    let search = find_counterexample::<B>(min_n, max_n, spec, claim, 100_000, 42)
        .unwrap_or_else(|e| usage_error(&format!("invalid claim formula: {e}")));
    match &search.counterexample {
        Some((graph, certificates)) => {
            println!("COUNTEREXAMPLE FOUND at n={}, m={}", graph.n(), graph.m());
            print_certificates(certificates);
            println!("graph6: {}", encode_graph6(graph));
        }
        None => println!("NO COUNTEREXAMPLE FOUND in n={min_n}..={max_n}"),
    }
    println!("Proved that there is none for n in {:?}", search.impossible);
    println!("No answer for n in {:?}", search.open);
    if let Some(reason) = &search.undefined {
        println!("The claim was undefined on some graphs: {reason}");
    }
}

fn run_cospectral(max_n: usize) {
    match smallest_cospectral_connected_pair(max_n, 20_000, 42) {
        Some((n, a, b)) => {
            println!("Cospectral and not isomorphic, n={n}, m={}", a.m());
            println!("graph6: {}", encode_graph6(&a));
            println!("graph6: {}", encode_graph6(&b));
        }
        None => println!("No pair was found with n <= {max_n}"),
    }
}

fn print_certificates(certificates: &[Certificate]) {
    println!("Certificates:");
    for c in certificates {
        let tag = if c.satisfied { "PASS" } else { "FAIL" };
        println!("  - [{tag}] {}: {}", c.property, c.evidence);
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

fn vertex_count(text: &str) -> usize {
    text.parse().unwrap_or_else(|_| usage_error(&format!("'{text}' is not a number of vertices")))
}

/// The smallest and largest number of vertices of a search over several.
fn vertex_range(args: &[String]) -> (usize, usize) {
    let [min_n, max_n, ..] = args else { usage_error("a smallest and a largest number of vertices are needed") };
    let (min_n, max_n) = (vertex_count(min_n), vertex_count(max_n));
    require_vertex_count(min_n.max(max_n));
    (min_n, max_n)
}

fn run() {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some((command, rest)) = args.split_first() else {
        println!("{USAGE}");
        return;
    };
    let needs = |count: usize| {
        if rest.len() < count {
            usage_error(&format!("{command} needs more arguments"));
        }
    };
    match command.as_str() {
        "--help" | "-h" => println!("{USAGE}"),
        "--list-props" => list_properties(),
        "--eval" => {
            needs(2);
            let n = graph6_vertex_count(&rest[0]).unwrap_or_else(|e| usage_error(&format!("invalid graph6: {e}")));
            require_vertex_count(n);
            with_row_type!(n, B => run_eval::<B>(&rest[0], &rest[1..].join(",")));
        }
        "--closure" => run_closure(rest),
        "--combination" => {
            needs(1);
            let answer = joint::parse_values(&rest.join(",")).and_then(|values| joint::explain(&values));
            println!("{}", answer.unwrap_or_else(|e| usage_error(&e)));
        }
        "--structure" => {
            needs(2);
            run_structure(&rest[0], &rest[1..].join(","));
        }
        "--find-kind" => {
            needs(3);
            run_find_kind(rest);
        }
        "--formula" => {
            needs(2);
            let n = vertex_count(&rest[0]);
            let conjuncts = FormulaConstraint::split_conjuncts(&rest[1..].join(" "))
                .unwrap_or_else(|e| usage_error(&format!("invalid formula: {e}")));
            if n > MAX_VERTICES {
                // Impossibility proofs hold at any size.
                let requirements: Vec<_> = conjuncts.iter().map(|c| requirement(c.expr().clone())).collect();
                if let Some(refusal) = check_feasibility_with(&Spec { n, ..Default::default() }, &requirements) {
                    println!("{}", format_result(&refusal));
                    return;
                }
            }
            require_vertex_count(n);
            with_row_type!(n, B => run_formula::<B>(n, conjuncts));
        }
        "--cospectral" => {
            needs(1);
            run_cospectral(vertex_count(&rest[0]));
        }
        "--conjecture" => {
            let (min_n, max_n) = vertex_range(rest);
            let (assumptions, claim) = match rest[2..].iter().position(|a| a == "--claim") {
                Some(at) => (rest[2..2 + at].join(" "), rest[3 + at..].join(" ")),
                None => usage_error("--conjecture needs --claim <formula>"),
            };
            if assumptions.trim().is_empty() || claim.trim().is_empty() {
                usage_error("--conjecture needs assumptions and a claim");
            }
            let spec = parse_spec(&inject_n_if_missing(&assumptions, min_n)).unwrap_or_else(|e| usage_error(&e));
            with_row_type!(max_n, B => run_conjecture::<B>(min_n, max_n, &spec, &claim));
        }
        "--min-n" => {
            needs(3);
            let (min_n, max_n) = vertex_range(rest);
            let query = inject_n_if_missing(&rest[2..].join(" "), min_n);
            let spec = parse_spec(&query).unwrap_or_else(|e| usage_error(&e));
            with_row_type!(max_n, B => run_min_n::<B>(min_n, max_n, &spec));
        }
        option if option.starts_with("--") => usage_error(&format!("unknown option {option}")),
        _ => {
            let options = SearchOptions::take(&args.join(" "));
            let spec = parse_spec(&options.query).unwrap_or_else(|e| usage_error(&e));
            // Impossibility proofs hold at any size, so only a search limits it.
            if spec.n > MAX_VERTICES && check_feasibility(&spec).is_none() {
                require_vertex_count(spec.n);
            }
            with_row_type!(spec.n.min(MAX_VERTICES), B => {
                println!("{}", format_result(&solve_on_threads::<B>(&spec, options.steps, options.seed, options.threads)))
            });
        }
    }
}

fn list_properties() {
    for (category, names) in list_by_category() {
        println!("[{category}] ({})", names.len());
        names.iter().for_each(|name| println!("  {name}"));
    }
    println!("Total: {} properties", all_properties().len());
    println!("\nConstructions, for use inside a property, as in chromatic_number(line(G)):");
    for (name, _, description) in FUNCTORS {
        println!("  {name}(G): {description}");
    }
    println!("\nOther kinds of graphs (--structure, --find-kind). Properties above apply to their simple graph.");
    for kind in Kind::ALL.into_iter().filter(|&k| k != Kind::Simple) {
        let own: Vec<_> = parameters().filter(|p| p.kind == kind).collect();
        println!("[{}] ({})", kind.name(), own.len());
        own.iter().for_each(|p| println!("  {}", listed_name(p)));
    }
}
