//! Compares the compositional engine with values that an independent brute-force program computed
//! for every graph with at most 7 vertices (`tests/data/oracle_graphs_up_to_7.tsv`).

use findagraph::cat::parameter::{Applied, Value};
use findagraph::cat::structure::{Kind, Structure};
use findagraph::cat::{evaluate, find, parameters};

const ORACLE: &str = include_str!("data/oracle_graphs_up_to_7.tsv");

/// Column of the table, and the property that it lists.
const COLUMNS: &[(&str, &str)] = &[
    ("tw", "treewidth"),
    ("pw", "pathwidth"),
    ("cutw", "cutwidth"),
    ("lrw", "linear_rank_width"),
    ("carvw", "carving_width"),
    ("rw", "rank_width"),
    ("brw", "branchwidth"),
    ("td", "treedepth"),
    ("bw", "bandwidth"),
    ("tww", "twin_width"),
    ("pm", "num_perfect_matchings"),
    ("hosoya", "num_matchings"),
    ("mersim", "num_independent_sets"),
    ("col2", "num_colorings(2)"),
    ("col3", "num_colorings(3)"),
    ("col4", "num_colorings(4)"),
    ("col5", "num_colorings(5)"),
    ("acyc", "num_acyclic_orientations"),
    ("flow2", "num_flows(2)"),
    ("flow3", "num_flows(3)"),
    ("flow4", "num_flows(4)"),
    ("flow5", "num_flows(5)"),
    ("flow6", "num_flows(6)"),
    ("flownum", "flow_number"),
    ("T11", "tutte(1,1)"),
    ("T12", "tutte(1,2)"),
    ("T21", "tutte(2,1)"),
    ("T02", "tutte(0,2)"),
    ("lpath_e", "longest_path"),
    ("indpath_e", "longest_induced_path"),
    ("indcycle", "longest_induced_cycle"),
    ("gt", "total_domination_number"),
    ("gc", "connected_domination_number"),
    ("gi", "independent_domination_number"),
    ("roman", "roman_domination_number"),
    ("gamma", "k_domination_number(1)"),
    ("dom2", "k_domination_number(2)"),
    ("edgedom", "edge_domination_number"),
    ("indmatch", "induced_matching_number"),
    ("domatic", "domatic_number"),
    ("zf", "zero_forcing_number"),
    ("powdom", "power_domination_number"),
    ("geodetic", "geodetic_number"),
    ("hull", "hull_number"),
    ("metdim", "metric_dimension"),
    ("strongmd", "strong_metric_dimension"),
    ("burn", "burning_number"),
    ("cop", "cop_number"),
    ("maxcut", "max_cut"),
    ("bisec", "bisection_width"),
    ("cheeger", "cheeger_constant"),
    ("tough", "toughness"),
    ("vint", "vertex_integrity"),
    ("cycedge", "cyclic_edge_connectivity"),
    ("oct", "odd_cycle_transversal"),
    ("chisq", "square_chromatic_number"),
    ("achi", "acyclic_chromatic_number"),
    ("chicirc", "circular_chromatic_number"),
    ("strongci", "strong_chromatic_index"),
    ("chitot", "total_chromatic_number"),
];

/// The value in a cell of the table, or `None` if the cell is empty.
fn expected(cell: &str) -> Option<Value> {
    Some(match cell {
        "" | "-" => return None,
        // The table gives complete graphs infinite toughness; the catalog leaves them out.
        "undef" | "inf" => Value::Undefined,
        _ => match cell.split_once('/') {
            Some((a, b)) => Value::Num(a.parse::<f64>().unwrap() / b.parse::<f64>().unwrap()),
            None => Value::Num(cell.parse().unwrap()),
        },
    })
}

fn same(a: Value, b: Value) -> bool {
    match (a, b) {
        (Value::Num(x), Value::Num(y)) => (x - y).abs() <= 1e-9 * y.abs().max(1.0),
        _ => a == b,
    }
}

fn check(rows: &[&str], header: &[&str]) {
    let at = |name: &str| header.iter().position(|h| *h == name).unwrap();
    let columns: Vec<(usize, Applied)> = COLUMNS
        .iter()
        .map(|(column, name)| (at(column), Applied::parse(name).unwrap()))
        .filter(|(_, a)| find(Kind::Simple, &a.base).is_some())
        .collect();
    let lengths = Applied::parse("num_cycle_lengths").unwrap();
    let circumference = Applied::parse("circumference").unwrap();
    for row in rows {
        let cells: Vec<&str> = row.split('\t').collect();
        let ends: Vec<usize> = cells[at("edges")].split_whitespace().map(|x| x.parse().unwrap()).collect();
        let g = Structure::simple(cells[at("n")].parse().unwrap(), ends.chunks(2).map(|e| (e[0], e[1])));
        for (column, name) in &columns {
            let Some(want) = expected(cells[*column]) else { continue };
            let got = evaluate(&g, name).unwrap();
            assert!(same(got, want), "{name} of n={} edges {ends:?}: got {got:?}, expected {want:?}", g.n);
        }
        let cycles: Vec<f64> = cells[at("cycles")].split(',').filter_map(|x| x.parse().ok()).collect();
        if find(Kind::Simple, "circumference").is_some() {
            let want = cycles.last().map_or(Value::Undefined, |&x| Value::Num(x));
            assert_eq!(evaluate(&g, &circumference).unwrap(), want, "circumference of {ends:?}");
            assert_eq!(evaluate(&g, &lengths).unwrap(), Value::Num(cycles.len() as f64), "cycle lengths of {ends:?}");
        }
    }
}

#[test]
fn values_match_brute_force_on_all_small_graphs() {
    let mut lines = ORACLE.lines();
    let header: Vec<&str> = lines.next().unwrap().split('\t').collect();
    // Unoptimized builds check all graphs up to 6 vertices and a sample of the others.
    let rows: Vec<&str> =
        lines.enumerate().filter(|(i, _)| !cfg!(debug_assertions) || *i < 208 || i % 12 == 0).map(|(_, l)| l).collect();
    let workers = std::thread::available_parallelism().map_or(4, |k| k.get());
    std::thread::scope(|scope| {
        for w in 0..workers {
            let part: Vec<&str> = rows.iter().copied().skip(w).step_by(workers).collect();
            let header = &header;
            scope.spawn(move || check(&part, header));
        }
    });
}

#[test]
fn parameter_tables_are_consistent() {
    let mut seen = std::collections::HashSet::new();
    for p in parameters() {
        assert!(seen.insert((p.kind, p.name)), "{} is listed twice", p.name);
        assert_eq!(p.accepts.is_empty(), p.example.is_empty(), "{}", p.name);
        assert!(p.description.ends_with('.') && !p.label.is_empty() && !p.group.is_empty(), "{}", p.name);
        let applied = Applied::parse(&findagraph::cat::listed_name(p)).unwrap();
        for n in 0..4 {
            let value = evaluate(&Structure::empty(p.kind, n), &applied);
            let value = value.unwrap_or_else(|| panic!("{} rejects its own example", p.name));
            match value {
                Value::Num(_) => assert!(!p.boolean, "{}", p.name),
                Value::Flag(_) => assert!(p.boolean, "{}", p.name),
                _ => {}
            }
        }
    }
}
