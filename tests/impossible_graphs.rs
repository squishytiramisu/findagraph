//! Keeps `docs/impossible-graphs.md` parseable, consistent with the parameter catalog, and free of
//! counterexamples: every test formula is evaluated on all graphs with up to 7 vertices and on some
//! larger ones.

use findagraph::query::formula::{eval_formula, parse_formula};
use findagraph::graph::BitGraph;
use findagraph::graph::graph6::decode_graph6;
use findagraph::proof::theory::{DIRECT_ROWS, ROWS_IN_CODE};
use findagraph::proof::theory_data::ROWS;
use std::collections::{HashMap, HashSet};

const DOC: &str = include_str!("../docs/impossible-graphs.md");
const CATALOG: &str = include_str!("../docs/graph-parameters.md");
const LEAN: &str = concat!(
    include_str!("../lean/Findagraph/Bounds.lean"),
    include_str!("../lean/Findagraph/SimpleGraph.lean"),
    include_str!("../lean/mathlib/Impossible/PowerRoman.lean"),
    include_str!("../lean/mathlib/Impossible/ConnectedRoman.lean"),
    include_str!("../lean/mathlib/Impossible/IndependentRoman.lean"),
    include_str!("../lean/mathlib/Impossible/Feedback.lean"),
    include_str!("../lean/mathlib/Impossible/TotalDomination.lean"),
    include_str!("../lean/mathlib/Impossible/ConnectedMatching.lean"),
    include_str!("../lean/mathlib/Impossible/Joint/MoreFacts.lean"),
);

/// One graph per isomorphism class, 1 to 7 vertices.
const SMALL: &str = include_str!("data/graphs_up_to_7.g6");

/// Larger graphs at or near the bounds in the list: name, tab, graph6.
const LARGE: &str = include_str!("data/larger_graphs.tsv");

/// Cells of every data row under a header that starts with `header`. `\|` is a literal pipe.
fn rows(doc: &str, header: &str) -> Vec<Vec<String>> {
    let mut out = Vec::new();
    let mut in_table = false;
    for line in doc.lines() {
        if line.starts_with(header) {
            in_table = true;
        } else if !line.starts_with('|') {
            in_table = false;
        } else if in_table && !line.starts_with("|---") {
            let line = line.replace("\\|", "\u{1}");
            let cells = line.trim_matches('|').split('|');
            out.push(cells.map(|c| c.trim().replace('\u{1}', "|")).collect());
        }
    }
    out
}

/// The tables people read: number, statement, reason, source.
fn statements() -> Vec<Vec<String>> {
    rows(DOC, "| # | No graph has")
}

/// Appendix A: number, parameters, depth, checked, lean, test, solver.
fn machine_rows() -> Vec<Vec<String>> {
    rows(DOC, "| # | parameters |")
}

fn formulas() -> Vec<(String, String)> {
    machine_rows()
        .into_iter()
        .filter(|r| r[5] != "-")
        .map(|r| (r[0].clone(), r[5].trim_matches('`').to_string()))
        .collect()
}

#[test]
fn both_lists_have_the_same_rows() {
    let numbers = |rows: Vec<Vec<String>>| -> Vec<usize> {
        let mut n: Vec<usize> =
            rows.iter().map(|r| r[0].parse().unwrap_or_else(|_| panic!("number: {r:?}"))).collect();
        n.sort_unstable();
        n
    };
    let read = numbers(statements());
    assert!(read.iter().copied().eq(1..=read.len()), "numbers must be 1..=n, each used once");
    assert_eq!(read, numbers(machine_rows()));
    assert!(DOC.contains(&format!("This page lists {} facts", read.len())), "wrong total in the introduction");
}

#[test]
fn rows_are_well_formed() {
    let references = rows(DOC, "| key |");
    let keys: HashSet<&str> = references.iter().map(|r| r[0].as_str()).collect();
    assert_eq!(keys.len(), references.len(), "duplicate reference key");
    let mut cited = HashSet::new();
    let mut proof_given = HashMap::new();
    for row in statements() {
        assert_eq!(row.len(), 4, "wrong column count: {row:?}");
        assert!(row.iter().all(|c| !c.is_empty()), "empty cell: {row:?}");
        proof_given.insert(row[0].clone(), row[3] == "Proof given");
        if row[3] != "Proof given" {
            assert!(keys.contains(row[3].as_str()), "row {} cites unknown reference '{}'", row[0], row[3]);
            cited.insert(row[3].clone());
        }
    }
    for key in keys {
        assert!(cited.contains(key) || DOC.contains(&format!("[{key}]")), "reference '{key}' is never cited");
    }

    let parameters: HashSet<String> = rows(CATALOG, "| # | id |").into_iter().map(|r| r[0].clone()).collect();
    for row in machine_rows() {
        assert_eq!(row.len(), 7, "wrong column count: {row:?}");
        for p in row[1].split(", ") {
            assert!(parameters.contains(p), "row {}: no parameter {p} in the catalog", row[0]);
        }
        assert!(["short", "theorem", "deep"].contains(&row[2].as_str()), "depth: {row:?}");
        let marks: Vec<&str> = row[3].split(", ").collect();
        assert!(marks.iter().all(|m| ["P", "S", "T7", "T8"].contains(m)), "marks: {row:?}");
        assert!(marks.contains(&if proof_given[&row[0]] { "P" } else { "S" }), "source and marks disagree: {row:?}");
        assert!(!marks.contains(&"T8") || row[5] != "-", "T8 needs a formula: {row:?}");
        for theorem in row[4].split(", ").filter(|t| *t != "-") {
            let declared = LEAN.lines().any(|l| {
                l.strip_prefix("theorem ")
                    .and_then(|rest| rest.strip_prefix(theorem))
                    .is_some_and(|rest| rest.starts_with([' ', ':']))
            });
            assert!(declared, "row {}: no Lean theorem '{theorem}'", row[0]);
        }
    }
}

#[test]
fn stated_check_counts_match_the_table() {
    let table = machine_rows();
    let count = |mark: &str| table.iter().filter(|r| r[3].split(", ").any(|m| m == mark)).count();
    for (mark, before) in [("P", "the argument is in the row"), ("T8", "without a counterexample"), ("T7", "found no counterexample")] {
        let line = DOC.lines().find(|l| l.starts_with(&format!("- **{mark}**"))).expect("mark is explained");
        let expected = format!("{before} ({} rows)", count(mark));
        assert!(line.contains(&expected), "the line on {mark} should say: {expected}");
    }
}

/// The solver's table holds the document's rows, word for word, and the `solver` column says which.
#[test]
fn solver_uses_the_rows_that_the_document_says() {
    let text: HashMap<String, (String, String)> =
        statements().into_iter().map(|r| (r[0].clone(), (r[1].clone(), r[2].clone()))).collect();
    let mut used: HashSet<String> = DIRECT_ROWS.iter().chain(&ROWS_IN_CODE).map(u16::to_string).collect();
    for row in ROWS {
        let number = row.number.to_string();
        let (statement, because) = &text[&number];
        assert_eq!((row.statement, row.because), (statement.as_str(), because.as_str()), "row {number}");
        assert!(used.insert(number), "row {} is listed twice", row.number);
    }
    for row in machine_rows() {
        assert_eq!(row[6], if used.contains(&row[0]) { "yes" } else { "-" }, "row {}", row[0]);
    }
    let stated = format!("The solver uses {} of the {} rows.", used.len(), text.len());
    assert!(DOC.contains(&stated), "the document should say: {stated}");

    let explained: HashSet<String> = rows(DOC, "| Rows | Missing parameter |")
        .iter()
        .flat_map(|r| r[0].split(", ").map(String::from).collect::<Vec<_>>())
        .collect();
    let unused: HashSet<String> = text.into_keys().filter(|n| !used.contains(n)).collect();
    assert_eq!(explained, unused);
}

#[test]
fn no_formula_has_a_counterexample() {
    let mut graphs: Vec<(&str, BitGraph)> = SMALL.lines().map(|g| (g, decode_graph6(g).unwrap())).collect();
    assert_eq!(graphs.len(), 1252);
    let named = LARGE.lines().map(|l| l.split_once('\t').expect("name and graph"));
    graphs.extend(named.map(|(name, g)| (name, decode_graph6(g).unwrap())));

    for (number, text) in formulas() {
        let formula = parse_formula(&text).unwrap_or_else(|e| panic!("row {number}: {e}"));
        let mut evaluated = 0;
        for (name, graph) in &graphs {
            match eval_formula(graph, &formula) {
                Ok(hit) => {
                    assert!(!hit, "row {number} has a counterexample: {name}");
                    evaluated += 1;
                }
                // The diameter of a disconnected graph is undefined, so such a row says nothing about it.
                Err(e) => assert!(e.contains("diameter"), "row {number} on {name}: {e}"),
            }
        }
        assert!(evaluated > 0, "row {number} was never evaluated");
    }
}
