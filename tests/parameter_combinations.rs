//! Checks the rules for combinations of parameters, and the table of small graphs, against graphs
//! whose parameters the engine computes, and checks that the documentation states the same rules.

use findagraph::query::formula::CmpOp;
use findagraph::graph::BitGraph;
use findagraph::graph::graph6::decode_graph6;
use findagraph::proof::joint::{
    decide, parse_values, rules, status, symbols, table, Decision, Status, Values, OPEN_PROBLEMS, PARAMETERS,
    TABLE_ORDER,
};
use findagraph::props::registry::eval_num;
use findagraph::proof::theory::{compare_property, refute, requirement};
use std::collections::HashSet;

const DOC: &str = include_str!("../docs/parameter-combinations.md");

fn computed(graph6: &str) -> [u8; 9] {
    let g: BitGraph = decode_graph6(graph6).expect("graph6");
    let n = g.n();

    PARAMETERS.map(|p| if p.property == "n" { n as u8 } else { eval_num(&g, p.property).expect("a value") as u8 })
}

fn some(values: &[u8; 9]) -> Values {
    values.map(|x| Some(u64::from(x)))
}

#[test]
fn every_graph_in_the_table_has_the_values_of_its_row() {
    for row in table() {
        assert_eq!(computed(row.graph6), row.values, "{}", row.graph6);
    }
}

#[test]
fn the_table_has_every_graph_up_to_seven_vertices() {
    let rows: HashSet<_> = table().iter().map(|r| r.values).collect();
    assert_eq!(rows.len(), table().len(), "a row is repeated");
    for line in include_str!("data/graphs_up_to_7.g6").lines().filter(|l| !l.is_empty()) {
        assert!(rows.contains(&computed(line)), "{line}");
    }
}

#[test]
fn the_rules_allow_exactly_what_occurs_in_the_table() {
    for rule in rules() {
        let members: Vec<usize> = (0..9).filter(|&i| rule.set >> i & 1 == 1).collect();
        let project = |values: &[u8; 9]| members.iter().map(|&i| u64::from(values[i])).collect::<Vec<_>>();
        let occurring: HashSet<_> = table().iter().map(|r| project(&r.values)).collect();
        for row in table() {
            assert!(rule.allows(&some(&row.values)), "{} excludes {}", rule.theorem, row.graph6);
        }
        // Without n, a graph with the allowed values may need more than 10 vertices.
        if members[0] != 0 {
            continue;
        }
        let base = TABLE_ORDER + 2;
        for code in 0..base.pow(members.len() as u32) {
            let mut values = [None; 9];
            let mut rest = code;
            let mut point = Vec::new();
            for &i in &members {
                values[i] = Some(rest % base);
                point.push(rest % base);
                rest /= base;
            }
            if values[0].is_some_and(|n| n <= TABLE_ORDER) {
                assert_eq!(rule.allows(&values), occurring.contains(&point), "{} at {point:?}", rule.theorem);
            }
        }
    }
}

/// The solver's own theorems refuse every combination that a rule excludes, for values up to 5.
#[test]
fn the_solver_refuses_what_the_rules_exclude() {
    const VALUES: u64 = 6;
    for rule in rules() {
        let members: Vec<usize> = (0..9).filter(|&i| rule.set >> i & 1 == 1).collect();
        for code in 0..VALUES.pow(members.len() as u32) {
            let mut values = [None; 9];
            let mut rest = code;
            for &i in &members {
                values[i] = Some(rest % VALUES);
                rest /= VALUES;
            }
            let order = values[0].unwrap_or(30) as usize;
            if order == 0 || rule.allows(&values) {
                continue;
            }
            let query: Vec<_> = (1..9)
                .filter_map(|i| Some(requirement(compare_property(PARAMETERS[i].property, CmpOp::Eq, values[i]? as f64))))
                .collect();
            assert!(refute(order, &query).is_some(), "{} at {values:?}", rule.theorem);
        }
    }
}

#[test]
fn decisions_name_the_rule_or_the_open_problem() {
    let decision = |text: &str| decide(&parse_values(text).expect("values")).expect("a decision");
    assert!(matches!(decision("ω=4, ν=1"), Decision::Impossible(r) if r[0].theorem == "ω_ν"));
    assert!(matches!(decision("clique_number=2, chromatic_number=50"), Decision::Possible(r, None) if r.theorem == "ω_χ"));
    assert!(matches!(decision("n=10, ω=2, α=3"), Decision::NotInTable));
    assert!(matches!(decision("n=8, ω=2, α=3"), Decision::Example(_)));
    assert!(matches!(decision("n=43, ω=4, α=4"), Decision::Open(Status::Blocked(p)) if p.symbols == "nωα"));
    assert!(matches!(decision("n=43, ω=1, α=1"), Decision::Refuted(_)));
    assert!(matches!(decision("Δ=20, χ=7, ν=30"), Decision::Open(Status::Unknown)));
    for wrong in ["x=1", "n", "n=1,n=2", "n=-1", ""] {
        assert!(parse_values(wrong).and_then(|v| decide(&v)).is_err(), "{wrong}");
    }
}

#[test]
fn the_documentation_states_the_rules_and_counts() {
    for rule in rules() {
        let row = format!("| {} | {} |", symbols(rule.set), rule.text);
        assert!(DOC.contains(&row), "missing: {row}");
    }
    for problem in &OPEN_PROBLEMS {
        assert!(DOC.contains(&format!("| {} |", symbols(problem.set()))), "missing: {}", problem.symbols);
    }
    let mut counts = [[0; 3]; 10];
    for set in 1..512u16 {
        let column = match status(set) {
            Status::Exact(_) => 0,
            Status::Blocked(_) => 1,
            Status::Unknown => 2,
        };
        counts[set.count_ones() as usize][column] += 1;
        counts[0][column] += 1;
    }
    for (size, [exact, blocked, unknown]) in counts.into_iter().enumerate() {
        let size = if size == 0 { "all".to_string() } else { size.to_string() };
        let row = format!("| {size} | {} | {exact} | {blocked} | {unknown} |", exact + blocked + unknown);
        assert!(DOC.contains(&row), "missing: {row}");
    }
}
