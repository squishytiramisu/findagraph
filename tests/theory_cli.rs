//! End-to-end checks that the command line refuses impossible queries with the theorem.

use std::process::Command;

fn output(args: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_findagraph")).args(args).output().expect("findagraph runs");
    assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).expect("text")
}

#[test]
fn formulas_that_contradict_a_theorem_are_refused() {
    let text = output(&["--formula", "12", "is_planar and chromatic_number == 5"]);
    assert!(text.contains("Status: Unsat"), "{text}");
    assert!(text.contains("No graph has: Planar with χ ≥ 5 (result 118)"), "{text}");
    assert!(text.contains("Conflicting: n=12, is_planar, chromatic_number == 5"), "{text}");
}

#[test]
fn impossible_formulas_are_refused_at_sizes_too_large_to_search() {
    let text = output(&["--formula", "50000", "is_planar and min_degree >= 6"]);
    assert!(text.contains("Status: Unsat") && text.contains("(result 11"), "{text}");
}

#[test]
fn queries_that_contradict_a_theorem_are_refused() {
    // The direct rules do not cover Brooks' theorem.
    let text = output(&["n=20 regular=4 connected chi=5"]);
    assert!(text.contains("Status: Unsat") && text.contains("Brooks"), "{text}");
}

#[test]
fn possible_formulas_are_still_searched() {
    let text = output(&["--formula", "8", "is_planar and chromatic_number == 4"]);
    assert!(text.contains("Status: Found"), "{text}");
}

#[test]
fn formulas_about_symmetry_and_spanning_trees_are_refused() {
    let text = output(&["--formula", "9", "is_asymmetric and is_regular"]);
    assert!(text.contains("Status: Unsat") && text.contains("(result 179)"), "{text}");
    let text = output(&["--formula", "7", "num_spanning_trees == 2"]);
    assert!(text.contains("Status: Unsat") && text.contains("(result 5)"), "{text}");
}

#[test]
fn combinations_of_domination_parameters_are_refused() {
    let refused = [
        ("domination_number == 4 and power_domination_number == 2 and roman_domination_number == 5 and min_degree >= 1", 200),
        ("domination_number == 4 and connected_domination_number == 9 and roman_domination_number == 7", 201),
        ("independent_domination_number == 5 and edge_domination_number == 3 and roman_domination_number == 9", 202),
        ("induced_matching_number == 2 and feedback_vertex_set_size == 1 and edge_domination_number == 4", 203),
        ("domination_number == 4 and induced_matching_number == 2 and total_domination_number == 7", 204),
        ("roman_domination_number == 8 and induced_matching_number == 3 and connected_domination_number == 10", 205),
        ("domination_number == 3 and roman_domination_number == 7", 206),
        // Rows 205 and 206 together improve the bound of Duchet and Meyniel.
        ("domination_number == 6 and induced_matching_number == 3 and connected_domination_number == 14", 205),
    ];
    for (formula, row) in refused {
        let text = output(&["--formula", "40", formula]);
        assert!(text.contains("Status: Unsat"), "{formula}: {text}");
        assert!(text.contains(&format!("result {row}")), "{formula}: {text}");
    }
}

#[test]
fn values_that_reach_the_domination_bounds_are_found() {
    // The path on 6 vertices reaches rows 201 and 205.
    let text = output(&["--formula", "6", "roman_domination_number == 4 and connected_domination_number == 4 and induced_matching_number == 2"]);
    assert!(text.contains("Status: Found"), "{text}");
}
