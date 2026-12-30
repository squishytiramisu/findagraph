//! End-to-end checks that the triangle packing and cover numbers work in every kind of query.

use std::process::Command;

fn output(args: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_findagraph")).args(args).output().expect("findagraph runs");
    assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).expect("text")
}

#[test]
fn formulas_find_graphs_that_reach_tuzas_bound() {
    let text = output(&["--formula", "5", "triangle_cover == 2*triangle_packing and triangle_packing == 2"]);
    assert!(text.contains("Status: Found") && !text.contains("FAIL"), "{text}");
}

#[test]
fn plain_queries_take_them() {
    let text = output(&["n=6 connected triangle_packing>=2 triangle_cover>=3"]);
    assert!(text.contains("Status: Found") && !text.contains("FAIL"), "{text}");
}

#[test]
fn conjectures_can_be_about_them() {
    let text = output(&["--conjecture", "4", "5", "connected", "--claim", "triangle_cover <= triangle_packing"]);
    assert!(text.contains("COUNTEREXAMPLE FOUND at n=4"), "{text}");
    let text = output(&["--conjecture", "4", "5", "connected", "--claim", "triangle_cover <= 2*triangle_packing"]);
    assert!(text.contains("NO COUNTEREXAMPLE FOUND"), "{text}");
}

#[test]
fn impossible_values_are_refused() {
    let refused = [
        "triangle_cover == 7 and triangle_packing == 2",
        "triangle_packing == 4 and size == 11",
        "is_bipartite and triangle_cover >= 1",
    ];
    for formula in refused {
        let text = output(&["--formula", "9", formula]);
        assert!(text.contains("Status: Unsat"), "{formula}: {text}");
    }
}
