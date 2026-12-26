//! Every way to enter a graph size on the command line must reject sizes the solver
//! cannot handle with a clear message, never a panic or a misleading search result.

use findagraph::cli::parse_spec;
use findagraph::graph6::encode_graph6;
use findagraph::schema::SearchResult;
use findagraph::search::solve;
use std::process::{Command, Output};

fn run(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_findagraph"))
        .args(args)
        .output()
        .expect("run findagraph")
}

fn assert_too_large(args: &[&str], n: &str) {
    let out = run(args);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{args:?}: {stderr}");
    assert!(
        stderr.contains(&format!("n={n} is too large: graphs are limited to 16000 vertices")),
        "{args:?}: {stderr}"
    );
    assert!(out.stdout.is_empty(), "{args:?} printed a result as well");
}

fn assert_prints(args: &[&str], expected: &str) {
    let out = run(args);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stderr));
    assert!(stdout.contains(expected), "{args:?} did not print {expected:?}");
}

#[test]
fn formula_rejects_oversized_n() {
    assert_too_large(&["--formula", "16001", "girth >= 3"], "16001");
    assert_too_large(&["--formula", "99999999999999", "girth >= 3"], "99999999999999");
}

#[test]
fn queries_reject_oversized_n() {
    assert_too_large(&["n=16002 cubic connected"], "16002");
    assert_too_large(&["n=16002 omega<=2 alpha<=8000"], "16002");
    assert_too_large(&["--adaptive", "n=16002 cubic connected"], "16002");
    assert_too_large(&["--explain", "n=16002 cubic connected"], "16002");
}

#[test]
fn ranges_reject_oversized_n() {
    assert_too_large(&["--min-n", "4", "16001", "cubic connected"], "16001");
    assert_too_large(
        &["--conjecture", "4", "16001", "cubic connected", "--claim", "is_bipartite"],
        "16001",
    );
}

#[test]
fn eval_rejects_oversized_graph6() {
    // Header "~By@" encodes n=16001.
    assert_too_large(&["--eval", "~By@", "girth"], "16001");
}

#[test]
fn every_entry_point_accepts_more_than_128_vertices() {
    assert_prints(&["--formula", "130", "girth >= 3"], "Status: Found");
    assert_prints(&["n=1000 cubic connected girth>=5"], "Status: Found");
    assert_prints(&["--adaptive", "n=300 bipartite connected"], "Status: Found");
    assert_prints(&["--explain", "n=300 cubic"], "Estimated Tier");
    assert_prints(&["--min-n", "129", "140", "cubic connected"], "MIN_N=130");
    assert_prints(
        &["--conjecture", "129", "130", "cubic connected", "--claim", "is_bipartite && num_leaves > 0"],
        "COUNTEREXAMPLE FOUND at n=130",
    );
    let SearchResult::Found { graph, .. } =
        solve::<findagraph::bits::Wide<4>>(&parse_spec("n=200 cubic connected").unwrap(), 1_000, 42)
    else {
        panic!("no cubic graph on 200 vertices");
    };
    assert_prints(&["--eval", &encode_graph6(&graph), "size,is_cubic"], "size = 300\nis_cubic = true");
}

#[test]
fn impossibility_proofs_still_work_above_the_limit() {
    assert_prints(&["n=16001 cubic"], "Status: Unsat");
}

#[test]
fn library_solve_reports_a_graph_type_that_is_too_small() {
    for query in ["n=130 cubic connected", "n=130 omega<=2 alpha<=100"] {
        match solve::<u128>(&parse_spec(query).unwrap(), 1_000, 42) {
            SearchResult::BudgetExhausted { iterations: 0, violated, .. } => {
                assert!(violated[0].contains("n=130 is too large"), "{violated:?}");
            }
            other => panic!("{query}: {other:?}"),
        }
    }
}
