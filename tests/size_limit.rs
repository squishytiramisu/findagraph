//! Every way to enter a graph size on the command line must reject sizes the solver
//! cannot handle with a clear message, never a panic or a misleading search result.

use findagraph::cli::parse_spec;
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
        stderr.contains(&format!("n={n} is too large: graphs are limited to 128 vertices")),
        "{args:?}: {stderr}"
    );
    assert!(out.stdout.is_empty(), "{args:?} printed a result as well");
}

#[test]
fn formula_rejects_oversized_n() {
    assert_too_large(&["--formula", "129", "girth >= 3"], "129");
    assert_too_large(&["--formula", "130", "girth >= 3"], "130");
    assert_too_large(&["--formula", "99999999999999", "girth >= 3"], "99999999999999");
}

#[test]
fn queries_reject_oversized_n() {
    assert_too_large(&["n=130 cubic connected"], "130");
    assert_too_large(&["n=130 omega<=2 alpha<=4"], "130");
    assert_too_large(&["--adaptive", "n=130 cubic connected"], "130");
    assert_too_large(&["--explain", "n=130 cubic connected"], "130");
}

#[test]
fn ranges_reject_oversized_n() {
    assert_too_large(&["--min-n", "4", "129", "cubic connected"], "129");
    assert_too_large(
        &["--conjecture", "4", "129", "cubic connected", "--claim", "is_bipartite"],
        "129",
    );
}

#[test]
fn eval_rejects_oversized_graph6() {
    // Header "~?A@" encodes n=129.
    let out = run(&["--eval", "~?A@", "girth"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1));
    assert!(stderr.contains("n=129 exceeds"), "{stderr}");
}

#[test]
fn largest_supported_n_still_works() {
    for args in [
        &["--formula", "128", "girth >= 3"][..],
        &["n=128 cubic connected"][..],
        &["--min-n", "128", "128", "cubic connected"][..],
    ] {
        let out = run(args);
        assert!(out.status.success(), "{args:?}");
        assert!(String::from_utf8_lossy(&out.stdout).contains("Status: Found"), "{args:?}");
    }
}

#[test]
fn impossibility_proofs_still_work_above_the_limit() {
    let out = run(&["n=201 cubic"]);
    assert!(out.status.success());
    assert!(String::from_utf8_lossy(&out.stdout).contains("Status: Unsat"));
}

#[test]
fn library_solve_reports_the_limit() {
    for query in ["n=130 cubic connected", "n=130 omega<=2 alpha<=4"] {
        match solve(&parse_spec(query).unwrap(), 1_000, 42) {
            SearchResult::BudgetExhausted { iterations: 0, violated, .. } => {
                assert!(violated[0].contains("n=130 is too large"), "{violated:?}");
            }
            other => panic!("{query}: {other:?}"),
        }
    }
}
