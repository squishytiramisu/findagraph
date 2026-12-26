//! End-to-end checks of `findagraph --conjecture`.

use std::process::{Command, Output};

fn conjecture(claim: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_findagraph"))
        .args(["--conjecture", "4", "4", "connected regular=3", "--claim", claim])
        .output()
        .expect("findagraph runs")
}

#[test]
fn invalid_claims_exit_with_an_error() {
    for (claim, expected) in [
        ("girht >= 3", "unknown property 'girht'"),
        ("is_hamiltonian == 1", "'is_hamiltonian' is true or false"),
    ] {
        let out = conjecture(claim);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "claim '{claim}' succeeded: {stdout}");
        assert!(!stdout.contains("COUNTEREXAMPLE"), "claim '{claim}': {stdout}");
        assert!(stderr.contains(expected), "claim '{claim}': {stderr}");
    }
}

#[test]
fn false_claims_still_print_a_counterexample() {
    let out = conjecture("girth >= 5");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success());
    assert!(stdout.contains("COUNTEREXAMPLE FOUND at n=4, m=6"), "{stdout}");
    assert!(stdout.contains("graph6: C~"), "{stdout}");
}

#[test]
fn claims_can_compare_a_condition_with_true() {
    // K4 is the only connected cubic graph on four vertices, and it is Hamiltonian.
    let out = conjecture("is_hamiltonian == true");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success());
    assert!(stdout.contains("NO COUNTEREXAMPLE FOUND"), "{stdout}");
}
