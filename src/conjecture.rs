use std::cell::RefCell;

use crate::builders::Rng;
use crate::bits::Bits;
use crate::formula::{eval_formula, parse_formula, validate_formula};
use crate::graph::Graph;
use crate::planar_moves::{bipartite_two_switch, planar_edge_swap_preserving};
use crate::propagator::check_feasibility;
use crate::schema::{Certificate, SearchResult, Spec};
use crate::search::{energy, solve, verify_spec};

/// Outcome of searching for a counterexample `P(G) ∧ ¬Q(G)` across `min_n..=max_n`.
#[derive(Clone, Debug)]
pub enum ConjectureOutcome<B: Bits = u128> {
    Counterexample {
        n: usize,
        graph: Graph<B>,
        assumptions: Vec<Certificate>,
        refuted_claim: Vec<Certificate>,
    },
    NoCounterexampleInRange {
        min_n: usize,
        max_n: usize,
        unsat_n: Vec<usize>,
        exhausted_n: Vec<usize>,
    },
}

#[inline]
fn norm(u: usize, v: usize) -> (usize, usize) {
    if u < v {
        (u, v)
    } else {
        (v, u)
    }
}

#[inline]
fn all_satisfied(certs: &[Certificate]) -> bool {
    certs.iter().all(|c| c.satisfied)
}

#[inline]
fn seed_for_n(seed: u64, n: usize) -> u64 {
    seed ^ (n as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

/// Compute a 2-coloring bitmask (`side_a`) if `g` is bipartite.
fn bipartition_side_a<B: Bits>(g: &Graph<B>) -> Option<B> {
    let n = g.n();
    let mut visited: B = B::ZERO;
    let mut side_a: B = B::ZERO;

    for start in 0..n {
        if visited.has(start) {
            continue;
        }
        let mut cur: B = B::bit(start);
        let mut in_a = true;
        visited |= cur;

        while cur != B::ZERO {
            if in_a {
                side_a |= cur;
            }
            let mut next: B = B::ZERO;
            let mut f = cur;
            while f != B::ZERO {
                let u = f.trailing_zeros() as usize;
                let nbrs = g.row(u);
                if (nbrs & cur) != B::ZERO {
                    return None;
                }
                next |= nbrs;
                f.clear_lowest();
            }
            let seen_next = next & visited;
            if in_a {
                // Neighbors of side_a must not already be in side_a.
                if (seen_next & side_a) != B::ZERO {
                    return None;
                }
            } else {
                // Neighbors of side_b must not already be in side_b.
                if (seen_next & !side_a) != B::ZERO {
                    return None;
                }
            }
            next &= !visited;
            visited |= next;
            cur = next;
            in_a = !in_a;
        }
    }

    Some(side_a)
}

/// Build a `refute_claim` closure from any boolean graph predicate and claim description.
pub fn refute_by_flag<B: Bits>(
    predicate: impl Fn(&Graph<B>) -> bool,
    claim_desc: &str,
) -> impl Fn(&Graph<B>) -> Result<(), String> {
    let desc = claim_desc.to_string();
    move |g| {
        if predicate(g) {
            Ok(())
        } else {
            Err(format!("refuted: {desc}"))
        }
    }
}

/// Find the smallest `n` in `min_n..=max_n` for which `solve` finds a graph satisfying `template`.
pub fn find_min_n<B: Bits>(
    min_n: usize,
    max_n: usize,
    template: &Spec,
    max_iters_per_n: usize,
    seed: u64,
) -> Option<(usize, SearchResult<B>)> {
    for n in min_n..=max_n {
        let mut spec = template.clone();
        spec.n = n;
        let res = solve(&spec, max_iters_per_n, seed_for_n(seed, n));
        if matches!(res, SearchResult::Found { .. }) {
            return Some((n, res));
        }
    }
    None
}

/// Search `n` in `min_n..=max_n` for the smallest graph satisfying `assume` that refutes `refute_claim`.
///
/// `refute_claim` returns `Ok(())` when the conjectured claim holds on `g`, and `Err(reason)` when
/// the claim is refuted (witnessing a counterexample).
pub fn find_smallest_counterexample<B: Bits>(
    min_n: usize,
    max_n: usize,
    assume: &Spec,
    refute_claim: impl Fn(&Graph<B>) -> Result<(), String>,
    max_iters_per_n: usize,
    seed: u64,
) -> ConjectureOutcome<B> {
    let mut unsat_n = Vec::new();
    let mut exhausted_n = Vec::new();

    for n in min_n..=max_n {
        let mut spec = assume.clone();
        spec.n = n;

        if check_feasibility(&spec).is_some() {
            unsat_n.push(n);
            continue;
        }

        let n_seed = seed_for_n(seed, n);
        let initial = match solve(&spec, max_iters_per_n, n_seed) {
            SearchResult::Found {
                graph,
                certificates,
            } => {
                if let Err(reason) = refute_claim(&graph) {
                    return ConjectureOutcome::Counterexample {
                        n,
                        graph,
                        assumptions: certificates,
                        refuted_claim: vec![Certificate {
                            property: "claim".to_string(),
                            satisfied: false,
                            evidence: reason,
                        }],
                    };
                }
                graph
            }
            SearchResult::Unsat { .. } => {
                unsat_n.push(n);
                continue;
            }
            SearchResult::BudgetExhausted { .. } => {
                exhausted_n.push(n);
                continue;
            }
        };

        // `initial` satisfies `assume` and the conjectured claim.
        // Explore the space of graphs satisfying `assume` via local moves to look for a counterexample.
        if let Some((graph, assumptions, reason)) =
            explore_for_counterexample(initial, &spec, &refute_claim, max_iters_per_n, n_seed ^ 0xA5A5_5A5A_517C_C1B7)
        {
            return ConjectureOutcome::Counterexample {
                n,
                graph,
                assumptions,
                refuted_claim: vec![Certificate {
                    property: "claim".to_string(),
                    satisfied: false,
                    evidence: reason,
                }],
            };
        }

        exhausted_n.push(n);
    }

    ConjectureOutcome::NoCounterexampleInRange {
        min_n,
        max_n,
        unsat_n,
        exhausted_n,
    }
}

/// Result of [`find_formula_counterexample`].
#[derive(Clone, Debug)]
pub struct FormulaSearch<B: Bits = u128> {
    pub outcome: ConjectureOutcome<B>,
    /// How many times the claim had no truth value on a checked graph.
    pub undefined_checks: usize,
    /// Why the claim had no truth value the first time that happened.
    pub undefined_reason: Option<String>,
}

/// Search for the smallest graph satisfying `assume` on which the formula `claim` is false.
///
/// Returns `Err` without searching when `claim` does not parse, names an unknown property, or
/// uses a property with the wrong type. A graph on which the claim is undefined (for example the
/// diameter of a disconnected graph) is counted, never reported as a counterexample.
pub fn find_formula_counterexample<B: Bits>(
    min_n: usize,
    max_n: usize,
    assume: &Spec,
    claim: &str,
    max_iters_per_n: usize,
    seed: u64,
) -> Result<FormulaSearch<B>, String> {
    let expr = parse_formula(claim)?;
    validate_formula(&expr)?;

    let undefined: RefCell<(usize, Option<String>)> = RefCell::new((0, None));
    let outcome = find_smallest_counterexample::<B>(
        min_n,
        max_n,
        assume,
        |g| match eval_formula(g, &expr) {
            Ok(true) => Ok(()),
            Ok(false) => Err(format!("claim '{claim}' is false")),
            Err(reason) => {
                let mut seen = undefined.borrow_mut();
                seen.0 += 1;
                seen.1.get_or_insert(reason);
                Ok(())
            }
        },
        max_iters_per_n,
        seed,
    );
    let (undefined_checks, undefined_reason) = undefined.into_inner();
    Ok(FormulaSearch {
        outcome,
        undefined_checks,
        undefined_reason,
    })
}

/// Perturb a valid graph satisfying `spec` using degree-preserving `two_switch` moves (for regular
/// or fixed-degree-sequence specs) or edge add/remove/swap moves, checking `refute_claim` whenever
/// a mutated graph satisfies all constraints in `spec`.
fn explore_for_counterexample<B: Bits>(
    mut g: Graph<B>,
    spec: &Spec,
    refute_claim: &impl Fn(&Graph<B>) -> Result<(), String>,
    max_iters: usize,
    seed: u64,
) -> Option<(Graph<B>, Vec<Certificate>, String)> {
    let n = g.n();
    if n < 2 || max_iters == 0 {
        return None;
    }

    let mut rng = Rng::new(seed);
    let mut edges = g.edge_list();
    let preserve_degrees = spec.regular.is_some() || spec.degree_seq.is_some();
    let mut side_a = if spec.bipartite {
        bipartition_side_a(&g)
    } else {
        None
    };
    let add_prob = if spec.max_degree.is_some() && spec.m.is_none() {
        0.65
    } else {
        0.5
    };
    let mut cur_e = energy(&g, spec);

    // Keep temperature warm enough to cross short-cycle barriers between valid graphs.
    let temp = 2.0f64;
    let mut cand = Graph::empty(n);

    for _ in 0..max_iters {
        let mut moved = false;

        if spec.planar && !preserve_degrees {
            cand.clone_from(&g);
            if planar_edge_swap_preserving(&mut cand, &mut rng) {
                let new_e = energy(&cand, spec);
                let accept =
                    new_e <= cur_e || rng.next_f64() < (-(new_e - cur_e) / temp).exp();
                if accept {
                    std::mem::swap(&mut g, &mut cand);
                    edges = g.edge_list();
                    cur_e = new_e;
                    if spec.bipartite && side_a.is_none() {
                        side_a = bipartition_side_a(&g);
                    }
                    moved = true;
                }
            }
        } else if spec.bipartite && preserve_degrees {
            if let Some(mask) = side_a {
                cand.clone_from(&g);
                if bipartite_two_switch(&mut cand, mask, &mut rng) {
                    let new_e = energy(&cand, spec);
                    let accept =
                        new_e <= cur_e || rng.next_f64() < (-(new_e - cur_e) / temp).exp();
                    if accept {
                        std::mem::swap(&mut g, &mut cand);
                        edges = g.edge_list();
                        cur_e = new_e;
                        moved = true;
                    }
                }
            } else if edges.len() >= 2 {
                let i = rng.next_usize(edges.len());
                let mut j = rng.next_usize(edges.len() - 1);
                if j >= i {
                    j += 1;
                }
                let (u, v) = edges[i];
                let (mut x, mut y) = edges[j];
                if rng.next_u64() & 1 == 1 {
                    std::mem::swap(&mut x, &mut y);
                }
                if g.two_switch(u, v, x, y) {
                    let new_e = energy(&g, spec);
                    let accept =
                        new_e <= cur_e || rng.next_f64() < (-(new_e - cur_e) / temp).exp();
                    if accept {
                        edges[i] = norm(u, y);
                        edges[j] = norm(x, v);
                        cur_e = new_e;
                        side_a = bipartition_side_a(&g);
                        moved = true;
                    } else {
                        g.two_switch(u, y, x, v);
                    }
                }
            }
        } else if preserve_degrees {
            if edges.len() >= 2 {
                let i = rng.next_usize(edges.len());
                let mut j = rng.next_usize(edges.len() - 1);
                if j >= i {
                    j += 1;
                }
                let (u, v) = edges[i];
                let (mut x, mut y) = edges[j];
                if rng.next_u64() & 1 == 1 {
                    std::mem::swap(&mut x, &mut y);
                }
                if g.two_switch(u, v, x, y) {
                    let new_e = energy(&g, spec);
                    let accept = new_e <= cur_e
                        || rng.next_f64() < (-(new_e - cur_e) / temp).exp();
                    if accept {
                        edges[i] = norm(u, y);
                        edges[j] = norm(x, v);
                        cur_e = new_e;
                        moved = true;
                    } else {
                        g.two_switch(u, y, x, v);
                    }
                }
            }
        } else {
            let can_change_m = spec.m.is_none();
            let do_add_or_remove = can_change_m && (rng.next_f64() < 0.55);

            if do_add_or_remove {
                let do_add = edges.is_empty() || (rng.next_f64() < add_prob);
                if do_add {
                    let (a, b) = if let Some(mask) = side_a {
                        let a = rng.next_usize(n);
                        let mut b = rng.next_usize(n - 1);
                        if b >= a {
                            b += 1;
                        }
                        if mask.has(a) == mask.has(b) {
                            continue;
                        }
                        (a, b)
                    } else {
                        let a = rng.next_usize(n);
                        let mut b = rng.next_usize(n - 1);
                        if b >= a {
                            b += 1;
                        }
                        (a, b)
                    };
                    let deg_ok = spec
                        .max_degree
                        .map_or(true, |md| g.degree(a) < md && g.degree(b) < md);
                    if deg_ok && g.add_edge(a, b) {
                        let new_e = energy(&g, spec);
                        let accept = new_e <= cur_e
                            || rng.next_f64() < (-(new_e - cur_e) / temp).exp();
                        if accept {
                            edges.push(norm(a, b));
                            cur_e = new_e;
                            if spec.bipartite && side_a.is_none() {
                                side_a = bipartition_side_a(&g);
                            }
                            moved = true;
                        } else {
                            g.remove_edge(a, b);
                        }
                    }
                } else {
                    let idx = rng.next_usize(edges.len());
                    let (u, v) = edges[idx];
                    if g.remove_edge(u, v) {
                        let new_e = energy(&g, spec);
                        let accept = new_e <= cur_e
                            || rng.next_f64() < (-(new_e - cur_e) / temp).exp();
                        if accept {
                            edges.swap_remove(idx);
                            cur_e = new_e;
                            if spec.bipartite && side_a.is_none() {
                                side_a = bipartition_side_a(&g);
                            }
                            moved = true;
                        } else {
                            g.add_edge(u, v);
                        }
                    }
                }
            } else if !edges.is_empty() {
                let idx = rng.next_usize(edges.len());
                let (u, v) = edges[idx];
                let a = rng.next_usize(n);
                let mut b = rng.next_usize(n - 1);
                if b >= a {
                    b += 1;
                }
                if let Some(mask) = side_a {
                    if mask.has(a) == mask.has(b) {
                        continue;
                    }
                }
                if g.remove_edge(u, v) {
                    let deg_ok = spec
                        .max_degree
                        .map_or(true, |md| g.degree(a) < md && g.degree(b) < md);
                    if deg_ok && g.add_edge(a, b) {
                        let new_e = energy(&g, spec);
                        let accept = new_e <= cur_e
                            || rng.next_f64() < (-(new_e - cur_e) / temp).exp();
                        if accept {
                            edges[idx] = norm(a, b);
                            cur_e = new_e;
                            if spec.bipartite && side_a.is_none() {
                                side_a = bipartition_side_a(&g);
                            }
                            moved = true;
                        } else {
                            g.remove_edge(a, b);
                            g.add_edge(u, v);
                        }
                    } else {
                        g.add_edge(u, v);
                    }
                }
            }
        }

        if moved && cur_e == 0.0 {
            let certs = verify_spec(&g, spec);
            if all_satisfied(&certs) {
                if let Err(reason) = refute_claim(&g) {
                    return Some((g, certs, reason));
                }
            }
        }
    }

    None
}

/// Format a `ConjectureOutcome` as a clean human-readable report.
pub fn format_conjecture<B: Bits>(outcome: &ConjectureOutcome<B>) -> String {
    match outcome {
        ConjectureOutcome::Counterexample {
            n,
            graph,
            assumptions,
            refuted_claim,
        } => {
            let mut out = format!("COUNTEREXAMPLE FOUND at n={n}, m={}\n", graph.m());
            out.push_str("Assumptions:\n");
            for c in assumptions {
                let status = if c.satisfied { "OK" } else { "FAIL" };
                out.push_str(&format!("  [{status}] {}: {}\n", c.property, c.evidence));
            }
            out.push_str("Refuted claim:\n");
            for c in refuted_claim {
                let status = if c.satisfied { "OK" } else { "REFUTED" };
                out.push_str(&format!("  [{status}] {}: {}\n", c.property, c.evidence));
            }
            out
        }
        ConjectureOutcome::NoCounterexampleInRange {
            min_n,
            max_n,
            unsat_n,
            exhausted_n,
        } => {
            format!(
                "NO COUNTEREXAMPLE FOUND in n={min_n}..={max_n}\n  unsat_n: {unsat_n:?}\n  exhausted_n: {exhausted_n:?}\n"
            )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn find_min_n_cubic_connected_bipartite() {
        let template = Spec {
            regular: Some(3),
            connected: true,
            bipartite: true,
            ..Default::default()
        };
        let (n, res) = find_min_n::<u128>(4, 10, &template, 5_000, 42)
            .expect("should find K_{3,3} at n=6");
        assert_eq!(n, 6);
        match res {
            SearchResult::Found {
                graph,
                certificates,
            } => {
                assert_eq!(graph.n(), 6);
                assert_eq!(graph.m(), 9);
                assert!(graph.is_connected());
                assert!(graph.is_bipartite());
                assert!(graph.degrees().into_iter().all(|d| d == 3));
                assert!(certificates.iter().all(|c| c.satisfied));
            }
            other => panic!("expected Found, got {:?}", other),
        }
    }

    #[test]
    fn counterexample_cubic_connected_bipartite() {
        // Conjecture: "every connected cubic graph is bipartite"
        let assume = Spec {
            regular: Some(3),
            connected: true,
            ..Default::default()
        };
        let outcome = find_smallest_counterexample::<u128>(
            1,
            10,
            &assume,
            refute_by_flag(
                |g| g.is_bipartite(),
                "every connected cubic graph is bipartite",
            ),
            5_000,
            42,
        );
        match &outcome {
            ConjectureOutcome::Counterexample {
                n,
                graph,
                assumptions,
                refuted_claim,
            } => {
                assert_eq!(*n, 4);
                assert_eq!(graph.n(), 4);
                assert_eq!(graph.m(), 6);
                assert!(graph.is_connected());
                assert!(!graph.is_bipartite());
                assert!(assumptions.iter().all(|c| c.satisfied));
                assert_eq!(refuted_claim.len(), 1);
                assert!(!refuted_claim[0].satisfied);
            }
            other => panic!("expected Counterexample at n=4, got {:?}", other),
        }
        let text = format_conjecture(&outcome);
        assert!(text.contains("COUNTEREXAMPLE FOUND at n=4, m=6"));
        assert!(text.contains("REFUTED"));
    }

    #[test]
    fn counterexample_cubic_triangle_free_3_edge_colorable() {
        // Conjecture: "every connected cubic triangle-free graph is 3-edge-colorable"
        let assume = Spec {
            regular: Some(3),
            connected: true,
            triangle_free: true,
            ..Default::default()
        };
        let outcome = find_smallest_counterexample(
            4,
            12,
            &assume,
            |g: &crate::graph::BitGraph| {
                if crate::snark::is_k_edge_colorable(g, 3).is_some() {
                    Ok(())
                } else {
                    Err("not 3-edge-colorable (chromatic index = 4)".to_string())
                }
            },
            20_000,
            42,
        );
        match &outcome {
            ConjectureOutcome::Counterexample {
                n,
                graph,
                assumptions,
                refuted_claim,
            } => {
                assert_eq!(*n, 10);
                assert_eq!(graph.n(), 10);
                assert_eq!(graph.m(), 15);
                assert!(graph.is_connected());
                assert_eq!(graph.total_triangles(), 0);
                assert!(graph.degrees().into_iter().all(|d| d == 3));
                assert!(crate::snark::is_k_edge_colorable(graph, 3).is_none());
                assert!(assumptions.iter().all(|c| c.satisfied));
                assert_eq!(refuted_claim.len(), 1);
                assert!(!refuted_claim[0].satisfied);
            }
            other => panic!("expected Counterexample at n=10, got {:?}", other),
        }
        let text = format_conjecture(&outcome);
        assert!(text.contains("COUNTEREXAMPLE FOUND at n=10, m=15"));
        assert!(text.contains("REFUTED"));
    }

    #[test]
    fn invalid_formula_claims_are_errors() {
        let assume = Spec {
            regular: Some(3),
            connected: true,
            ..Default::default()
        };
        for claim in ["girht >= 3", "is_hamiltonian == true", "order", "girth >="] {
            let res = find_formula_counterexample::<u128>(4, 8, &assume, claim, 1_000, 42);
            assert!(res.is_err(), "claim '{claim}' gave {res:?}");
        }
    }

    #[test]
    fn valid_formula_claims_are_still_refuted() {
        let assume = Spec {
            regular: Some(3),
            connected: true,
            ..Default::default()
        };
        let res = find_formula_counterexample::<u128>(4, 8, &assume, "is_bipartite", 1_000, 42)
            .expect("valid claim");
        match res.outcome {
            ConjectureOutcome::Counterexample { n, graph, .. } => {
                assert_eq!(n, 4);
                assert!(!graph.is_bipartite());
            }
            other => panic!("expected Counterexample at n=4, got {other:?}"),
        }
    }

    #[test]
    fn undefined_claims_are_counted_not_refuted() {
        // Two edges on four vertices are never connected, so the diameter is always undefined.
        let assume = Spec {
            m: Some(2),
            ..Default::default()
        };
        let res = find_formula_counterexample::<u128>(4, 4, &assume, "diameter <= 9", 1_000, 42)
            .expect("valid claim");
        assert!(matches!(
            res.outcome,
            ConjectureOutcome::NoCounterexampleInRange { .. }
        ));
        assert!(res.undefined_checks > 0);
        assert!(res.undefined_reason.unwrap().contains("diameter"));

        // The claim is false whatever the diameter, so this is a real counterexample.
        let claim = "diameter <= 9 && is_connected";
        let res = find_formula_counterexample::<u128>(4, 4, &assume, claim, 1_000, 42)
            .expect("valid claim");
        assert!(matches!(res.outcome, ConjectureOutcome::Counterexample { .. }));
    }

    #[test]
    fn format_no_counterexample_in_range() {
        let outcome: ConjectureOutcome = ConjectureOutcome::NoCounterexampleInRange {
            min_n: 4,
            max_n: 8,
            unsat_n: vec![5, 7],
            exhausted_n: vec![4, 6, 8],
        };
        let text = format_conjecture(&outcome);
        assert!(text.contains("NO COUNTEREXAMPLE FOUND in n=4..=8"));
        assert!(text.contains("unsat_n: [5, 7]"));
        assert!(text.contains("exhausted_n: [4, 6, 8]"));
    }
}
