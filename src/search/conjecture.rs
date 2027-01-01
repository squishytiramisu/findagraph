//! The smallest graph of a specification, and the smallest counterexample to a claim.

use crate::graph::bits::Bits;
use crate::graph::Graph;
use crate::query::formula::{eval_formula, parse_formula};
use crate::query::spec::{Certificate, SearchResult, Spec};
use crate::search::solve;

/// Result of [`find_counterexample`].
#[derive(Clone, Debug)]
pub struct CounterexampleSearch<B: Bits = u128> {
    /// A graph that meets the assumptions and not the claim, with the checks of both.
    pub counterexample: Option<(Graph<B>, Vec<Certificate>)>,
    /// Numbers of vertices for which there is provably no counterexample.
    pub impossible: Vec<usize>,
    /// Numbers of vertices for which the search ended without an answer.
    pub open: Vec<usize>,
    /// Why the claim has no truth value on the best graph of some search, if that happened.
    pub undefined: Option<String>,
}

fn seed_for_n(seed: u64, n: usize) -> u64 {
    seed ^ (n as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

/// The smallest `n` in `min_n..=max_n` for which [`solve`] finds a graph that meets `template`.
pub fn find_min_n<B: Bits>(
    min_n: usize,
    max_n: usize,
    template: &Spec,
    steps_per_n: usize,
    seed: u64,
) -> Option<(usize, SearchResult<B>)> {
    (min_n..=max_n).find_map(|n| {
        let result = solve(&Spec { n, ..template.clone() }, steps_per_n, seed_for_n(seed, n));
        matches!(result, SearchResult::Found { .. }).then_some((n, result))
    })
}

/// Look for a graph with `min_n..=max_n` vertices that meets `assume` and on which the formula
/// `claim` is false, smallest first. A graph on which the claim is undefined, such as the diameter of
/// a disconnected graph, is no counterexample.
pub fn find_counterexample<B: Bits>(
    min_n: usize,
    max_n: usize,
    assume: &Spec,
    claim: &str,
    steps_per_n: usize,
    seed: u64,
) -> Result<CounterexampleSearch<B>, String> {
    let claim_expr = parse_formula(claim)?;
    let mut out = CounterexampleSearch { counterexample: None, impossible: Vec::new(), open: Vec::new(), undefined: None };
    for n in min_n..=max_n {
        let mut spec = Spec { n, ..assume.clone() };
        spec.formulas.push(format!("!({claim})"));
        match solve(&spec, steps_per_n, seed_for_n(seed, n)) {
            SearchResult::Found { graph, certificates } => {
                out.counterexample = Some((graph, certificates));
                break;
            }
            SearchResult::Unsat { .. } => out.impossible.push(n),
            SearchResult::BudgetExhausted { best_graph, .. } => {
                out.open.push(n);
                let reason = best_graph.and_then(|g| eval_formula(&g, &claim_expr).err());
                out.undefined = out.undefined.or(reason);
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::props::edge_coloring::is_k_edge_colorable;

    fn cubic() -> Spec {
        Spec { regular: Some(3), connected: true, ..Default::default() }
    }

    #[test]
    fn the_smallest_connected_cubic_bipartite_graph_has_six_vertices() {
        let (n, result) = find_min_n::<u128>(4, 10, &Spec { bipartite: true, ..cubic() }, 5_000, 42).unwrap();
        assert_eq!(n, 6);
        let SearchResult::Found { graph, certificates } = result else { panic!("{result:?}") };
        assert_eq!((graph.n(), graph.m()), (6, 9));
        assert!(graph.is_connected() && graph.is_bipartite());
        assert!(certificates.iter().all(|c| c.satisfied));
    }

    #[test]
    fn the_smallest_counterexample_comes_first() {
        let result = find_counterexample::<u128>(1, 10, &cubic(), "is_bipartite", 5_000, 42).unwrap();
        let (graph, certificates) = result.counterexample.unwrap();
        assert_eq!((graph.n(), graph.m()), (4, 6));
        assert!(!graph.is_bipartite());
        assert!(certificates.iter().all(|c| c.satisfied));
        assert_eq!(result.impossible, [1, 2, 3]);
    }

    #[test]
    fn the_petersen_graph_is_the_smallest_triangle_free_cubic_graph_without_a_3_edge_colouring() {
        let assume = Spec { triangle_free: true, bridgeless: true, ..cubic() };
        let result = find_counterexample::<u128>(4, 12, &assume, "chromatic_index == 3", 20_000, 42).unwrap();
        let (graph, _) = result.counterexample.unwrap();
        assert_eq!((graph.n(), graph.m()), (10, 15));
        assert_eq!(graph.total_triangles(), 0);
        assert!(is_k_edge_colorable(&graph, 3).is_none());
    }

    #[test]
    fn invalid_claims_are_errors() {
        for claim in ["girht >= 3", "is_hamiltonian == 1", "order", "girth >="] {
            let result = find_counterexample::<u128>(4, 8, &cubic(), claim, 1_000, 42);
            assert!(result.is_err(), "claim '{claim}' gave {result:?}");
        }
    }

    #[test]
    fn a_graph_with_an_undefined_claim_is_no_counterexample() {
        // Two edges never connect four vertices, so the diameter is always undefined.
        let assume = Spec { m: Some(2), ..Default::default() };
        let search = |claim| find_counterexample::<u128>(4, 4, &assume, claim, 1_000, 42).unwrap();
        let result = search("diameter <= 9");
        assert!(result.counterexample.is_none());
        if !result.open.is_empty() {
            assert!(result.undefined.unwrap().contains("diameter"));
        }
        // This is false whatever the diameter is.
        assert!(search("diameter <= 9 && is_connected").counterexample.is_some());
    }
}
