//! Searches for a graph that meets a specification.

pub mod anneal;
pub mod conjecture;
pub mod constraints;
pub mod facts;
pub mod layers;
pub mod lifts;
pub mod pieces;
pub mod triangulation;
pub mod portfolio;

use std::sync::atomic::{AtomicBool, Ordering};
use crate::search::constraints::{
    BipartiteConstraint, BridgelessConstraint, ConnectedConstraint, Constraint,
    ExactDiameterConstraint, MaxCliqueConstraint, MaxDegeneracyConstraint, MaxDegreeConstraint, MinDegreeConstraint,
    MaxDiameterConstraint, MaxDominationConstraint, MaxIndepConstraint, MinGirthConstraint,
    MinSpectralGapConstraint, PlanarConstraint, RegularConstraint, TriangleFreeConstraint,
};
use crate::graph::bits::Bits;
use crate::query::formula::FormulaConstraint;
use crate::graph::Graph;
use crate::search::portfolio::{find, Answer, Query};
use crate::proof::propagator::check_feasibility;
use crate::query::spec::{Certificate, SearchResult, Spec};

fn all_satisfied(certs: &[Certificate]) -> bool {
    certs.iter().all(|c| c.satisfied)
}

/// Check every requirement of `spec` from scratch.
pub fn verify_spec<B: Bits>(g: &Graph<B>, spec: &Spec) -> Vec<Certificate> {
    verify_with_layers(g, spec, None)
}

/// [`verify_spec`] with planar graphs whose union is said to be the graph.
fn verify_with_layers<B: Bits>(g: &Graph<B>, spec: &Spec, layers: Option<&[Vec<(usize, usize)>]>) -> Vec<Certificate> {
    let mut certs = vec![Certificate {
        property: "n".to_string(),
        satisfied: g.n() == spec.n,
        evidence: format!("n={} (target={})", g.n(), spec.n),
    }];
    if let Some(k) = spec.regular {
        certs.push(RegularConstraint(k).verify(g));
    }
    if let Some(wanted) = &spec.degree_seq {
        let (mut actual, mut wanted) = (g.degrees(), wanted.clone());
        actual.sort_unstable();
        wanted.sort_unstable();
        certs.push(Certificate {
            property: "degree_seq".to_string(),
            satisfied: actual == wanted,
            evidence: format!("degrees {actual:?}"),
        });
    }
    certs.extend(constraints(spec).iter().map(|c| c.verify(g)));
    if let Some(cycle) = spec.rotation {
        certs.push(Certificate {
            property: format!("rotation={cycle}"),
            satisfied: lifts::has_rotation(g, cycle),
            evidence: format!("steps along blocks of {cycle} vertices"),
        });
    }
    if let Some(count) = spec.max_thickness {
        certs.push(layers::certificate(g, count, layers));
    }
    certs
}

/// The requirements of `spec` as constraints for a search. Those without a constraint of their own
/// become formulas. Degrees are left out, because [`find`] keeps them.
pub(crate) fn constraints<B: Bits>(spec: &Spec) -> Vec<Box<dyn Constraint<B>>> {
    let mut out: Vec<Box<dyn Constraint<B>>> = Vec::new();
    if spec.connected {
        out.push(Box::new(ConnectedConstraint));
    }
    if spec.bipartite {
        out.push(Box::new(BipartiteConstraint));
    }
    if spec.triangle_free {
        out.push(Box::new(TriangleFreeConstraint));
    }
    if spec.bridgeless {
        out.push(Box::new(BridgelessConstraint));
    }
    if spec.planar {
        out.push(Box::new(PlanarConstraint));
    }
    if let Some(girth) = spec.min_girth {
        out.push(Box::new(MinGirthConstraint(girth)));
    }
    if let Some(degree) = spec.min_degree {
        out.push(Box::new(MinDegreeConstraint(degree)));
    }
    if let Some(degree) = spec.max_degree {
        out.push(Box::new(MaxDegreeConstraint(degree)));
    }
    if let Some(d) = spec.max_diameter {
        out.push(Box::new(MaxDiameterConstraint(d)));
    }
    if let Some(d) = spec.exact_diameter {
        out.push(Box::new(ExactDiameterConstraint(d)));
    }
    for k in &spec.no_cycles {
        out.push(Box::new(FormulaConstraint::parse(&format!("!has_cycle_length({k})")).expect("a property")));
    }
    if let Some(size) = spec.max_clique {
        out.push(Box::new(MaxCliqueConstraint(size)));
    }
    if let Some(size) = spec.max_indep {
        out.push(Box::new(MaxIndepConstraint(size)));
    }
    if let Some(size) = spec.max_domination {
        out.push(Box::new(MaxDominationConstraint(size)));
    }
    if let Some(k) = spec.max_degeneracy {
        out.push(Box::new(MaxDegeneracyConstraint(k)));
    }
    if let Some(gap) = spec.min_spectral_gap {
        out.push(Box::new(MinSpectralGapConstraint(gap)));
    }
    if let Some(wanted) = spec.hamiltonian {
        let is = if wanted { "is_hamiltonian" } else { "!is_hamiltonian" };
        out.push(Box::new(FormulaConstraint::parse(is).expect("a property")));
    }
    for (value, formula) in [
        (spec.m, "size =="),
        (spec.min_vertex_conn, "vertex_connectivity >="),
        (spec.exact_clique, "clique_number =="),
        (spec.exact_indep, "independence_number =="),
        (spec.max_chromatic, "chromatic_number <="),
        (spec.exact_chromatic, "chromatic_number =="),
        (spec.exact_chromatic_index, "chromatic_index =="),
    ] {
        if let Some(value) = value {
            out.push(Box::new(FormulaConstraint::parse(&format!("{formula} {value}")).expect("a comparison")));
        }
    }
    for formula in &spec.formulas {
        out.push(Box::new(FormulaConstraint::parse(formula).expect("a specification has valid formulas")));
    }
    out
}

/// Stack of each thread of [`solve_on_threads`], for exact solvers that recurse once per vertex.
const THREAD_STACK_BYTES: usize = 256 << 20;

/// Solve a graph specification with [`find`]: a search in turns with attempts to prove it impossible.
///
/// Impossibility proofs work for any `n`, but a search needs `n <= B::CAPACITY`; pick `B` with
/// [`with_row_type!`](crate::with_row_type). Larger sizes return `BudgetExhausted` with the size
/// error in `violated`.
pub fn solve<B: Bits>(spec: &Spec, max_iters: usize, seed: u64) -> SearchResult<B> {
    solve_until(spec, max_iters, seed, None)
}

/// [`solve`] on several threads, each with its own seed and `max_iters` steps. The first answer ends
/// them all, so the same call can give different graphs.
pub fn solve_on_threads<B: Bits>(spec: &Spec, max_iters: usize, seed: u64, threads: usize) -> SearchResult<B> {
    if threads <= 1 || spec.n > B::CAPACITY {
        return solve(spec, max_iters, seed);
    }
    let stop = AtomicBool::new(false);
    let results: Vec<SearchResult<B>> = std::thread::scope(|scope| {
        let start = |i: usize| {
            let stop = &stop;
            let run = move || {
                let result = solve_until::<B>(spec, max_iters, seed.wrapping_add(i as u64), Some(stop));
                if !matches!(result, SearchResult::BudgetExhausted { .. }) {
                    stop.store(true, Ordering::Relaxed);
                }
                result
            };
            // The memory is only used if an exact solver needs it.
            std::thread::Builder::new().stack_size(THREAD_STACK_BYTES).spawn_scoped(scope, run).expect("start a thread")
        };
        let running: Vec<_> = (0..threads).map(start).collect();
        running.into_iter().map(|t| t.join().expect("a search does not panic")).collect()
    });
    let rank = |result: &SearchResult<B>| match result {
        SearchResult::BudgetExhausted { best_energy, .. } => *best_energy,
        _ => -1.0,
    };
    results.into_iter().min_by(|a, b| rank(a).total_cmp(&rank(b))).expect("there is at least one thread")
}

fn solve_until<B: Bits>(spec: &Spec, max_iters: usize, seed: u64, stop: Option<&AtomicBool>) -> SearchResult<B> {
    if spec.n > B::CAPACITY {
        if let Some(SearchResult::Unsat { reason, conflicting, derivation }) = check_feasibility(spec) {
            return SearchResult::Unsat { reason, conflicting, derivation };
        }
        return SearchResult::BudgetExhausted {
            iterations: 0,
            best_graph: None,
            best_energy: f64::INFINITY,
            violated: vec![format!(
                "n={} is too large: this graph type holds up to {} vertices",
                spec.n,
                B::CAPACITY
            )],
        };
    }
    let constraints = constraints(spec);
    let answer = find(&Query { constraints: &constraints, spec, formulas: &[], steps: max_iters, seed, stop });
    let (graph, layers, iterations, penalty) = match answer {
        Answer::Impossible(SearchResult::Unsat { reason, conflicting, derivation }) => {
            return SearchResult::Unsat { reason, conflicting, derivation };
        }
        Answer::Impossible(_) => unreachable!("an impossible query is unsatisfiable"),
        Answer::Found { graph, layers, steps, .. } => (graph, layers, steps, 0.0),
        Answer::NotFound { graph, steps, penalty, .. } => (graph, Vec::new(), steps, penalty),
    };
    let certificates = verify_with_layers(&graph, spec, Some(layers.as_slice()).filter(|l| !l.is_empty()));
    if all_satisfied(&certificates) {
        return SearchResult::Found { graph, certificates };
    }
    // The search only visits graphs with the thickness that was asked for. It does not keep the
    // planar parts of the best one, so failing to find them again says nothing.
    let misses = |c: &Certificate| !c.satisfied && !c.property.starts_with("thickness<=");
    SearchResult::BudgetExhausted {
        iterations,
        best_graph: Some(graph),
        best_energy: penalty,
        violated: certificates.into_iter().filter(misses).map(|c| c.property).collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_union_of_two_planar_graphs_that_needs_eight_colours() {
        // No four of the 24 vertices are independent, so a colour is used at most three times.
        let spec = Spec { n: 24, max_thickness: Some(2), max_indep: Some(3), ..Default::default() };
        let SearchResult::Found { graph, certificates } = solve_on_threads::<u128>(&spec, 40_000_000, 1, 2) else {
            panic!("there are many");
        };
        assert_eq!(crate::props::cliques::independence_number(&graph), 3);
        assert!(certificates.iter().any(|c| c.property == "thickness<=2" && c.satisfied));
        assert!(crate::props::cliques::chromatic_number(&graph) >= 8);
        // Two planar graphs on 9 vertices have at most 42 edges.
        let spec = Spec { n: 9, m: Some(43), max_thickness: Some(2), ..Default::default() };
        assert!(matches!(solve::<u128>(&spec, 1_000, 1), SearchResult::Unsat { .. }));
    }

    #[test]
    fn a_least_degree_and_chosen_cycle_lengths() {
        let spec = Spec { n: 26, min_degree: Some(3), no_cycles: vec![5, 7], ..Default::default() };
        let SearchResult::Found { graph, certificates } = solve::<u128>(&spec, 1_000_000, 1) else { panic!("there are many") };
        assert!(certificates.iter().any(|c| c.property.contains("min_degree")), "{certificates:?}");
        assert!(graph.degrees().iter().all(|&d| d >= 3));
        let spec = Spec { n: 3, min_degree: Some(3), ..Default::default() };
        assert!(matches!(solve::<u128>(&spec, 1_000, 1), SearchResult::Unsat { .. }));
    }

    #[test]
    fn cubic_graphs_without_chosen_cycle_lengths() {
        // The smallest cubic graphs without cycles of length 4 and 8 have 24 vertices (Markström).
        let spec = Spec { n: 24, regular: Some(3), no_cycles: vec![4, 8], rotation: Some(3), ..Default::default() };
        let SearchResult::Found { graph, certificates } = solve_on_threads::<u128>(&spec, 20_000_000, 1, 1) else {
            panic!("there is one");
        };
        assert!(crate::search::lifts::has_rotation(&graph, 3) && certificates.iter().any(|c| c.property == "rotation=3"));
        for (length, any) in [(4, false), (8, false), (16, true)] {
            assert_eq!(crate::props::registry::eval_num(&graph, &format!("num_cycles({length})")).unwrap() > 0.0, any);
        }
        // Blocks of 5 vertices do not fill 24.
        let spec = Spec { rotation: Some(5), ..spec };
        assert!(matches!(solve::<u128>(&spec, 1_000, 1), SearchResult::Unsat { .. }));
        // Every cubic graph on 6 vertices has a triangle or a cycle of length 4.
        let formulas = vec!["num_noncritical_edges==0".to_string()];
        let spec = Spec { n: 17, regular: Some(6), rotation: Some(17), formulas, ..Default::default() };
        let SearchResult::<u128>::Found { graph, certificates } = solve(&spec, 20_000, 1) else { panic!("there are such graphs") };
        assert_eq!(crate::props::cliques::num_noncritical_edges(&graph), 0);
        assert!(certificates.iter().all(|c| c.satisfied) && certificates.iter().any(|c| c.property.starts_with("num_non")));
        let spec = Spec { n: 6, regular: Some(3), no_cycles: vec![3, 4], rotation: Some(3), ..Default::default() };
        assert!(!matches!(solve::<u128>(&spec, 10_000, 1), SearchResult::Found { .. }));
    }

    #[test]
    fn direct_construction() {
        let spec = Spec {
            n: 6,
            regular: Some(3),
            connected: true,
            bipartite: true,
            ..Default::default()
        };
        match solve::<u128>(&spec, 500, 42) {
            SearchResult::Found { graph, certificates } => {
                assert_eq!(graph.n(), 6);
                assert!(certificates.iter().all(|c| c.satisfied));
            }
            other => panic!("expected Found for B1, got {:?}", other),
        }
    }

    #[test]
    fn a_dense_planar_bipartite_graph_is_impossible() {
        let spec = Spec {
            n: 5,
            regular: Some(3),
            ..Default::default()
        };
        match solve::<u128>(&spec, 100, 42) {
            SearchResult::Unsat { .. } => {}
            other => panic!("expected Unsat for B2, got {:?}", other),
        }
    }

    #[test]
    fn two_switch_girth_five() {
        let spec = Spec {
            n: 10,
            regular: Some(3),
            connected: true,
            min_girth: Some(5),
            ..Default::default()
        };
        match solve::<u128>(&spec, 20_000, 7) {
            SearchResult::Found { graph, certificates } => {
                assert_eq!(graph.n(), 10);
                assert!(graph.girth().unwrap_or(usize::MAX) >= 5);
                assert!(certificates.iter().all(|c| c.satisfied));
            }
            other => panic!("expected Found for B3, got {:?}", other),
        }
    }

    #[test]
    fn domination_bridgeless() {
        let spec = Spec {
            n: 10,
            regular: Some(3),
            bridgeless: true,
            min_girth: Some(5),
            max_domination: Some(3),
            ..Default::default()
        };
        match solve::<u128>(&spec, 50_000, 123) {
            SearchResult::Found { graph, certificates } => {
                assert_eq!(graph.n(), 10);
                assert!(graph.degrees().into_iter().all(|d| d == 3));
                assert!(crate::props::edge_coloring::is_bridgeless(&graph));
                assert!(crate::props::invariants::domination_number(&graph) <= 3);
                assert!(all_satisfied(&certificates));
            }
            other => panic!(
                "expected Found for cubic bridgeless girth>=5 domination<=3, got {:?}",
                other
            ),
        }
    }

    #[test]
    fn a_certificate_says_whether_a_large_graph_is_hamiltonian() {
        let g = crate::props::topology::tutte_graph();
        let verdict = |wanted| {
            let spec = Spec { n: 46, regular: Some(3), hamiltonian: Some(wanted), ..Default::default() };
            verify_spec(&g, &spec).iter().all(|c| c.satisfied)
        };
        assert!(verdict(false) && !verdict(true));
    }

    #[test]
    fn snark() {
        let spec = Spec {
            n: 10,
            regular: Some(3),
            bridgeless: true,
            exact_chromatic_index: Some(4),
            ..Default::default()
        };
        match solve::<u128>(&spec, 50_000, 42) {
            SearchResult::Found { graph, certificates } => {
                assert_eq!(graph.n(), 10);
                assert!(all_satisfied(&certificates));
            }
            other => panic!("expected Found for request 7, got {:?}", other),
        }
    }

    #[test]
    fn ramsey() {
        let spec = Spec {
            n: 13,
            max_clique: Some(2),
            max_indep: Some(4),
            connected: true,
            ..Default::default()
        };
        match solve::<u128>(&spec, 200_000, 42) {
            SearchResult::Found { graph, certificates } => {
                assert_eq!(graph.n(), 13);
                assert!(all_satisfied(&certificates));
            }
            other => panic!("expected Found for request 9, got {:?}", other),
        }
    }

    #[test]
    fn spectral_gap() {
        let spec = Spec {
            n: 12,
            regular: Some(3),
            connected: true,
            min_spectral_gap: Some(1.2),
            ..Default::default()
        };
        match solve::<u128>(&spec, 40_000, 42) {
            SearchResult::Found { graph, certificates } => {
                assert_eq!(graph.n(), 12);
                assert!(all_satisfied(&certificates));
            }
            other => panic!("expected Found for request 6, got {:?}", other),
        }
    }

}
