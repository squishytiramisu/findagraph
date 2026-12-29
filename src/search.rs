use std::sync::atomic::{AtomicBool, Ordering};
use crate::adaptive::{
    diameter_excess_penalty, fast_total_triangles, BipartiteConstraint, BridgelessConstraint, ConnectedConstraint, Constraint,
    ExactDiameterConstraint, MaxCliqueConstraint, MaxDegeneracyConstraint, MaxDegreeConstraint, MinDegreeConstraint,
    MaxDiameterConstraint, MaxDominationConstraint, MaxIndepConstraint, MinGirthConstraint,
    MinSpectralGapConstraint, PlanarConstraint, TriangleFreeConstraint,
};
use crate::bits::Bits;
use crate::formula::FormulaConstraint;
use crate::graph::Graph;
use crate::portfolio::{find, Answer, Query};
use crate::propagator::check_feasibility;
use crate::schema::{Certificate, SearchResult, Spec};

fn count_components<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    if n == 0 {
        return 0;
    }
    let mut visited: B = B::ZERO;
    let mut comps = 0usize;
    for start in 0..n {
        if visited.has(start) {
            continue;
        }
        comps += 1;
        let bit = B::bit(start);
        visited |= bit;
        let mut frontier = bit;
        while frontier != B::ZERO {
            let mut next = B::ZERO;
            let mut f = frontier;
            while f != B::ZERO {
                let u = f.trailing_zeros() as usize;
                next |= g.row(u);
                f.clear_lowest();
            }
            next &= !visited;
            visited |= next;
            frontier = next;
        }
    }
    comps
}

/// Largest graph for which a certificate says whether it has a Hamiltonian cycle.
const MAX_CERTIFIED_HAMILTONIAN: usize = 20;

#[inline]
fn all_satisfied(certs: &[Certificate]) -> bool {
    certs.iter().all(|c| c.satisfied)
}

/// Produce a verification certificate for every active constraint in `spec`.
pub fn verify_spec<B: Bits>(g: &Graph<B>, spec: &Spec) -> Vec<Certificate> {
    verify_with_layers(g, spec, None)
}

/// [`verify_spec`] with planar graphs whose union is said to be the graph.
fn verify_with_layers<B: Bits>(g: &Graph<B>, spec: &Spec, layers: Option<&[Vec<(usize, usize)>]>) -> Vec<Certificate> {
    let mut certs = Vec::new();

    certs.push(Certificate {
        property: "n".to_string(),
        satisfied: g.n() == spec.n,
        evidence: format!("n={} (target={})", g.n(), spec.n),
    });

    if let Some(target_m) = spec.m {
        certs.push(Certificate {
            property: "m".to_string(),
            satisfied: g.m() == target_m,
            evidence: format!("m={} (target={})", g.m(), target_m),
        });
    }

    if let Some(k) = spec.regular {
        let degs = g.degrees();
        let bad: Vec<(usize, usize)> = degs
            .iter()
            .enumerate()
            .filter_map(|(v, &d)| if d != k { Some((v, d)) } else { None })
            .collect();
        certs.push(Certificate {
            property: "regular".to_string(),
            satisfied: bad.is_empty(),
            evidence: if bad.is_empty() {
                format!("all {} vertices have degree {}", g.n(), k)
            } else {
                format!("target k={}, mismatches={}", k, bad.len())
            },
        });
    }

    if let Some(ref target_deg) = spec.degree_seq {
        let mut actual = g.degrees();
        actual.sort_unstable();
        let mut expected = target_deg.clone();
        expected.sort_unstable();
        let ok = actual == expected;
        certs.push(Certificate {
            property: "degree_seq".to_string(),
            satisfied: ok,
            evidence: if ok {
                "sorted degree sequence matches".to_string()
            } else {
                format!("actual={:?}, target={:?}", actual, expected)
            },
        });
    }

    if spec.connected {
        let comps = count_components(g);
        certs.push(Certificate {
            property: "connected".to_string(),
            satisfied: comps <= 1,
            evidence: format!("components={}", comps),
        });
    }

    if spec.bipartite {
        let ok = g.is_bipartite();
        certs.push(Certificate {
            property: "bipartite".to_string(),
            satisfied: ok,
            evidence: if ok {
                "2-coloring verified".to_string()
            } else {
                "odd cycle present".to_string()
            },
        });
    }

    if spec.triangle_free {
        let tris = g.total_triangles();
        certs.push(Certificate {
            property: "triangle_free".to_string(),
            satisfied: tris == 0,
            evidence: format!("triangles={}", tris),
        });
    }

    if let Some(min_g) = spec.min_girth {
        let actual = g.girth();
        let ok = actual.map_or(true, |len| len >= min_g);
        certs.push(Certificate {
            property: "min_girth".to_string(),
            satisfied: ok,
            evidence: match actual {
                Some(len) => format!("girth={} (min={})", len, min_g),
                None => format!("girth=infinity/acyclic (min={})", min_g),
            },
        });
    }

    if let Some(max_d) = spec.max_diameter {
        let actual = g.diameter();
        let ok = actual.map_or(false, |d| d <= max_d);
        certs.push(Certificate {
            property: "max_diameter".to_string(),
            satisfied: ok,
            evidence: match actual {
                Some(d) => format!("diameter={} (max={})", d, max_d),
                None => format!("diameter=disconnected (max={})", max_d),
            },
        });
    }

    if let Some(exact_d) = spec.exact_diameter {
        let actual = g.diameter();
        let ok = actual == Some(exact_d);
        certs.push(Certificate {
            property: "exact_diameter".to_string(),
            satisfied: ok,
            evidence: match actual {
                Some(d) => format!("diameter={} (target={})", d, exact_d),
                None => format!("diameter=disconnected (target={})", exact_d),
            },
        });
    }

    if let Some(least) = spec.min_degree {
        certs.push(MinDegreeConstraint(least).verify(g));
    }
    if let Some(max_deg) = spec.max_degree {
        let actual = g.degrees().into_iter().max().unwrap_or(0);
        certs.push(Certificate {
            property: "max_degree".to_string(),
            satisfied: actual <= max_deg,
            evidence: format!("max_degree={} (limit={})", actual, max_deg),
        });
    }

    if spec.planar {
        let ok = crate::topology::is_planar(g);
        certs.push(Certificate {
            property: "planar".to_string(),
            satisfied: ok,
            evidence: if ok {
                "DMP planarity embedding verified".to_string()
            } else {
                "non-planar (failed DMP planarity test)".to_string()
            },
        });
    }

    for k in &spec.no_cycles {
        certs.push(FormulaConstraint::parse(&format!("!has_cycle_length({k})")).expect("a property").verify(g));
    }
    if let Some(cycle) = spec.rotation {
        certs.push(Certificate {
            property: format!("rotation={cycle}"),
            satisfied: crate::lifts::has_rotation(g, cycle),
            evidence: format!("steps along blocks of {cycle} vertices"),
        });
    }

    for formula in &spec.formulas {
        certs.push(FormulaConstraint::parse(formula).expect("a specification has valid formulas").verify(g));
    }

    if let Some(count) = spec.max_thickness {
        certs.push(crate::layers::certificate(g, count, layers));
    }

    if let Some(k) = spec.min_vertex_conn {
        let ok = crate::topology::is_k_vertex_connected(g, k);
        certs.push(Certificate {
            property: "min_vertex_conn".to_string(),
            satisfied: ok,
            evidence: if ok {
                format!("graph is {}-vertex-connected", k)
            } else {
                format!("graph is NOT {}-vertex-connected", k)
            },
        });
    }

    if spec.bridgeless {
        let ok = crate::snark::is_bridgeless(g);
        certs.push(Certificate {
            property: "bridgeless".to_string(),
            satisfied: ok,
            evidence: if ok {
                "connected and no bridge edges".to_string()
            } else {
                "disconnected or contains a bridge edge".to_string()
            },
        });
    }

    if let Some(want) = spec.hamiltonian {
        if g.n() <= MAX_CERTIFIED_HAMILTONIAN {
            let ham = crate::topology::is_hamiltonian(g);
            let actual = ham.is_some();
            certs.push(Certificate {
                property: "hamiltonian".to_string(),
                satisfied: actual == want,
                evidence: match ham {
                    Some(cycle) => format!("hamiltonian=true (cycle len={})", cycle.len()),
                    None => "hamiltonian=false (exact backtracking found no cycle)".to_string(),
                },
            });
        } else {
            certs.push(Certificate {
                property: "hamiltonian".to_string(),
                satisfied: false,
                evidence: format!(
                    "unverified_for_n_gt_20 (n={}, target={})",
                    g.n(),
                    want
                ),
            });
        }
    }

    if spec.max_clique.is_some() || spec.exact_clique.is_some() {
        let omega = crate::witness::clique_number(g);
        if let Some(max_c) = spec.max_clique {
            certs.push(Certificate {
                property: "max_clique".to_string(),
                satisfied: omega <= max_c,
                evidence: format!("omega={} (max={})", omega, max_c),
            });
        }
        if let Some(exact_c) = spec.exact_clique {
            certs.push(Certificate {
                property: "exact_clique".to_string(),
                satisfied: omega == exact_c,
                evidence: format!("omega={} (target={})", omega, exact_c),
            });
        }
    }

    if spec.max_indep.is_some() || spec.exact_indep.is_some() {
        let alpha = crate::witness::independence_number(g);
        if let Some(max_i) = spec.max_indep {
            certs.push(Certificate {
                property: "max_indep".to_string(),
                satisfied: alpha <= max_i,
                evidence: format!("alpha={} (max={})", alpha, max_i),
            });
        }
        if let Some(exact_i) = spec.exact_indep {
            certs.push(Certificate {
                property: "exact_indep".to_string(),
                satisfied: alpha == exact_i,
                evidence: format!("alpha={} (target={})", alpha, exact_i),
            });
        }
    }

    if spec.max_chromatic.is_some() || spec.exact_chromatic.is_some() {
        let chi = crate::witness::chromatic_number(g);
        if let Some(max_chi) = spec.max_chromatic {
            certs.push(Certificate {
                property: "max_chromatic".to_string(),
                satisfied: chi <= max_chi,
                evidence: format!("chi={} (max={})", chi, max_chi),
            });
        }
        if let Some(exact_chi) = spec.exact_chromatic {
            certs.push(Certificate {
                property: "exact_chromatic".to_string(),
                satisfied: chi == exact_chi,
                evidence: format!("chi={} (target={})", chi, exact_chi),
            });
        }
    }

    if let Some(exact_ci) = spec.exact_chromatic_index {
        let chi_p = crate::snark::chromatic_index(g);
        certs.push(Certificate {
            property: "exact_chromatic_index".to_string(),
            satisfied: chi_p == exact_ci,
            evidence: format!("chi'={} (target={})", chi_p, exact_ci),
        });
    }

    if let Some(min_gap) = spec.min_spectral_gap {
        let gap = crate::spectral::spectral_gap(g);
        certs.push(Certificate {
            property: "min_spectral_gap".to_string(),
            satisfied: gap >= min_gap,
            evidence: format!("spectral_gap={:.6} (min={:.6})", gap, min_gap),
        });
    }

    if let Some(max_deg_k) = spec.max_degeneracy {
        let degen = crate::invariants::degeneracy(g);
        certs.push(Certificate {
            property: "max_degeneracy".to_string(),
            satisfied: degen <= max_deg_k,
            evidence: format!("degeneracy={} (max={})", degen, max_deg_k),
        });
    }

    if let Some(max_dom) = spec.max_domination {
        let gamma = crate::invariants::domination_number(g);
        certs.push(Certificate {
            property: "max_domination".to_string(),
            satisfied: gamma <= max_dom,
            evidence: format!("domination={} (max={})", gamma, max_dom),
        });
    }

    certs
}

/// Smooth non-negative penalty energy. Equals `0.0` iff all evaluated constraints in `spec` hold.
pub fn energy<B: Bits>(g: &Graph<B>, spec: &Spec) -> f64 {
    energy_with_cache(g, spec, None)
}

fn energy_with_cache<B: Bits>(g: &Graph<B>, spec: &Spec, sorted_target_deg: Option<&[usize]>) -> f64 {
    let mut e = 0.0f64;

    if spec.connected {
        let comps = count_components(g);
        if comps > 1 {
            e += 20.0 * (comps - 1) as f64;
        }
    }

    if spec.bipartite {
        let p = BipartiteConstraint.penalty(g);
        if p > 0.0 {
            e += 5.0 * p;
        }
    }

    if spec.triangle_free || spec.min_girth.map_or(false, |mg| mg >= 4) {
        let tris = fast_total_triangles(g);
        if tris > 0 {
            e += 5.0 * tris as f64;
        }
    }

    if let Some(min_g) = spec.min_girth {
        if min_g >= 5 {
            let c4 = g.total_c4();
            if c4 > 0 {
                e += 2.0 * c4 as f64;
            }
        }
        if min_g >= 6 {
            if let Some(actual) = g.girth() {
                if actual < min_g {
                    e += 4.0 * (min_g - actual) as f64;
                }
            }
        }
    }

    if let Some(max_d) = spec.max_diameter {
        e += diameter_excess_penalty(g, max_d);
    }
    if let Some(exact_d) = spec.exact_diameter {
        let excess = diameter_excess_penalty(g, exact_d);
        e += excess;
        if excess == 0.0 {
            if let Some(d) = g.diameter() {
                if d < exact_d {
                    e += 2.0 * (exact_d - d) as f64;
                }
            }
        }
    }

    if let Some(target_m) = spec.m {
        e += 3.0 * g.m().abs_diff(target_m) as f64;
    }

    if let Some(max_deg) = spec.max_degree {
        let mut excess = 0usize;
        for u in 0..g.n() {
            excess += g.degree(u).saturating_sub(max_deg);
        }
        e += 4.0 * excess as f64;
    }

    if let Some(k) = spec.regular {
        let mut mismatch = 0usize;
        for u in 0..g.n() {
            mismatch += g.degree(u).abs_diff(k);
        }
        e += 3.0 * mismatch as f64;
    }

    if let Some(ref target_deg) = spec.degree_seq {
        let n = g.n();
        let mut cur_buf = vec![0usize; n];
        for u in 0..n {
            cur_buf[u] = g.degree(u);
        }
        let cur = &mut cur_buf[..n];
        cur.sort_unstable();
        let mut tgt_owned: Vec<usize>;
        let tgt: &[usize] = if let Some(cached) = sorted_target_deg {
            cached
        } else {
            tgt_owned = target_deg.clone();
            tgt_owned.sort_unstable();
            &tgt_owned
        };
        let common = cur.len().min(tgt.len());
        let mut mismatch = 0usize;
        for i in 0..common {
            mismatch += cur[i].abs_diff(tgt[i]);
        }
        e += 3.0 * mismatch as f64 + 20.0 * cur.len().abs_diff(tgt.len()) as f64;
    }

    if spec.planar {
        let p = PlanarConstraint.penalty(g);
        if p > 0.0 {
            e += 5.0 * p;
        }
    }

    if spec.bridgeless {
        let p = BridgelessConstraint.penalty(g);
        if p > 0.0 {
            e += 6.0 * p;
        }
    }

    if let Some(k) = spec.min_vertex_conn {
        if !crate::topology::is_k_vertex_connected(g, k) {
            let deg_deficit: usize = (0..g.n()).map(|u| k.saturating_sub(g.degree(u))).sum();
            e += 5.0 + 3.0 * deg_deficit as f64;
        }
    }

    if let Some(max_c) = spec.max_clique {
        let p = MaxCliqueConstraint(max_c).penalty(g);
        if p > 0.0 {
            e += 4.0 * p;
        }
    }
    if let Some(exact_c) = spec.exact_clique {
        let omega = crate::witness::clique_number(g);
        if omega != exact_c {
            e += 6.0 * omega.abs_diff(exact_c) as f64;
        }
    }

    if let Some(max_i) = spec.max_indep {
        let p = MaxIndepConstraint(max_i).penalty(g);
        if p > 0.0 {
            e += 4.0 * p;
        }
    }
    if let Some(exact_i) = spec.exact_indep {
        let alpha = crate::witness::independence_number(g);
        if alpha != exact_i {
            e += 6.0 * alpha.abs_diff(exact_i) as f64;
        }
    }

    if let Some(max_dom) = spec.max_domination {
        let p = MaxDominationConstraint(max_dom).penalty(g);
        if p > 0.0 {
            e += 5.0 * p;
        }
    }

    if let Some(max_deg_k) = spec.max_degeneracy {
        let p = MaxDegeneracyConstraint(max_deg_k).penalty(g);
        if p > 0.0 {
            e += 4.0 * p;
        }
    }

    if let Some(min_gap) = spec.min_spectral_gap {
        let p = MinSpectralGapConstraint(min_gap).penalty(g);
        if p > 0.0 {
            e += 8.0 * p;
        }
    }

    e
}

/// The requirements of `spec` as constraints for a search. Those without a constraint of their own
/// become formulas. Degrees are left out, because [`find`] keeps them.
fn constraints<B: Bits>(spec: &Spec) -> Vec<Box<dyn Constraint<B>>> {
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
    if spec.hamiltonian.is_some() && spec.n <= MAX_CERTIFIED_HAMILTONIAN {
        let is = if spec.hamiltonian == Some(true) { "is_hamiltonian" } else { "!is_hamiltonian" };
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
        assert_eq!(crate::witness::independence_number(&graph), 3);
        assert!(certificates.iter().any(|c| c.property == "thickness<=2" && c.satisfied));
        assert!(crate::witness::chromatic_number(&graph) >= 8);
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
        assert!(crate::lifts::has_rotation(&graph, 3) && certificates.iter().any(|c| c.property == "rotation=3"));
        for (length, any) in [(4, false), (8, false), (16, true)] {
            assert_eq!(crate::registry::eval_num(&graph, &format!("num_cycles({length})")).unwrap() > 0.0, any);
        }
        // Blocks of 5 vertices do not fill 24.
        let spec = Spec { rotation: Some(5), ..spec };
        assert!(matches!(solve::<u128>(&spec, 1_000, 1), SearchResult::Unsat { .. }));
        // Every cubic graph on 6 vertices has a triangle or a cycle of length 4.
        let formulas = vec!["num_noncritical_edges==0".to_string()];
        let spec = Spec { n: 17, regular: Some(6), rotation: Some(17), formulas, ..Default::default() };
        let SearchResult::<u128>::Found { graph, certificates } = solve(&spec, 20_000, 1) else { panic!("there are such graphs") };
        assert_eq!(crate::witness::num_noncritical_edges(&graph), 0);
        assert!(certificates.iter().all(|c| c.satisfied) && certificates.iter().any(|c| c.property.starts_with("num_non")));
        let spec = Spec { n: 6, regular: Some(3), no_cycles: vec![3, 4], rotation: Some(3), ..Default::default() };
        assert!(!matches!(solve::<u128>(&spec, 10_000, 1), SearchResult::Found { .. }));
    }

    #[test]
    fn b1_direct_construction() {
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
    fn b2_unsat() {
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
    fn b3_two_switch_girth_five() {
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
    fn unified_adaptive_combined_domination_bridgeless() {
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
                assert!(crate::snark::is_bridgeless(&graph));
                assert!(crate::invariants::domination_number(&graph) <= 3);
                assert!(all_satisfied(&certificates));
            }
            other => panic!(
                "expected Found for adaptive cubic bridgeless girth>=5 domination<=3, got {:?}",
                other
            ),
        }
    }

    #[test]
    fn unified_verify_honest_hamiltonian_gt20() {
        let g = crate::topology::tutte_graph();
        let spec = Spec {
            n: 46,
            regular: Some(3),
            min_vertex_conn: Some(3),
            planar: true,
            hamiltonian: Some(false),
            ..Default::default()
        };
        let certs = verify_spec(&g, &spec);
        let ham_cert = certs
            .iter()
            .find(|c| c.property == "hamiltonian")
            .expect("hamiltonian certificate present");
        assert!(!ham_cert.satisfied);
        assert!(ham_cert.evidence.contains("unverified_for_n_gt_20"));
    }

    #[test]
    fn unified_b7_snark() {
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
            other => panic!("expected Found for unified B7, got {:?}", other),
        }
    }

    #[test]
    fn unified_b9_ramsey() {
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
            other => panic!("expected Found for unified B9, got {:?}", other),
        }
    }

    #[test]
    fn unified_b6_spectral_gap() {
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
            other => panic!("expected Found for unified B6, got {:?}", other),
        }
    }

}
