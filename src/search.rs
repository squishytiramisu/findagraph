use crate::adaptive::{
    fast_total_triangles, solve_adaptive, BipartiteConstraint, BridgelessConstraint,
    ConnectedConstraint, Constraint, ExactDiameterConstraint, MaxCliqueConstraint,
    MaxDegeneracyConstraint, MaxDegreeConstraint, MaxDominationConstraint, MaxIndepConstraint,
    MinGirthConstraint, MinSpectralGapConstraint, PlanarConstraint, TriangleFreeConstraint,
};
use crate::builders::{seed_for_spec, Rng};
use crate::bits::Bits;
use crate::graph::Graph;
use crate::propagator::check_feasibility;
use crate::schema::{Certificate, SearchResult, Spec};

#[inline]
fn norm(u: usize, v: usize) -> (usize, usize) {
    if u < v {
        (u, v)
    } else {
        (v, u)
    }
}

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

#[inline]
fn all_satisfied(certs: &[Certificate]) -> bool {
    certs.iter().all(|c| c.satisfied)
}

/// Produce a verification certificate for every active constraint in `spec`.
pub fn verify_spec<B: Bits>(g: &Graph<B>, spec: &Spec) -> Vec<Certificate> {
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
        if g.n() <= 20 {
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

/// Smooth pairwise distance penalty for pairs exceeding `target` distance.
/// Returns the sum over unordered pairs `(u, v)` of `(dist - target)^2` for `dist > target`,
/// plus a large finite penalty per unreachable unordered pair.
fn diameter_excess_penalty<B: Bits>(g: &Graph<B>, target: usize) -> f64 {
    let n = g.n();
    if n <= 1 {
        return 0.0;
    }
    let mut total = 0.0f64;
    for s in 0..n {
        let mut visited: B = B::bit(s);
        let mut frontier: B = visited;
        let mut d = 0usize;
        while frontier != B::ZERO {
            d += 1;
            let mut next = B::ZERO;
            let mut f = frontier;
            while f != B::ZERO {
                let u = f.trailing_zeros() as usize;
                next |= g.row(u);
                f.clear_lowest();
            }
            next &= !visited;
            if next != B::ZERO && d > target {
                let excess = (d - target) as f64;
                total += (next.count_ones() as f64) * excess * excess;
            }
            visited |= next;
            frontier = next;
        }
        let unreach = n - visited.count_ones() as usize;
        if unreach > 0 {
            total += (unreach as f64) * 25.0;
        }
    }
    total * 0.5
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

/// Map all supported `Spec` properties into composable [`Constraint`] objects
/// for [`solve_adaptive`]. Returns `(constraints, fully_covered)`.
fn build_adaptive_constraints<B: Bits>(spec: &Spec) -> (Vec<Box<dyn Constraint<B>>>, bool) {
    let mut constraints: Vec<Box<dyn Constraint<B>>> = Vec::new();
    if spec.connected {
        constraints.push(Box::new(ConnectedConstraint));
    }
    if spec.bipartite {
        constraints.push(Box::new(BipartiteConstraint));
    }
    if spec.triangle_free {
        constraints.push(Box::new(TriangleFreeConstraint));
    }
    if let Some(min_g) = spec.min_girth {
        constraints.push(Box::new(MinGirthConstraint(min_g)));
    }
    if let Some(max_deg) = spec.max_degree {
        constraints.push(Box::new(MaxDegreeConstraint(max_deg)));
    }
    if let Some(exact_d) = spec.exact_diameter {
        constraints.push(Box::new(ExactDiameterConstraint(exact_d)));
    }
    if spec.bridgeless {
        constraints.push(Box::new(BridgelessConstraint));
    }
    if let Some(max_c) = spec.max_clique {
        constraints.push(Box::new(MaxCliqueConstraint(max_c)));
    }
    if let Some(max_i) = spec.max_indep {
        constraints.push(Box::new(MaxIndepConstraint(max_i)));
    }
    if let Some(max_dom) = spec.max_domination {
        constraints.push(Box::new(MaxDominationConstraint(max_dom)));
    }
    if let Some(max_deg_k) = spec.max_degeneracy {
        constraints.push(Box::new(MaxDegeneracyConstraint(max_deg_k)));
    }
    if let Some(min_gap) = spec.min_spectral_gap {
        constraints.push(Box::new(MinSpectralGapConstraint(min_gap)));
    }
    if spec.planar {
        constraints.push(Box::new(PlanarConstraint));
    }

    let fully_covered = spec.m.is_none()
        && spec.max_diameter.is_none()
        && spec.min_vertex_conn.is_none()
        && spec.hamiltonian.is_none()
        && spec.exact_clique.is_none()
        && spec.exact_indep.is_none()
        && spec.max_chromatic.is_none()
        && spec.exact_chromatic.is_none()
        && spec.exact_chromatic_index.is_none();

    (constraints, fully_covered)
}

/// Solve a graph specification via feasibility propagation, adaptive GLS/SA, and multi-restart simulated annealing.
///
/// Impossibility proofs work for any `n`, but a search needs `n <= B::CAPACITY`; pick `B` with
/// [`with_row_type!`](crate::with_row_type). Larger sizes return `BudgetExhausted` with the size
/// error in `violated`.
pub fn solve<B: Bits>(spec: &Spec, max_iters: usize, seed: u64) -> SearchResult<B> {
    if let Some(SearchResult::Unsat {
        reason,
        conflicting,
        derivation,
    }) = check_feasibility(spec)
    {
        return SearchResult::Unsat {
            reason,
            conflicting,
            derivation,
        };
    }
    if spec.n > B::CAPACITY {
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

    let preserve_degrees = spec.regular.is_some() || spec.degree_seq.is_some();

    // Unified adaptive GLS/SA path when all active constraints map directly to `adaptive::Constraint`.
    let (adaptive_constraints, fully_covered) = build_adaptive_constraints(spec);
    if fully_covered && !adaptive_constraints.is_empty() {
        let mut seed_rng = Rng::new(seed);
        if let Some(init) = seed_for_spec(spec, &mut seed_rng) {
            let res = solve_adaptive(
                init,
                &adaptive_constraints,
                preserve_degrees,
                max_iters,
                seed ^ 0xA24B_AED4_963E_E407,
            );
            if res.found {
                let certs = verify_spec(&res.graph, spec);
                if all_satisfied(&certs) {
                    return SearchResult::Found {
                        graph: res.graph,
                        certificates: certs,
                    };
                }
            }
        }
    }

    // Specialized search solver for snarks (3-regular, bridgeless, chi' = 4)
    if spec.regular == Some(3) && spec.bridgeless && spec.exact_chromatic_index == Some(4) {
        if let Some(g) = crate::snark::find_snark(spec.n, max_iters, seed) {
            let certs = verify_spec(&g, spec);
            if all_satisfied(&certs) {
                return SearchResult::Found {
                    graph: g,
                    certificates: certs,
                };
            }
        }
    }

    // Specialized search solver for Ramsey witnesses (bounded clique and independence number)
    if (spec.max_clique.is_some() || spec.exact_clique.is_some())
        && (spec.max_indep.is_some() || spec.exact_indep.is_some())
        && spec.regular.is_none()
        && spec.degree_seq.is_none()
    {
        let max_c = spec.exact_clique.or(spec.max_clique).unwrap();
        let max_i = spec.exact_indep.or(spec.max_indep).unwrap();
        if let Some(g) =
            crate::witness::find_ramsey_witness(spec.n, max_c, max_i, max_iters, seed)
        {
            let certs = verify_spec(&g, spec);
            if all_satisfied(&certs) {
                return SearchResult::Found {
                    graph: g,
                    certificates: certs,
                };
            }
        }
    }

    // Specialized spectral gap optimizer for k-regular graphs
    if let (Some(k), Some(_min_gap)) = (spec.regular, spec.min_spectral_gap) {
        let opt_iters = (max_iters / 20).max(500).min(3_000);
        if let Some((g, _gap)) =
            crate::spectral::optimize_spectral_gap_regular(spec.n, k, opt_iters, seed)
        {
            let certs = verify_spec(&g, spec);
            if all_satisfied(&certs) {
                return SearchResult::Found {
                    graph: g,
                    certificates: certs,
                };
            }
        }
    }

    let restarts = if max_iters >= 5 { 5usize } else { 1usize };
    let base_iters = max_iters / restarts;
    let extra_iters = max_iters % restarts;

    let add_prob = if spec.max_degree.is_some() && spec.m.is_none() {
        0.65
    } else {
        0.5
    };

    let mut global_best_graph: Option<Graph<B>> = None;
    let mut global_best_energy = f64::INFINITY;
    let mut total_iters = 0usize;
    let sorted_target_deg: Option<Vec<usize>> = spec.degree_seq.as_ref().map(|seq| {
        let mut s = seq.clone();
        s.sort_unstable();
        s
    });
    let sorted_target_deg_ref = sorted_target_deg.as_deref();

    for restart in 0..restarts {
        let r_seed = seed.wrapping_add((restart as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut builder_rng = Rng::new(r_seed);
        let Some(mut g) = seed_for_spec(spec, &mut builder_rng) else {
            if restart == 0 && global_best_graph.is_none() {
                return SearchResult::BudgetExhausted {
                    iterations: 0,
                    best_graph: None,
                    best_energy: f64::INFINITY,
                    violated: vec!["seed_construction_failed".to_string()],
                };
            }
            continue;
        };

        let init_certs = verify_spec(&g, spec);
        if all_satisfied(&init_certs) {
            return SearchResult::Found {
                graph: g,
                certificates: init_certs,
            };
        }

        let mut rng = Rng::new(r_seed ^ 0x517C_C1B7_2722_0A95);
        let mut cur_e = energy_with_cache(&g, spec, sorted_target_deg_ref);

        if cur_e < global_best_energy {
            global_best_energy = cur_e;
            global_best_graph = Some(g.clone());
        }

        if cur_e == 0.0 {
            let certs = verify_spec(&g, spec);
            if all_satisfied(&certs) {
                return SearchResult::Found {
                    graph: g,
                    certificates: certs,
                };
            }
        }

        let n = g.n();
        let mut edges = g.edge_list();
        let mut keep_bipartite = spec.bipartite && g.is_bipartite();

        let iters_this = base_iters + usize::from(restart < extra_iters);
        let t_start = 4.0f64;
        let t_end = 0.01f64;
        let alpha = if iters_this > 1 {
            (t_end / t_start).powf(1.0 / (iters_this as f64 - 1.0))
        } else {
            1.0
        };
        let mut temp = t_start;

        for _ in 0..iters_this {
            total_iters += 1;
            if preserve_degrees {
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
                        if keep_bipartite && !g.is_bipartite() {
                            g.two_switch(u, y, x, v);
                        } else {
                            let new_e = energy_with_cache(&g, spec, sorted_target_deg_ref);
                            let accept = new_e <= cur_e
                                || rng.next_f64() < (-(new_e - cur_e) / temp).exp();
                            if accept {
                                edges[i] = norm(u, y);
                                edges[j] = norm(x, v);
                                cur_e = new_e;
                                if spec.bipartite && !keep_bipartite && g.is_bipartite() {
                                    keep_bipartite = true;
                                }
                            } else {
                                g.two_switch(u, y, x, v);
                            }
                        }
                    }
                }
            } else if n >= 2 {
                let can_change_m = spec.m.is_none();
                let do_add_or_remove = can_change_m && (rng.next_f64() < 0.55);

                if do_add_or_remove {
                    let do_add = edges.is_empty() || (rng.next_f64() < add_prob);
                    if do_add {
                        let a = rng.next_usize(n);
                        let mut b = rng.next_usize(n - 1);
                        if b >= a {
                            b += 1;
                        }
                        let deg_ok = spec
                            .max_degree
                            .map_or(true, |md| g.degree(a) < md && g.degree(b) < md);
                        if deg_ok && g.add_edge(a, b) {
                            if keep_bipartite && !g.is_bipartite() {
                                g.remove_edge(a, b);
                            } else {
                                let new_e = energy_with_cache(&g, spec, sorted_target_deg_ref);
                                let accept = new_e <= cur_e
                                    || rng.next_f64() < (-(new_e - cur_e) / temp).exp();
                                if accept {
                                    edges.push(norm(a, b));
                                    cur_e = new_e;
                                    if spec.bipartite && !keep_bipartite && g.is_bipartite() {
                                        keep_bipartite = true;
                                    }
                                } else {
                                    g.remove_edge(a, b);
                                }
                            }
                        }
                    } else {
                        let idx = rng.next_usize(edges.len());
                        let (u, v) = edges[idx];
                        if g.remove_edge(u, v) {
                            let new_e = energy_with_cache(&g, spec, sorted_target_deg_ref);
                            let accept = new_e <= cur_e
                                || rng.next_f64() < (-(new_e - cur_e) / temp).exp();
                            if accept {
                                edges.swap_remove(idx);
                                cur_e = new_e;
                                if spec.bipartite && !keep_bipartite && g.is_bipartite() {
                                    keep_bipartite = true;
                                }
                            } else {
                                g.add_edge(u, v);
                            }
                        }
                    }
                } else if !edges.is_empty() {
                    // Single-edge move: remove a random edge and add a random non-edge (keeps m fixed).
                    let idx = rng.next_usize(edges.len());
                    let (u, v) = edges[idx];
                    let a = rng.next_usize(n);
                    let mut b = rng.next_usize(n - 1);
                    if b >= a {
                        b += 1;
                    }
                    if g.remove_edge(u, v) {
                        let deg_ok = spec
                            .max_degree
                            .map_or(true, |md| g.degree(a) < md && g.degree(b) < md);
                        if deg_ok && g.add_edge(a, b) {
                            if keep_bipartite && !g.is_bipartite() {
                                g.remove_edge(a, b);
                                g.add_edge(u, v);
                            } else {
                                let new_e = energy_with_cache(&g, spec, sorted_target_deg_ref);
                                let accept = new_e <= cur_e
                                    || rng.next_f64() < (-(new_e - cur_e) / temp).exp();
                                if accept {
                                    edges[idx] = norm(a, b);
                                    cur_e = new_e;
                                    if spec.bipartite && !keep_bipartite && g.is_bipartite() {
                                        keep_bipartite = true;
                                    }
                                } else {
                                    g.remove_edge(a, b);
                                    g.add_edge(u, v);
                                }
                            }
                        } else {
                            g.add_edge(u, v);
                        }
                    }
                }
            }

            if cur_e < global_best_energy {
                global_best_energy = cur_e;
                global_best_graph = Some(g.clone());
            }

            if cur_e == 0.0 {
                let certs = verify_spec(&g, spec);
                if all_satisfied(&certs) {
                    return SearchResult::Found {
                        graph: g,
                        certificates: certs,
                    };
                }
            }

            temp *= alpha;
        }
    }

    let violated = global_best_graph
        .as_ref()
        .map(|best_g| {
            verify_spec(best_g, spec)
                .into_iter()
                .filter(|c| !c.satisfied)
                .map(|c| c.property)
                .collect()
        })
        .unwrap_or_else(|| vec!["seed_construction_failed".to_string()]);

    SearchResult::BudgetExhausted {
        iterations: total_iters,
        best_graph: global_best_graph,
        best_energy: global_best_energy,
        violated,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
