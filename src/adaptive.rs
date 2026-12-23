//! Unified Adaptive Energy / Guided Local Search (Lagrangian SA) engine in pure Rust `std`.
//!
//! Composes arbitrary [`Constraint`]s into a dynamically weighted energy function
//! `E(G) = sum_i w_i * penalty_i(G)`. Every `reweight_every` steps, Lagrangian weights
//! of violated constraints are bumped (`w_i *= 1.15`, capped) while satisfied ones
//! decay gently back toward `1.0`, escaping local minima without problem-specific
//! shortcuts.

use crate::builders::Rng;
use crate::graph::BitGraph;
use crate::invariants::{degeneracy, domination_number};
use crate::schema::Certificate;
use crate::snark::is_bridgeless;
use crate::spectral::spectral_gap;
use crate::topology::is_planar;
use crate::witness::{clique_number, independence_number};

/// A composable graph property constraint for adaptive energy minimization.
///
/// Contract: `penalty(g) == 0.0` if and only if the constraint is satisfied on `g`.
/// Positive penalties should preferably decrease smoothly as `g` moves closer to feasibility.
pub trait Constraint {
    fn name(&self) -> &str;
    fn penalty(&self, g: &BitGraph) -> f64;
    fn verify(&self, g: &BitGraph) -> Certificate;
}

/// Result returned by [`solve_adaptive`].
#[derive(Clone, Debug)]
pub struct AdaptiveResult {
    pub found: bool,
    pub graph: BitGraph,
    pub iterations: usize,
    pub weights: Vec<(String, f64)>,
    pub certificates: Vec<Certificate>,
}

// ---------------------------------------------------------------------------
// Internal helpers (pure std, O(1) bitset ops)
// ---------------------------------------------------------------------------

#[inline]
fn all_mask(n: usize) -> u128 {
    if n == 0 {
        0
    } else if n >= 128 {
        !0u128
    } else {
        (1u128 << n) - 1
    }
}

fn count_components(g: &BitGraph) -> usize {
    let n = g.n();
    if n == 0 {
        return 0;
    }
    let all = all_mask(n);
    let mut unvisited = all;
    let mut comps = 0usize;
    while unvisited != 0 {
        let start = unvisited.trailing_zeros() as usize;
        let mut visited = 1u128 << start;
        let mut frontier = visited;
        while frontier != 0 {
            let mut next = 0u128;
            let mut f = frontier;
            while f != 0 {
                let u = f.trailing_zeros() as usize;
                next |= g.row(u);
                f &= f - 1;
            }
            next &= !visited;
            visited |= next;
            frontier = next;
        }
        unvisited &= !visited;
        comps += 1;
    }
    comps
}

#[inline]
pub(crate) fn fast_total_triangles(g: &BitGraph) -> usize {
    let n = g.n();
    if n < 3 {
        return 0;
    }
    let mut sum = 0usize;
    for u in 0..(n - 1) {
        let row_u = g.row(u);
        let mut mask = row_u & (!0u128 << (u + 1));
        while mask != 0 {
            let v = mask.trailing_zeros() as usize;
            sum += (row_u & g.row(v)).count_ones() as usize;
            mask &= mask - 1;
        }
    }
    sum / 3
}

#[inline]
pub(crate) fn fast_total_c4(g: &BitGraph) -> usize {
    let n = g.n();
    if n < 4 {
        return 0;
    }
    let mut sum = 0usize;
    for u in 0..(n - 1) {
        let row_u = g.row(u);
        if row_u == 0 {
            continue;
        }
        for v in (u + 1)..n {
            let c = (row_u & g.row(v)).count_ones() as usize;
            sum += (c * c.saturating_sub(1)) >> 1;
        }
    }
    sum / 2
}

/// Count odd-cycle conflict edges under a deterministic BFS 2-coloring.
/// Returns `0` iff `g` is bipartite. Zero heap allocations via `u128` bitsets.
fn bipartite_conflicts(g: &BitGraph) -> usize {
    let n = g.n();
    let mut unvisited = all_mask(n);
    let mut side_a = 0u128;
    let mut side_b = 0u128;

    while unvisited != 0 {
        let start = unvisited.trailing_zeros() as usize;
        let mut frontier = 1u128 << start;
        let mut visited = frontier;
        let mut in_a = true;
        while frontier != 0 {
            if in_a {
                side_a |= frontier;
            } else {
                side_b |= frontier;
            }
            let mut next = 0u128;
            let mut f = frontier;
            while f != 0 {
                let u = f.trailing_zeros() as usize;
                next |= g.row(u);
                f &= f - 1;
            }
            next &= !visited;
            visited |= next;
            frontier = next;
            in_a = !in_a;
        }
        unvisited &= !visited;
    }

    let mut conflicts = 0usize;
    let mut a = side_a;
    while a != 0 {
        let u = a.trailing_zeros() as usize;
        conflicts += (g.row(u) & side_a).count_ones() as usize;
        a &= a - 1;
    }
    let mut b = side_b;
    while b != 0 {
        let u = b.trailing_zeros() as usize;
        conflicts += (g.row(u) & side_b).count_ones() as usize;
        b &= b - 1;
    }
    conflicts / 2
}

/// Count bridges via Tarjan's O(n + m) DFS. Zero heap allocations for `n <= 128`.
fn count_bridges(g: &BitGraph) -> usize {
    let n = g.n();
    if n <= 1 {
        return 0;
    }
    let mut disc = [0u8; 128];
    let mut low = [0u8; 128];
    let mut timer = 0u8;
    let mut bridges = 0usize;

    fn dfs(
        g: &BitGraph,
        u: usize,
        parent: usize,
        timer: &mut u8,
        disc: &mut [u8; 128],
        low: &mut [u8; 128],
        bridges: &mut usize,
    ) {
        *timer += 1;
        disc[u] = *timer;
        low[u] = *timer;
        let mut mask = g.row(u);
        while mask != 0 {
            let v = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if disc[v] == 0 {
                dfs(g, v, u, timer, disc, low, bridges);
                if low[v] < low[u] {
                    low[u] = low[v];
                }
                if low[v] > disc[u] {
                    *bridges += 1;
                }
            } else if v != parent && disc[v] < low[u] {
                low[u] = disc[v];
            }
        }
    }

    for s in 0..n {
        if disc[s] == 0 {
            dfs(g, s, usize::MAX, &mut timer, &mut disc, &mut low, &mut bridges);
        }
    }
    bridges
}

/// Count cliques of exact size `size` within `adj[cand]`, stopping early once `total >= cap`.
fn count_cliques_capped(adj: &[u128], mut cand: u128, size: usize, cap: usize, total: &mut usize) {
    if *total >= cap {
        return;
    }
    if size == 0 {
        *total += 1;
        return;
    }
    let cnt = cand.count_ones() as usize;
    if cnt < size {
        return;
    }
    if size == 1 {
        *total = (*total + cnt).min(cap);
        return;
    }
    if size == 2 {
        while cand != 0 {
            let w = cand.trailing_zeros() as usize;
            cand &= !(1u128 << w);
            *total += (adj[w] & cand).count_ones() as usize;
            if *total >= cap {
                *total = cap;
                return;
            }
        }
        return;
    }
    while (cand.count_ones() as usize) >= size {
        let w = cand.trailing_zeros() as usize;
        cand &= !(1u128 << w);
        let next = cand & adj[w];
        if (next.count_ones() as usize) >= size - 1 {
            count_cliques_capped(adj, next, size - 1, cap, total);
            if *total >= cap {
                return;
            }
        }
    }
}

/// Smooth penalty for cycles strictly shorter than `min_girth` (assuming `min_girth >= 4`).
fn short_cycle_penalty(g: &BitGraph, min_girth: usize) -> f64 {
    if min_girth <= 3 {
        return 0.0;
    }
    let tri = fast_total_triangles(g);
    if min_girth == 4 {
        return tri as f64;
    }
    let c4 = fast_total_c4(g);
    let base = (tri * 3 + c4) as f64;
    if min_girth == 5 {
        return base;
    }
    // For min_girth >= 6, add per-vertex BFS shortest-cycle violations (< min_girth).
    // Uses stack buffers for zero heap allocation (n <= 128).
    let n = g.n();
    let mut extra = 0usize;
    let mut dist = [u8::MAX; 128];
    let mut parent = [u8::MAX; 128];
    let mut queue = [0u8; 128];
    for s in 0..n {
        dist[..n].fill(u8::MAX);
        parent[..n].fill(u8::MAX);
        dist[s] = 0;
        queue[0] = s as u8;
        let mut head = 0usize;
        let mut tail = 1usize;
        let mut best_len = min_girth;
        while head < tail {
            let u = queue[head] as usize;
            head += 1;
            let du = dist[u] as usize;
            if du * 2 >= best_len {
                break;
            }
            let mut mask = g.row(u);
            while mask != 0 {
                let v = mask.trailing_zeros() as usize;
                if dist[v] == u8::MAX {
                    dist[v] = (du + 1) as u8;
                    parent[v] = u as u8;
                    queue[tail] = v as u8;
                    tail += 1;
                } else if parent[u] as usize != v {
                    let cyc = du + dist[v] as usize + 1;
                    if cyc < best_len {
                        best_len = cyc;
                    }
                }
                mask &= mask - 1;
            }
        }
        if best_len < min_girth {
            extra += min_girth - best_len;
        }
    }
    base + extra as f64
}

/// Number of vertices remaining in the `(k + 1)`-core after peeling vertices of degree `<= k`.
fn core_excess_size(g: &BitGraph, k: usize) -> usize {
    let n = g.n();
    let mut rem = all_mask(n);
    loop {
        let mut changed = false;
        let mut scan = rem;
        while scan != 0 {
            let u = scan.trailing_zeros() as usize;
            if (g.row(u) & rem).count_ones() as usize <= k {
                rem &= !(1u128 << u);
                changed = true;
            }
            scan &= scan - 1;
        }
        if !changed {
            break;
        }
    }
    rem.count_ones() as usize
}

/// After greedily selecting `k` vertices maximizing newly dominated coverage,
/// return how many vertices remain undominated.
fn greedy_undominated_after_k(g: &BitGraph, k: usize) -> usize {
    let n = g.n();
    if n == 0 {
        return 0;
    }
    let mut undom = all_mask(n);
    let mut avail = undom;
    for _ in 0..k {
        if undom == 0 {
            break;
        }
        let mut best_v = usize::MAX;
        let mut best_cov = 0usize;
        let mut scan = avail;
        while scan != 0 {
            let v = scan.trailing_zeros() as usize;
            let closed = g.row(v) | (1u128 << v);
            let cov = (closed & undom).count_ones() as usize;
            if cov > best_cov {
                best_cov = cov;
                best_v = v;
            }
            scan &= scan - 1;
        }
        if best_v == usize::MAX {
            break;
        }
        let closed = g.row(best_v) | (1u128 << best_v);
        undom &= !closed;
        avail &= !(1u128 << best_v);
    }
    undom.count_ones() as usize
}

// ---------------------------------------------------------------------------
// Concrete composable constraints
// ---------------------------------------------------------------------------

/// Requires `g` to be connected (1 connected component, or `n <= 1`).
#[derive(Clone, Debug, Default)]
pub struct ConnectedConstraint;

impl Constraint for ConnectedConstraint {
    fn name(&self) -> &str {
        "connected"
    }

    fn penalty(&self, g: &BitGraph) -> f64 {
        if g.n() <= 1 {
            return 0.0;
        }
        let comps = count_components(g);
        comps.saturating_sub(1) as f64
    }

    fn verify(&self, g: &BitGraph) -> Certificate {
        let ok = g.is_connected();
        let comps = count_components(g);
        Certificate {
            property: self.name().to_string(),
            satisfied: ok,
            evidence: format!("components={comps}"),
        }
    }
}

/// Requires `g` to be bipartite (2-colorable).
#[derive(Clone, Debug, Default)]
pub struct BipartiteConstraint;

impl Constraint for BipartiteConstraint {
    fn name(&self) -> &str {
        "bipartite"
    }

    fn penalty(&self, g: &BitGraph) -> f64 {
        bipartite_conflicts(g) as f64
    }

    fn verify(&self, g: &BitGraph) -> Certificate {
        let ok = g.is_bipartite();
        Certificate {
            property: self.name().to_string(),
            satisfied: ok,
            evidence: if ok {
                "2-colorable".to_string()
            } else {
                format!("bfs_conflicts={}", bipartite_conflicts(g))
            },
        }
    }
}

/// Requires `g` to contain no triangles (`K_3`).
#[derive(Clone, Debug, Default)]
pub struct TriangleFreeConstraint;

impl Constraint for TriangleFreeConstraint {
    fn name(&self) -> &str {
        "triangle_free"
    }

    fn penalty(&self, g: &BitGraph) -> f64 {
        fast_total_triangles(g) as f64
    }

    fn verify(&self, g: &BitGraph) -> Certificate {
        let t = fast_total_triangles(g);
        Certificate {
            property: self.name().to_string(),
            satisfied: t == 0,
            evidence: format!("triangles={t}"),
        }
    }
}

/// Requires `g` to have girth at least `self.0` (acyclic graphs satisfy any minimum girth).
#[derive(Clone, Debug)]
pub struct MinGirthConstraint(pub usize);

impl Constraint for MinGirthConstraint {
    fn name(&self) -> &str {
        "min_girth"
    }

    fn penalty(&self, g: &BitGraph) -> f64 {
        short_cycle_penalty(g, self.0)
    }

    fn verify(&self, g: &BitGraph) -> Certificate {
        let girth = g.girth();
        let ok = match girth {
            None => true,
            Some(gv) => gv >= self.0,
        };
        Certificate {
            property: format!("min_girth>={}", self.0),
            satisfied: ok,
            evidence: match girth {
                None => "acyclic".to_string(),
                Some(gv) => format!("girth={gv}"),
            },
        }
    }
}

/// Requires every vertex of `g` to have degree at most `self.0`.
#[derive(Clone, Debug)]
pub struct MaxDegreeConstraint(pub usize);

impl Constraint for MaxDegreeConstraint {
    fn name(&self) -> &str {
        "max_degree"
    }

    fn penalty(&self, g: &BitGraph) -> f64 {
        let max_d = self.0;
        let mut excess = 0usize;
        for u in 0..g.n() {
            excess += g.degree(u).saturating_sub(max_d);
        }
        excess as f64
    }

    fn verify(&self, g: &BitGraph) -> Certificate {
        let actual = (0..g.n()).map(|u| g.degree(u)).max().unwrap_or(0);
        Certificate {
            property: format!("max_degree<={}", self.0),
            satisfied: actual <= self.0,
            evidence: format!("max_degree={actual}"),
        }
    }
}

/// Requires `g` to be connected with exact diameter equal to `self.0`.
#[derive(Clone, Debug)]
pub struct ExactDiameterConstraint(pub usize);

impl Constraint for ExactDiameterConstraint {
    fn name(&self) -> &str {
        "exact_diameter"
    }

    fn penalty(&self, g: &BitGraph) -> f64 {
        let n = g.n();
        let target = self.0;
        if n <= 1 {
            return target as f64;
        }
        let all = all_mask(n);
        let mut adj = [0u128; 128];
        for u in 0..n {
            adj[u] = g.row(u);
        }

        let mut max_dist = 0usize;
        let mut unreach_pairs = 0usize;
        let mut far_pairs = 0usize;

        for s in 0..n {
            let bit_s = 1u128 << s;
            let n1 = adj[s];
            if n1 == 0 {
                unreach_pairs += n - 1;
                continue;
            }
            if max_dist < 1 {
                max_dist = 1;
            }
            if 1 > target {
                far_pairs += n1.count_ones() as usize;
            }
            let mut visited = bit_s | n1;
            if visited == all {
                continue;
            }
            let mut frontier = n1;
            let mut d = 1usize;
            while frontier != 0 {
                let mut next = 0u128;
                let mut f = frontier;
                while f != 0 {
                    let u = f.trailing_zeros() as usize;
                    next |= adj[u];
                    f &= f - 1;
                }
                next &= !visited;
                if next == 0 {
                    break;
                }
                d += 1;
                if d > max_dist {
                    max_dist = d;
                }
                if d > target {
                    far_pairs += next.count_ones() as usize;
                }
                visited |= next;
                if visited == all {
                    break;
                }
                frontier = next;
            }
            if visited != all {
                unreach_pairs += n - visited.count_ones() as usize;
            }
        }

        if unreach_pairs > 0 {
            unreach_pairs as f64 + n as f64
        } else if max_dist > target {
            far_pairs as f64 + (max_dist - target) as f64
        } else if max_dist < target {
            (target - max_dist) as f64
        } else {
            0.0
        }
    }

    fn verify(&self, g: &BitGraph) -> Certificate {
        let d = g.diameter();
        let ok = d == Some(self.0);
        Certificate {
            property: format!("exact_diameter=={}", self.0),
            satisfied: ok,
            evidence: match d {
                None => "disconnected".to_string(),
                Some(dv) => format!("diameter={dv}"),
            },
        }
    }
}

/// Requires `g` to be connected and contain no bridge edges.
#[derive(Clone, Debug, Default)]
pub struct BridgelessConstraint;

impl Constraint for BridgelessConstraint {
    fn name(&self) -> &str {
        "bridgeless"
    }

    fn penalty(&self, g: &BitGraph) -> f64 {
        if g.n() <= 1 {
            return 0.0;
        }
        let comps = count_components(g);
        let bridges = count_bridges(g);
        (comps.saturating_sub(1) * 2 + bridges) as f64
    }

    fn verify(&self, g: &BitGraph) -> Certificate {
        let ok = is_bridgeless(g);
        let bridges = count_bridges(g);
        Certificate {
            property: self.name().to_string(),
            satisfied: ok,
            evidence: format!("connected={}, bridges={bridges}", g.is_connected()),
        }
    }
}

/// Requires the clique number `ω(g) <= self.0`.
#[derive(Clone, Debug)]
pub struct MaxCliqueConstraint(pub usize);

impl Constraint for MaxCliqueConstraint {
    fn name(&self) -> &str {
        "max_clique"
    }

    fn penalty(&self, g: &BitGraph) -> f64 {
        let forbid = self.0 + 1;
        let n = g.n();
        if forbid > n {
            return 0.0;
        }
        match forbid {
            1 => n as f64,
            2 => g.m() as f64,
            3 => fast_total_triangles(g) as f64,
            _ => {
                let mut adj = [0u128; 128];
                for u in 0..n {
                    adj[u] = g.row(u);
                }
                let mut total = 0usize;
                count_cliques_capped(&adj[..n], all_mask(n), forbid, 256, &mut total);
                total as f64
            }
        }
    }

    fn verify(&self, g: &BitGraph) -> Certificate {
        let omega = clique_number(g);
        Certificate {
            property: format!("max_clique<={}", self.0),
            satisfied: omega <= self.0,
            evidence: format!("omega={omega}"),
        }
    }
}

/// Requires the independence number `α(g) <= self.0`.
#[derive(Clone, Debug)]
pub struct MaxIndepConstraint(pub usize);

impl Constraint for MaxIndepConstraint {
    fn name(&self) -> &str {
        "max_indep"
    }

    fn penalty(&self, g: &BitGraph) -> f64 {
        let forbid = self.0 + 1;
        let n = g.n();
        if forbid > n {
            return 0.0;
        }
        if forbid == 1 {
            return n as f64;
        }
        let max_edges = n * (n.saturating_sub(1)) / 2;
        if forbid == 2 {
            return max_edges.saturating_sub(g.m()) as f64;
        }
        let all = all_mask(n);
        let mut comp = [0u128; 128];
        for u in 0..n {
            comp[u] = all & !g.row(u) & !(1u128 << u);
        }
        let mut total = 0usize;
        count_cliques_capped(&comp[..n], all, forbid, 256, &mut total);
        total as f64
    }

    fn verify(&self, g: &BitGraph) -> Certificate {
        let alpha = independence_number(g);
        Certificate {
            property: format!("max_indep<={}", self.0),
            satisfied: alpha <= self.0,
            evidence: format!("alpha={alpha}"),
        }
    }
}

/// Requires the domination number `γ(g) <= self.0`.
#[derive(Clone, Debug)]
pub struct MaxDominationConstraint(pub usize);

impl Constraint for MaxDominationConstraint {
    fn name(&self) -> &str {
        "max_domination"
    }

    fn penalty(&self, g: &BitGraph) -> f64 {
        let dom = domination_number(g);
        if dom <= self.0 {
            return 0.0;
        }
        let resid = greedy_undominated_after_k(g, self.0);
        (dom - self.0) as f64 + (resid as f64) / (g.n().max(1) as f64)
    }

    fn verify(&self, g: &BitGraph) -> Certificate {
        let dom = domination_number(g);
        Certificate {
            property: format!("max_domination<={}", self.0),
            satisfied: dom <= self.0,
            evidence: format!("gamma={dom}"),
        }
    }
}

/// Requires the degeneracy (k-core number) of `g` to be at most `self.0`.
#[derive(Clone, Debug)]
pub struct MaxDegeneracyConstraint(pub usize);

impl Constraint for MaxDegeneracyConstraint {
    fn name(&self) -> &str {
        "max_degeneracy"
    }

    fn penalty(&self, g: &BitGraph) -> f64 {
        let deg = degeneracy(g);
        if deg <= self.0 {
            return 0.0;
        }
        let core = core_excess_size(g, self.0);
        (deg - self.0) as f64 + (core as f64) / (g.n().max(1) as f64)
    }

    fn verify(&self, g: &BitGraph) -> Certificate {
        let deg = degeneracy(g);
        Certificate {
            property: format!("max_degeneracy<={}", self.0),
            satisfied: deg <= self.0,
            evidence: format!("degeneracy={deg}"),
        }
    }
}

/// Requires the adjacency spectral gap `λ1 - λ2 >= self.0`.
#[derive(Clone, Debug)]
pub struct MinSpectralGapConstraint(pub f64);

impl Constraint for MinSpectralGapConstraint {
    fn name(&self) -> &str {
        "min_spectral_gap"
    }

    fn penalty(&self, g: &BitGraph) -> f64 {
        let gap = spectral_gap(g);
        if gap >= self.0 {
            0.0
        } else {
            self.0 - gap
        }
    }

    fn verify(&self, g: &BitGraph) -> Certificate {
        let gap = spectral_gap(g);
        Certificate {
            property: format!("min_spectral_gap>={:.4}", self.0),
            satisfied: gap >= self.0,
            evidence: format!("spectral_gap={gap:.6}"),
        }
    }
}

/// Requires `g` to be planar (tested via exact DMP planarity).
#[derive(Clone, Debug, Default)]
pub struct PlanarConstraint;

impl Constraint for PlanarConstraint {
    fn name(&self) -> &str {
        "planar"
    }

    fn penalty(&self, g: &BitGraph) -> f64 {
        if is_planar(g) {
            return 0.0;
        }
        let n = g.n();
        let euler_cap = (3 * n).saturating_sub(6);
        g.m().saturating_sub(euler_cap) as f64 + 1.0
    }

    fn verify(&self, g: &BitGraph) -> Certificate {
        let ok = is_planar(g);
        Certificate {
            property: self.name().to_string(),
            satisfied: ok,
            evidence: format!("planar={ok}, n={}, m={}", g.n(), g.m()),
        }
    }
}

// ---------------------------------------------------------------------------
// Adaptive Energy / Guided Local Search (Lagrangian SA) solver
// ---------------------------------------------------------------------------

enum Move {
    TwoSwitch {
        i: usize,
        j: usize,
        u: usize,
        v: usize,
        x: usize,
        y: usize,
    },
    Swap {
        idx: usize,
        old_u: usize,
        old_v: usize,
        keep: usize,
        new_nbr: usize,
    },
    Add {
        u: usize,
        v: usize,
    },
    Remove {
        idx: usize,
        u: usize,
        v: usize,
    },
}

fn eval_penalties(g: &BitGraph, constraints: &[Box<dyn Constraint>], out: &mut [f64]) -> f64 {
    let mut sum = 0.0_f64;
    for (c, slot) in constraints.iter().zip(out.iter_mut()) {
        let p = c.penalty(g);
        *slot = p;
        sum += p;
    }
    sum
}

fn weighted_energy(penalties: &[f64], weights: &[f64]) -> f64 {
    penalties
        .iter()
        .zip(weights.iter())
        .map(|(p, w)| p * w)
        .sum()
}

fn format_weights(constraints: &[Box<dyn Constraint>], weights: &[f64]) -> Vec<(String, f64)> {
    constraints
        .iter()
        .zip(weights.iter())
        .map(|(c, &w)| (c.name().to_string(), w))
        .collect()
}

fn verify_all(g: &BitGraph, constraints: &[Box<dyn Constraint>]) -> Vec<Certificate> {
    constraints.iter().map(|c| c.verify(g)).collect()
}

/// Solve an arbitrary conjunction of [`Constraint`]s using simulated annealing with
/// Guided Local Search / Lagrangian dynamic reweighting.
///
/// - When `preserve_degrees` is `true`, only degree-preserving `two_switch` moves are used.
/// - Otherwise, single-edge swap, edge addition, and edge removal moves are mixed.
/// - Every `reweight_every` steps (200), violated constraints have their weight bumped
///   by `1.15` (capped at `50.0`), while satisfied constraints decay slightly toward `1.0`.
/// - Terminates immediately once all constraints have `penalty == 0.0` and all `verify`
///   certificates report `satisfied == true`.
pub fn solve_adaptive(
    initial: BitGraph,
    constraints: &[Box<dyn Constraint>],
    preserve_degrees: bool,
    max_iters: usize,
    seed: u64,
) -> AdaptiveResult {
    let k = constraints.len();
    let mut weights = vec![1.0_f64; k];
    let mut cur_pen = vec![0.0_f64; k];
    let mut next_pen = vec![0.0_f64; k];

    let mut g = initial;
    let mut cur_raw = eval_penalties(&g, constraints, &mut cur_pen);
    if cur_raw == 0.0 {
        let certs = verify_all(&g, constraints);
        if certs.iter().all(|c| c.satisfied) {
            return AdaptiveResult {
                found: true,
                graph: g,
                iterations: 0,
                weights: format_weights(constraints, &weights),
                certificates: certs,
            };
        }
    }

    let mut cur_energy = weighted_energy(&cur_pen, &weights);
    let mut best_raw = cur_raw;
    let mut best_graph = g.clone();
    let mut edges = g.edge_list();
    let n = g.n();
    let mut rng = Rng::new(seed);

    let reweight_every = 200usize;
    let weight_cap = 50.0_f64;
    let t_start = 2.0_f64;
    let t_min = 0.02_f64;
    let reheat_period = (max_iters / 8).max(2_000);
    let temp_alpha = (t_min / t_start).powf(1.0 / reheat_period as f64);
    let mut temp_raw = t_start;

    for iter in 0..max_iters {
        // Lagrangian / GLS dynamic reweighting
        if iter > 0 && iter % reweight_every == 0 {
            for (w, &p) in weights.iter_mut().zip(cur_pen.iter()) {
                if p > 0.0 {
                    *w = (*w * 1.15).min(weight_cap);
                } else {
                    *w = 1.0 + (*w - 1.0) * 0.9;
                }
            }
            cur_energy = weighted_energy(&cur_pen, &weights);
        }

        if iter > 0 && iter % reheat_period == 0 {
            temp_raw = t_start;
        }
        let temp = temp_raw.max(1e-4);
        temp_raw *= temp_alpha;

        let applied = if preserve_degrees {
            let m = edges.len();
            if m < 2 {
                break;
            }
            let i = rng.next_usize(m);
            let mut j = rng.next_usize(m - 1);
            if j >= i {
                j += 1;
            }
            let (u, v) = edges[i];
            let (x0, y0) = edges[j];
            let (x, y) = if rng.next_u64() & 1 == 0 {
                (x0, y0)
            } else {
                (y0, x0)
            };
            if g.two_switch(u, v, x, y) {
                Some(Move::TwoSwitch { i, j, u, v, x, y })
            } else {
                None
            }
        } else {
            if n < 2 {
                break;
            }
            let roll = rng.next_usize(10);
            if roll < 4 && !edges.is_empty() {
                // Single-edge endpoint swap: (keep, drop) -> (keep, new_nbr)
                let idx = rng.next_usize(edges.len());
                let (old_u, old_v) = edges[idx];
                let (keep, drop) = if rng.next_u64() & 1 == 0 {
                    (old_u, old_v)
                } else {
                    (old_v, old_u)
                };
                let new_nbr = rng.next_usize(n);
                if new_nbr != keep && new_nbr != drop && !g.has_edge(keep, new_nbr) {
                    g.remove_edge(old_u, old_v);
                    g.add_edge(keep, new_nbr);
                    Some(Move::Swap {
                        idx,
                        old_u,
                        old_v,
                        keep,
                        new_nbr,
                    })
                } else {
                    None
                }
            } else if roll < 7 {
                // Add a random missing edge
                let a = rng.next_usize(n);
                let b = rng.next_usize(n);
                if a != b && g.add_edge(a, b) {
                    Some(Move::Add { u: a, v: b })
                } else {
                    None
                }
            } else if !edges.is_empty() {
                // Remove a random existing edge
                let idx = rng.next_usize(edges.len());
                let (u, v) = edges[idx];
                g.remove_edge(u, v);
                Some(Move::Remove { idx, u, v })
            } else {
                None
            }
        };

        let mv = match applied {
            Some(m) => m,
            None => continue,
        };

        let next_raw = eval_penalties(&g, constraints, &mut next_pen);
        if next_raw == 0.0 {
            let certs = verify_all(&g, constraints);
            if certs.iter().all(|c| c.satisfied) {
                return AdaptiveResult {
                    found: true,
                    graph: g,
                    iterations: iter + 1,
                    weights: format_weights(constraints, &weights),
                    certificates: certs,
                };
            }
        }

        let next_energy = weighted_energy(&next_pen, &weights);
        let delta = next_energy - cur_energy;
        let accept = delta <= 0.0 || rng.next_f64() < (-delta / temp).exp();

        if accept {
            match mv {
                Move::TwoSwitch { i, j, u, v, x, y } => {
                    edges[i] = (u, y);
                    edges[j] = (x, v);
                }
                Move::Swap {
                    idx,
                    keep,
                    new_nbr,
                    ..
                } => {
                    edges[idx] = (keep, new_nbr);
                }
                Move::Add { u, v } => {
                    edges.push((u, v));
                }
                Move::Remove { idx, .. } => {
                    edges.swap_remove(idx);
                }
            }
            std::mem::swap(&mut cur_pen, &mut next_pen);
            cur_energy = next_energy;
            cur_raw = next_raw;
            if cur_raw < best_raw {
                best_raw = cur_raw;
                best_graph = g.clone();
            }
        } else {
            // Revert graph mutation
            match mv {
                Move::TwoSwitch { u, v, x, y, .. } => {
                    g.two_switch(u, y, x, v);
                }
                Move::Swap {
                    old_u,
                    old_v,
                    keep,
                    new_nbr,
                    ..
                } => {
                    g.remove_edge(keep, new_nbr);
                    g.add_edge(old_u, old_v);
                }
                Move::Add { u, v } => {
                    g.remove_edge(u, v);
                }
                Move::Remove { u, v, .. } => {
                    g.add_edge(u, v);
                }
            }
        }
    }

    let certs = verify_all(&best_graph, constraints);
    let found = certs.iter().all(|c| c.satisfied);
    AdaptiveResult {
        found,
        graph: best_graph,
        iterations: max_iters,
        weights: format_weights(constraints, &weights),
        certificates: certs,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::builders::regular_circulant;

    #[test]
    fn combined_cubic_connected_triangle_free_girth5_n10() {
        // Start from a 3-regular circulant on 10 vertices (girth 4, has C4s).
        let init = regular_circulant(10, 3).expect("circulant(10, 3) exists");
        assert!(init.total_c4() > 0);

        let constraints: Vec<Box<dyn Constraint>> = vec![
            Box::new(ConnectedConstraint),
            Box::new(TriangleFreeConstraint),
            Box::new(MinGirthConstraint(5)),
        ];

        let res = solve_adaptive(init, &constraints, true, 50_000, 42);
        assert!(
            res.found,
            "failed to find cubic connected triangle-free girth>=5 graph on n=10: certs={:?}, weights={:?}",
            res.certificates, res.weights
        );
        assert!(res.graph.degrees().into_iter().all(|d| d == 3));
        assert!(res.graph.is_connected());
        assert_eq!(res.graph.total_triangles(), 0);
        assert!(res.graph.girth().unwrap_or(usize::MAX) >= 5);
        assert!(res.certificates.iter().all(|c| c.satisfied));
    }

    #[test]
    fn combined_connected_triangle_free_exact_diam2_max_deg4_n10() {
        // Start from an empty graph on 10 vertices with free add/remove/swap moves.
        let init = BitGraph::empty(10);
        let constraints: Vec<Box<dyn Constraint>> = vec![
            Box::new(ConnectedConstraint),
            Box::new(TriangleFreeConstraint),
            Box::new(ExactDiameterConstraint(2)),
            Box::new(MaxDegreeConstraint(4)),
        ];

        let res = solve_adaptive(init, &constraints, false, 100_000, 7);
        assert!(
            res.found,
            "failed to find connected triangle-free diam=2 max_deg<=4 graph on n=10: certs={:?}, weights={:?}",
            res.certificates, res.weights
        );
        assert!(res.graph.is_connected());
        assert_eq!(res.graph.total_triangles(), 0);
        assert_eq!(res.graph.diameter(), Some(2));
        assert!(res.graph.degrees().into_iter().all(|d| d <= 4));
        assert!(res.certificates.iter().all(|c| c.satisfied));
    }

    #[test]
    fn combined_cubic_bridgeless_max_domination3_n10() {
        let init = regular_circulant(10, 3).expect("circulant(10, 3) exists");
        let constraints: Vec<Box<dyn Constraint>> = vec![
            Box::new(BridgelessConstraint),
            Box::new(MaxDominationConstraint(3)),
            Box::new(MinGirthConstraint(5)),
        ];

        let res = solve_adaptive(init, &constraints, true, 50_000, 123);
        assert!(
            res.found,
            "failed to find cubic bridgeless girth>=5 domination<=3 graph on n=10: certs={:?}, weights={:?}",
            res.certificates, res.weights
        );
        assert!(res.graph.degrees().into_iter().all(|d| d == 3));
        assert!(is_bridgeless(&res.graph));
        assert!(domination_number(&res.graph) <= 3);
        assert!(res.graph.girth().unwrap_or(usize::MAX) >= 5);
        assert!(res.certificates.iter().all(|c| c.satisfied));
    }

    #[test]
    fn constraint_penalties_zero_iff_satisfied() {
        // K4: planar, connected, bridgeless, not bipartite, has triangles, omega=4, alpha=1, deg=3, gamma=1
        let mut k4 = BitGraph::empty(4);
        for u in 0..4 {
            for v in (u + 1)..4 {
                k4.add_edge(u, v);
            }
        }
        assert_eq!(ConnectedConstraint.penalty(&k4), 0.0);
        assert_eq!(BridgelessConstraint.penalty(&k4), 0.0);
        assert_eq!(PlanarConstraint.penalty(&k4), 0.0);
        assert_eq!(MaxDegreeConstraint(3).penalty(&k4), 0.0);
        assert!(MaxDegreeConstraint(2).penalty(&k4) > 0.0);
        assert!(BipartiteConstraint.penalty(&k4) > 0.0);
        assert!(TriangleFreeConstraint.penalty(&k4) > 0.0);
        assert_eq!(MaxCliqueConstraint(4).penalty(&k4), 0.0);
        assert!(MaxCliqueConstraint(3).penalty(&k4) > 0.0);
        assert_eq!(MaxIndepConstraint(1).penalty(&k4), 0.0);
        assert_eq!(MaxDominationConstraint(1).penalty(&k4), 0.0);
        assert_eq!(MaxDegeneracyConstraint(3).penalty(&k4), 0.0);
        assert!(MaxDegeneracyConstraint(2).penalty(&k4) > 0.0);
        assert_eq!(MinSpectralGapConstraint(3.5).penalty(&k4), 0.0);
        assert!(MinSpectralGapConstraint(4.5).penalty(&k4) > 0.0);
    }
}
