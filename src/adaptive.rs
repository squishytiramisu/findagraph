//! The constraints that searches and queries are made of, and a search from a given graph.

use crate::anneal::{Annealer, Moves};
use crate::bits::Bits;
use crate::facts::Facts;
use crate::graph::{DfsEvent, Graph, LowpointDfs};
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
pub trait Constraint<B: Bits = u128> {
    fn name(&self) -> &str;
    fn penalty(&self, g: &Graph<B>) -> f64;
    /// [`Constraint::penalty`] with the values that the search already has.
    fn penalty_from(&self, g: &Graph<B>, _facts: &Facts) -> f64 {
        self.penalty(g)
    }
    fn verify(&self, g: &Graph<B>) -> Certificate;
    /// Rough class of the time that the penalty takes: 0 for degrees, 1 for a walk through the
    /// graph, 2 for one from every vertex, 3 and more for a search. Quick ones are checked first.
    fn effort(&self) -> u8 {
        1
    }
    /// The constraint fails on graphs with a cycle shorter than this.
    fn least_girth(&self) -> usize {
        0
    }
    /// Whether `penalty` takes long. The search then calls it only on graphs that satisfy all
    /// other constraints.
    fn costly(&self) -> bool {
        false
    }
}

/// Result returned by [`solve_adaptive`].
#[derive(Clone, Debug)]
pub struct AdaptiveResult<B: Bits = u128> {
    pub found: bool,
    pub graph: Graph<B>,
    pub iterations: usize,
    pub weights: Vec<(String, f64)>,
    pub certificates: Vec<Certificate>,
}

// ---------------------------------------------------------------------------
// Internal helpers (pure std, O(1) bitset ops)
// ---------------------------------------------------------------------------

fn count_components<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    if n == 0 {
        return 0;
    }
    let all = B::first(n);
    let mut unvisited = all;
    let mut comps = 0usize;
    while unvisited != B::ZERO {
        let start = unvisited.trailing_zeros() as usize;
        let mut visited = B::bit(start);
        let mut frontier = visited;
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
        unvisited &= !visited;
        comps += 1;
    }
    comps
}

#[inline]
pub(crate) fn fast_total_triangles<B: Bits>(g: &Graph<B>) -> u64 {
    let n = g.n();
    if n < 3 {
        return 0;
    }
    let mut sum = 0u64;
    for u in 0..(n - 1) {
        let row_u = g.row(u);
        let mut mask = row_u & B::at_least(u + 1);
        while mask != B::ZERO {
            let v = mask.trailing_zeros() as usize;
            sum += (row_u & g.row(v)).count_ones() as u64;
            mask.clear_lowest();
        }
    }
    sum / 3
}

/// Count odd-cycle conflict edges under a deterministic BFS 2-coloring.
/// Returns `0` iff `g` is bipartite.
fn bipartite_conflicts<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    let mut unvisited = B::first(n);
    let mut side_a = B::ZERO;
    let mut side_b = B::ZERO;

    while unvisited != B::ZERO {
        let start = unvisited.trailing_zeros() as usize;
        let mut frontier = B::bit(start);
        let mut visited = frontier;
        let mut in_a = true;
        while frontier != B::ZERO {
            if in_a {
                side_a |= frontier;
            } else {
                side_b |= frontier;
            }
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
            in_a = !in_a;
        }
        unvisited &= !visited;
    }

    let mut conflicts = 0usize;
    let mut a = side_a;
    while a != B::ZERO {
        let u = a.trailing_zeros() as usize;
        conflicts += (g.row(u) & side_a).count_ones() as usize;
        a.clear_lowest();
    }
    let mut b = side_b;
    while b != B::ZERO {
        let u = b.trailing_zeros() as usize;
        conflicts += (g.row(u) & side_b).count_ones() as usize;
        b.clear_lowest();
    }
    conflicts / 2
}

/// Smooth pairwise distance penalty for pairs exceeding `target` distance.
/// Returns the sum over unordered pairs `(u, v)` of `(dist - target)^2` for `dist > target`,
/// plus a large finite penalty per unreachable unordered pair.
pub(crate) fn diameter_excess_penalty<B: Bits>(g: &Graph<B>, target: usize) -> f64 {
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

/// Count bridges via Tarjan's O(n + m) DFS.
fn count_bridges<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    if n <= 1 {
        return 0;
    }
    let mut bridges = 0usize;
    let mut search = LowpointDfs::new(n);
    for s in 0..n {
        if search.disc[s] == 0 {
            search.run(g.rows(), B::first(n), s, |dfs, event| {
                if let DfsEvent::Finished(u, v) = event {
                    bridges += (dfs.low[v] > dfs.disc[u]) as usize;
                }
                true
            });
        }
    }
    bridges
}

/// Count cliques of exact size `size` within `adj[cand]`, stopping early once `total >= cap`.
fn count_cliques_capped<B: Bits>(adj: &[B], mut cand: B, size: usize, cap: usize, total: &mut usize) {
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
        while cand != B::ZERO {
            let w = cand.trailing_zeros() as usize;
            cand &= !B::bit(w);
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
        cand &= !B::bit(w);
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
fn short_cycle_penalty<B: Bits>(g: &Graph<B>, min_girth: usize) -> f64 {
    if min_girth <= 3 {
        return 0.0;
    }
    let tri = fast_total_triangles(g);
    if min_girth == 4 {
        return tri as f64;
    }
    let c4 = g.total_c4();
    let base = (tri * 3 + c4) as f64;
    if min_girth == 5 {
        return base;
    }
    // For min_girth >= 6, add per-vertex BFS shortest-cycle violations (< min_girth).
    let n = g.n();
    let mut extra = 0usize;
    let mut dist = vec![u16::MAX; n];
    let mut parent = vec![u16::MAX; n];
    let mut queue = vec![0u16; n];
    for s in 0..n {
        dist[..n].fill(u16::MAX);
        parent[..n].fill(u16::MAX);
        dist[s] = 0;
        queue[0] = s as u16;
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
            while mask != B::ZERO {
                let v = mask.trailing_zeros() as usize;
                if dist[v] == u16::MAX {
                    dist[v] = (du + 1) as u16;
                    parent[v] = u as u16;
                    queue[tail] = v as u16;
                    tail += 1;
                } else if parent[u] as usize != v {
                    let cyc = du + dist[v] as usize + 1;
                    if cyc < best_len {
                        best_len = cyc;
                    }
                }
                mask.clear_lowest();
            }
        }
        if best_len < min_girth {
            extra += min_girth - best_len;
        }
    }
    base + extra as f64
}

/// Number of vertices remaining in the `(k + 1)`-core after peeling vertices of degree `<= k`.
fn core_excess_size<B: Bits>(g: &Graph<B>, k: usize) -> usize {
    let n = g.n();
    let mut rem = B::first(n);
    loop {
        let mut changed = false;
        let mut scan = rem;
        while scan != B::ZERO {
            let u = scan.trailing_zeros() as usize;
            if (g.row(u) & rem).count_ones() as usize <= k {
                rem &= !B::bit(u);
                changed = true;
            }
            scan.clear_lowest();
        }
        if !changed {
            break;
        }
    }
    rem.count_ones() as usize
}

/// After greedily selecting `k` vertices maximizing newly dominated coverage,
/// return how many vertices remain undominated.
fn greedy_undominated_after_k<B: Bits>(g: &Graph<B>, k: usize) -> usize {
    let n = g.n();
    if n == 0 {
        return 0;
    }
    let mut undom = B::first(n);
    let mut avail = undom;
    for _ in 0..k {
        if undom == B::ZERO {
            break;
        }
        let mut best_v = usize::MAX;
        let mut best_cov = 0usize;
        let mut scan = avail;
        while scan != B::ZERO {
            let v = scan.trailing_zeros() as usize;
            let closed = g.row(v) | B::bit(v);
            let cov = (closed & undom).count_ones() as usize;
            if cov > best_cov {
                best_cov = cov;
                best_v = v;
            }
            scan.clear_lowest();
        }
        if best_v == usize::MAX {
            break;
        }
        let closed = g.row(best_v) | B::bit(best_v);
        undom &= !closed;
        avail &= !B::bit(best_v);
    }
    undom.count_ones() as usize
}

// ---------------------------------------------------------------------------
// Concrete composable constraints
// ---------------------------------------------------------------------------

/// Requires `g` to be connected (1 connected component, or `n <= 1`).
#[derive(Clone, Debug, Default)]
pub struct ConnectedConstraint;

impl<B: Bits> Constraint<B> for ConnectedConstraint {
    fn name(&self) -> &str {
        "connected"
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
        if g.n() <= 1 {
            return 0.0;
        }
        let comps = count_components(g);
        comps.saturating_sub(1) as f64
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
        let ok = g.is_connected();
        let comps = count_components(g);
        Certificate {
            property: Constraint::<B>::name(self).to_string(),
            satisfied: ok,
            evidence: format!("components={comps}"),
        }
    }
}

/// Requires `g` to be bipartite (2-colorable).
#[derive(Clone, Debug, Default)]
pub struct BipartiteConstraint;

impl<B: Bits> Constraint<B> for BipartiteConstraint {
    fn name(&self) -> &str {
        "bipartite"
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
        bipartite_conflicts(g) as f64
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
        let ok = g.is_bipartite();
        Certificate {
            property: Constraint::<B>::name(self).to_string(),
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

impl<B: Bits> Constraint<B> for TriangleFreeConstraint {
    fn name(&self) -> &str {
        "triangle_free"
    }

    fn least_girth(&self) -> usize {
        4
    }

    fn penalty_from(&self, g: &Graph<B>, facts: &Facts) -> f64 {
        facts.short_cycles(g, 4).map_or_else(|| self.penalty(g), |c| c as f64)
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
        fast_total_triangles(g) as f64
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
        let t = fast_total_triangles(g);
        Certificate {
            property: Constraint::<B>::name(self).to_string(),
            satisfied: t == 0,
            evidence: format!("triangles={t}"),
        }
    }
}

/// Requires `g` to have girth at least `self.0` (acyclic graphs satisfy any minimum girth).
#[derive(Clone, Debug)]
pub struct MinGirthConstraint(pub usize);

impl<B: Bits> Constraint<B> for MinGirthConstraint {
    fn name(&self) -> &str {
        "min_girth"
    }

    fn least_girth(&self) -> usize {
        self.0
    }

    fn penalty_from(&self, g: &Graph<B>, facts: &Facts) -> f64 {
        facts.short_cycles(g, self.0).map_or_else(|| self.penalty(g), |c| c as f64)
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
        short_cycle_penalty(g, self.0)
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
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

impl<B: Bits> Constraint<B> for MaxDegreeConstraint {
    fn name(&self) -> &str {
        "max_degree"
    }

    fn effort(&self) -> u8 {
        0
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
        let max_d = self.0;
        let mut excess = 0usize;
        for u in 0..g.n() {
            excess += g.degree(u).saturating_sub(max_d);
        }
        excess as f64
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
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

impl<B: Bits> Constraint<B> for ExactDiameterConstraint {
    fn name(&self) -> &str {
        "exact_diameter"
    }

    fn effort(&self) -> u8 {
        2
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
        let n = g.n();
        let target = self.0;
        if n <= 1 {
            return target as f64;
        }
        let all = B::first(n);
        let mut adj = vec![B::ZERO; n];
        for u in 0..n {
            adj[u] = g.row(u);
        }

        let mut max_dist = 0usize;
        let mut unreach_pairs = 0usize;
        let mut far_pairs = 0usize;

        for s in 0..n {
            let bit_s = B::bit(s);
            let n1 = adj[s];
            if n1 == B::ZERO {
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
            while frontier != B::ZERO {
                let mut next = B::ZERO;
                let mut f = frontier;
                while f != B::ZERO {
                    let u = f.trailing_zeros() as usize;
                    next |= adj[u];
                    f.clear_lowest();
                }
                next &= !visited;
                if next == B::ZERO {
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

    fn verify(&self, g: &Graph<B>) -> Certificate {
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

impl<B: Bits> Constraint<B> for BridgelessConstraint {
    fn name(&self) -> &str {
        "bridgeless"
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
        if g.n() <= 1 {
            return 0.0;
        }
        let comps = count_components(g);
        let bridges = count_bridges(g);
        (comps.saturating_sub(1) * 2 + bridges) as f64
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
        let ok = is_bridgeless(g);
        let bridges = count_bridges(g);
        Certificate {
            property: Constraint::<B>::name(self).to_string(),
            satisfied: ok,
            evidence: format!("connected={}, bridges={bridges}", g.is_connected()),
        }
    }
}

/// Requires the clique number `ω(g) <= self.0`.
#[derive(Clone, Debug)]
pub struct MaxCliqueConstraint(pub usize);

impl<B: Bits> Constraint<B> for MaxCliqueConstraint {
    fn name(&self) -> &str {
        "max_clique"
    }

    fn effort(&self) -> u8 {
        3
    }

    fn penalty_from(&self, g: &Graph<B>, facts: &Facts) -> f64 {
        facts.sets(g, self.0 + 1, false).map_or_else(|| self.penalty(g), |count| count as f64)
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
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
                let mut adj = vec![B::ZERO; n];
                for u in 0..n {
                    adj[u] = g.row(u);
                }
                let mut total = 0usize;
                count_cliques_capped(&adj[..n], B::first(n), forbid, 256, &mut total);
                total as f64
            }
        }
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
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

impl<B: Bits> Constraint<B> for MaxIndepConstraint {
    fn name(&self) -> &str {
        "max_indep"
    }

    fn effort(&self) -> u8 {
        3
    }

    fn penalty_from(&self, g: &Graph<B>, facts: &Facts) -> f64 {
        facts.sets(g, self.0 + 1, true).map_or_else(|| self.penalty(g), |count| count as f64)
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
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
        let all = B::first(n);
        let mut comp = vec![B::ZERO; n];
        for u in 0..n {
            comp[u] = all & !g.row(u) & !B::bit(u);
        }
        let mut total = 0usize;
        count_cliques_capped(&comp[..n], all, forbid, 256, &mut total);
        total as f64
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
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

impl<B: Bits> Constraint<B> for MaxDominationConstraint {
    fn name(&self) -> &str {
        "max_domination"
    }

    fn effort(&self) -> u8 {
        3
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
        let dom = domination_number(g);
        if dom <= self.0 {
            return 0.0;
        }
        let resid = greedy_undominated_after_k(g, self.0);
        (dom - self.0) as f64 + (resid as f64) / (g.n().max(1) as f64)
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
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

impl<B: Bits> Constraint<B> for MaxDegeneracyConstraint {
    fn name(&self) -> &str {
        "max_degeneracy"
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
        let deg = degeneracy(g);
        if deg <= self.0 {
            return 0.0;
        }
        let core = core_excess_size(g, self.0);
        (deg - self.0) as f64 + (core as f64) / (g.n().max(1) as f64)
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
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

impl<B: Bits> Constraint<B> for MinSpectralGapConstraint {
    fn name(&self) -> &str {
        "min_spectral_gap"
    }

    fn effort(&self) -> u8 {
        2
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
        let gap = spectral_gap(g);
        if gap >= self.0 {
            0.0
        } else {
            self.0 - gap
        }
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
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

impl<B: Bits> Constraint<B> for PlanarConstraint {
    fn name(&self) -> &str {
        "planar"
    }

    fn effort(&self) -> u8 {
        2
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
        if is_planar(g) {
            return 0.0;
        }
        let n = g.n();
        let euler_cap = (3 * n).saturating_sub(6);
        g.m().saturating_sub(euler_cap) as f64 + 1.0
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
        let ok = is_planar(g);
        Certificate {
            property: Constraint::<B>::name(self).to_string(),
            satisfied: ok,
            evidence: format!("planar={ok}, n={}, m={}", g.n(), g.m()),
        }
    }
}

pub(crate) fn verify_all<B: Bits>(g: &Graph<B>, constraints: &[Box<dyn Constraint<B>>]) -> Vec<Certificate> {
    constraints.iter().map(|c| c.verify(g)).collect()
}

/// Requires every vertex to have degree at least `self.0`.
#[derive(Clone, Debug)]
pub struct MinDegreeConstraint(pub usize);

impl<B: Bits> Constraint<B> for MinDegreeConstraint {
    fn name(&self) -> &str {
        "min_degree"
    }

    fn effort(&self) -> u8 {
        0
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
        let mut pen = 0.0;
        for d in g.degrees() {
            if d < self.0 {
                pen += (self.0 - d) as f64;
            }
        }
        pen
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
        let min_d = g.degrees().into_iter().min().unwrap_or(0);
        Certificate {
            property: "min_degree".to_string(),
            satisfied: min_d >= self.0,
            evidence: format!("min_degree={min_d} (target >= {})", self.0),
        }
    }
}

/// Requires a connected graph with diameter at most `self.0`.
#[derive(Clone, Debug)]
pub struct MaxDiameterConstraint(pub usize);

impl<B: Bits> Constraint<B> for MaxDiameterConstraint {
    fn name(&self) -> &str {
        "max_diameter"
    }

    fn effort(&self) -> u8 {
        2
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
        diameter_excess_penalty(g, self.0)
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
        let d = g.diameter();
        Certificate {
            property: "max_diameter".to_string(),
            satisfied: d.map_or(false, |v| v <= self.0),
            evidence: match d {
                Some(v) => format!("diameter={v} (target <= {})", self.0),
                None => "disconnected".to_string(),
            },
        }
    }
}

/// Requires every vertex to have degree `self.0`.
#[derive(Clone, Debug)]
pub struct RegularConstraint(pub usize);

impl<B: Bits> Constraint<B> for RegularConstraint {
    fn name(&self) -> &str {
        "regular"
    }

    fn effort(&self) -> u8 {
        0
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
        (0..g.n()).map(|v| g.degree(v).abs_diff(self.0)).sum::<usize>() as f64
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
        let wrong = (0..g.n()).filter(|&v| g.degree(v) != self.0).count();
        Certificate {
            property: format!("regular={}", self.0),
            satisfied: wrong == 0,
            evidence: format!("{wrong} vertices with another degree"),
        }
    }
}

/// Solve an arbitrary conjunction of [`Constraint`]s with [`anneal`](crate::anneal::Annealer),
/// starting from one graph. [`find`](crate::portfolio::find) is faster, because it also chooses
/// where to search.
///
/// When `preserve_degrees` is `true`, only degree-preserving `two_switch` moves are used.
/// Otherwise, single-edge swap, edge addition, and edge removal moves are mixed.
pub fn solve_adaptive<B: Bits>(
    initial: Graph<B>,
    constraints: &[Box<dyn Constraint<B>>],
    preserve_degrees: bool,
    max_iters: usize,
    seed: u64,
) -> AdaptiveResult<B> {
    let all: Vec<&dyn Constraint<B>> = constraints.iter().map(|c| c.as_ref()).collect();
    let moves = if preserve_degrees { Moves::Switch { side: None } } else { Moves::anything(initial.n()) };
    let run = Annealer::new(&all, moves).run(initial, max_iters, seed);
    let certificates = verify_all(&run.graph, constraints);
    AdaptiveResult {
        found: certificates.iter().all(|c| c.satisfied),
        graph: run.graph,
        iterations: run.steps,
        weights: all.iter().zip(run.weights).map(|(c, w)| (c.name().to_string(), w)).collect(),
        certificates,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::BitGraph;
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
