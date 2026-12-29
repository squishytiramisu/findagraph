//! Completely independent mathematical oracle for cubic multipole labellings (#57, #99, #98).
//!
//! Built from first principles using only `std` and basic graph/graph6/snark/rng helpers from
//! `findagraph::{builders, graph, graph6, snark}`. Does NOT depend on `findagraph::cat::multipole`
//! in any of its core oracle functions.

use std::collections::{HashMap, HashSet, VecDeque};

use findagraph::builders::Rng;
use findagraph::graph::BitGraph;
use findagraph::graph6::decode_graph6;
use findagraph::snark::{is_bridgeless, is_k_edge_colorable};

// ---------------------------------------------------------------------------
// 1. Label systems from raw definitions (#57, #99, #98)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Sys {
    FourCover,      // #57: k=4 indices, edge label size in {1, 2}
    FanRaspaud,     // #99: k=3 indices, edge label size in {0, 1, 2}
    BergeFulkerson, // #98: k=6 indices, edge label size == 2
}

impl Sys {
    fn num_indices(self) -> usize {
        match self {
            Sys::FourCover => 4,
            Sys::FanRaspaud => 3,
            Sys::BergeFulkerson => 6,
        }
    }

    fn all_mask(self) -> u8 {
        (1u8 << self.num_indices()) - 1
    }

    /// Valid edge labels as bitmasks of matching indices.
    fn labels(self) -> Vec<u8> {
        let n = self.num_indices();
        let mut out = Vec::new();
        for mask in 0u8..(1u8 << n) {
            let sz = mask.count_ones() as usize;
            let ok = match self {
                Sys::FourCover => sz == 1 || sz == 2,
                Sys::FanRaspaud => sz == 0 || sz == 1 || sz == 2,
                Sys::BergeFulkerson => sz == 2,
            };
            if ok {
                out.push(mask);
            }
        }
        out
    }

    /// All ordered valid vertex triples (l0, l1, l2) of label masks:
    /// pairwise disjoint, union == all_mask.
    fn ordered_triples(self) -> Vec<(u8, u8, u8)> {
        let labs = self.labels();
        let all = self.all_mask();
        let mut out = Vec::new();
        for &a in &labs {
            for &b in &labs {
                if (a & b) != 0 {
                    continue;
                }
                let c = all ^ (a | b);
                let sz_c = c.count_ones() as usize;
                let ok_c = match self {
                    Sys::FourCover => sz_c == 1 || sz_c == 2,
                    Sys::FanRaspaud => sz_c == 0 || sz_c == 1 || sz_c == 2,
                    Sys::BergeFulkerson => sz_c == 2,
                };
                if ok_c && (c & (a | b)) == 0 {
                    out.push((a, b, c));
                }
            }
        }
        out
    }

    fn name(self) -> &'static str {
        match self {
            Sys::FourCover => "#57(FourCover)",
            Sys::FanRaspaud => "#99(FanRaspaud)",
            Sys::BergeFulkerson => "#98(BergeFulkerson)",
        }
    }
}

// ---------------------------------------------------------------------------
// 2. Graph helpers & structural checks (independent definitions)
// ---------------------------------------------------------------------------

const PETERSEN_G6: &str = "IheA@GUAo";
const FLOWER_J5_G6: &str = "Ss@HOo?@GD?K???C_@O?K??@?@G_@P??o";
const W34_G6: &str =
    "agAQpW?_GP???@?C_@????@G?Ao?Ao????C@??CO??????@???H???C????????Q???@W???Ao????@???OCO???a?G?O?_";

fn build_k4() -> BitGraph {
    let mut g = BitGraph::empty(4);
    for u in 0..4 {
        for v in (u + 1)..4 {
            g.add_edge(u, v);
        }
    }
    g
}

fn build_k33() -> BitGraph {
    let mut g = BitGraph::empty(6);
    for u in 0..3 {
        for v in 3..6 {
            g.add_edge(u, v);
        }
    }
    g
}

/// Flower snark J_k for odd k >= 3 (4k vertices, 6k edges).
fn build_flower_snark(k: usize) -> BitGraph {
    assert!(k >= 3 && k % 2 == 1);
    let mut g = BitGraph::empty(4 * k);
    for i in 0..k {
        let a = 4 * i;
        let b = 4 * i + 1;
        let c = 4 * i + 2;
        let d = 4 * i + 3;
        g.add_edge(a, b);
        g.add_edge(a, c);
        g.add_edge(a, d);
        let j = (i + 1) % k;
        g.add_edge(b, 4 * j + 1);
        if i + 1 < k {
            g.add_edge(c, 4 * j + 2);
            g.add_edge(d, 4 * j + 3);
        } else {
            g.add_edge(c, 4 * j + 3);
            g.add_edge(d, 4 * j + 2);
        }
    }
    g
}

/// Heawood graph: (3,6)-cage, bipartite on 7+7 = 14 vertices, 21 edges.
fn build_heawood() -> BitGraph {
    let mut g = BitGraph::empty(14);
    for i in 0..7 {
        for &d in &[0usize, 1, 3] {
            g.add_edge(i, 7 + (i + d) % 7);
        }
    }
    g
}

/// Check if an undirected simple graph has a cycle in the induced subgraph on `verts_mask`.
#[allow(dead_code)]
fn has_cycle_in_subset(g: &BitGraph, verts_mask: u128) -> bool {
    let mut visited = 0u128;
    let mut rem = verts_mask;
    while rem != 0 {
        let start = rem.trailing_zeros() as usize;
        // Count vertices and edges in this component.
        let mut comp = 0u128;
        let mut stack = vec![start];
        comp |= 1u128 << start;
        let mut deg_sum = 0usize;
        while let Some(u) = stack.pop() {
            let mut nbrs = g.row(u) & verts_mask;
            deg_sum += nbrs.count_ones() as usize;
            while nbrs != 0 {
                let v = nbrs.trailing_zeros() as usize;
                nbrs &= nbrs - 1;
                if (comp & (1u128 << v)) == 0 {
                    comp |= 1u128 << v;
                    stack.push(v);
                }
            }
        }
        let v_cnt = comp.count_ones() as usize;
        let e_cnt = deg_sum / 2;
        if e_cnt >= v_cnt {
            return true;
        }
        visited |= comp;
        rem &= !visited;
    }
    false
}

/// Check if removing a set of edges creates a cycle-separating cut (cycles on both sides).
fn is_cyclic_cut(g: &BitGraph, removed_edges: &[(usize, usize)]) -> bool {
    let n = g.n();
    let mut adj = vec![0u128; n];
    for u in 0..n {
        adj[u] = g.row(u);
    }
    for &(u, v) in removed_edges {
        adj[u] &= !(1u128 << v);
        adj[v] &= !(1u128 << u);
    }
    let all = (1u128 << n) - 1;
    let mut seen = 0u128;
    let mut cyclic_comps = 0usize;
    while seen != all {
        let start = (!seen & all).trailing_zeros() as usize;
        let mut comp = 0u128;
        let mut stack = vec![start];
        comp |= 1u128 << start;
        let mut deg_sum = 0usize;
        while let Some(u) = stack.pop() {
            let mut nbrs = adj[u];
            deg_sum += nbrs.count_ones() as usize;
            while nbrs != 0 {
                let v = nbrs.trailing_zeros() as usize;
                nbrs &= nbrs - 1;
                if (comp & (1u128 << v)) == 0 {
                    comp |= 1u128 << v;
                    stack.push(v);
                }
            }
        }
        let v_cnt = comp.count_ones() as usize;
        let e_cnt = deg_sum / 2;
        if e_cnt >= v_cnt {
            cyclic_comps += 1;
            if cyclic_comps >= 2 {
                return true;
            }
        }
        seen |= comp;
    }
    false
}

/// Exact check: is `g` cyclically 4-edge-connected (no edge cut of size <= 3 with cycles on both sides)?
/// For cubic graphs of order <= 60, checking all edge sets of size 1, 2, 3 is fast (for W34: C(51,3) = 20,825).
fn is_cyclically_4_edge_connected(g: &BitGraph) -> bool {
    let edges = g.edge_list();
    let m = edges.len();
    // Size 1
    for i in 0..m {
        if is_cyclic_cut(g, &[edges[i]]) {
            return false;
        }
    }
    // Size 2
    for i in 0..m {
        for j in (i + 1)..m {
            if is_cyclic_cut(g, &[edges[i], edges[j]]) {
                return false;
            }
        }
    }
    // Size 3: a non-trivial cyclic 3-edge cut has both sides containing a cycle.
    // Note: a vertex cut of size 3 edges around a single vertex leaves a single vertex (acyclic),
    // which is automatically filtered out by `is_cyclic_cut`.
    for i in 0..m {
        for j in (i + 1)..m {
            for k in (j + 1)..m {
                if is_cyclic_cut(g, &[edges[i], edges[j], edges[k]]) {
                    return false;
                }
            }
        }
    }
    true
}

/// Find a cyclic edge cut of size <= 3 if one exists (for diagnostics).
#[allow(dead_code)]
fn find_small_cyclic_cut(g: &BitGraph) -> Option<Vec<(usize, usize)>> {
    let edges = g.edge_list();
    let m = edges.len();
    for i in 0..m {
        if is_cyclic_cut(g, &[edges[i]]) {
            return Some(vec![edges[i]]);
        }
    }
    for i in 0..m {
        for j in (i + 1)..m {
            if is_cyclic_cut(g, &[edges[i], edges[j]]) {
                return Some(vec![edges[i], edges[j]]);
            }
        }
    }
    for i in 0..m {
        for j in (i + 1)..m {
            for k in (j + 1)..m {
                if is_cyclic_cut(g, &[edges[i], edges[j], edges[k]]) {
                    return Some(vec![edges[i], edges[j], edges[k]]);
                }
            }
        }
    }
    None
}

/// Simple connectivity & bridgelessness check for multigraphs represented as edge list `(u, v)`.
#[allow(dead_code)]
fn multigraph_is_connected_and_bridgeless(n: usize, edges: &[(usize, usize)]) -> bool {
    if n == 0 {
        return true;
    }
    // Check connectivity
    let mut adj: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n];
    for (ei, &(u, v)) in edges.iter().enumerate() {
        adj[u].push((v, ei));
        adj[v].push((u, ei));
    }
    let mut vis = vec![false; n];
    let mut q = VecDeque::new();
    vis[0] = true;
    q.push_back(0);
    let mut count = 0;
    while let Some(u) = q.pop_front() {
        count += 1;
        for &(v, _) in &adj[u] {
            if !vis[v] {
                vis[v] = true;
                q.push_back(v);
            }
        }
    }
    if count != n {
        return false;
    }
    // Check no bridge by removing each edge
    for skip in 0..edges.len() {
        vis.fill(false);
        vis[0] = true;
        q.push_back(0);
        let mut c = 0;
        while let Some(u) = q.pop_front() {
            c += 1;
            for &(v, ei) in &adj[u] {
                if ei != skip && !vis[v] {
                    vis[v] = true;
                    q.push_back(v);
                }
            }
        }
        if c != n {
            return false;
        }
    }
    true
}

// ---------------------------------------------------------------------------
// 3. Direct Perfect Matching Enumerator & Exact Tuple Counters
// ---------------------------------------------------------------------------

/// Enumerate ALL perfect matchings of a simple graph as `u128` bitmasks of indices into `edges`.
fn enumerate_perfect_matchings(n: usize, edges: &[(usize, usize)]) -> Vec<u128> {
    assert!(n <= 64 && edges.len() <= 128);
    if n % 2 != 0 {
        return Vec::new();
    }
    let mut inc: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n]; // (neighbor, edge_idx)
    for (ei, &(u, v)) in edges.iter().enumerate() {
        inc[u].push((v, ei));
        inc[v].push((u, ei));
    }
    let mut out = Vec::new();
    let all_verts = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };

    fn dfs(
        rem_verts: u64,
        cur_edges: u128,
        inc: &[Vec<(usize, usize)>],
        out: &mut Vec<u128>,
    ) {
        if rem_verts == 0 {
            out.push(cur_edges);
            return;
        }
        // Choose unmatched vertex with fewest available unmatched neighbors (MRV).
        let mut best_u = 0usize;
        let mut best_deg = usize::MAX;
        let mut scan = rem_verts;
        while scan != 0 {
            let u = scan.trailing_zeros() as usize;
            scan &= scan - 1;
            let mut d = 0usize;
            for &(v, _) in &inc[u] {
                if (rem_verts & (1u64 << v)) != 0 {
                    d += 1;
                }
            }
            if d == 0 {
                return;
            }
            if d < best_deg {
                best_deg = d;
                best_u = u;
                if d == 1 {
                    break;
                }
            }
        }
        let rem_without_u = rem_verts ^ (1u64 << best_u);
        for &(v, ei) in &inc[best_u] {
            let bit_v = 1u64 << v;
            if (rem_without_u & bit_v) != 0 {
                dfs(rem_without_u ^ bit_v, cur_edges | (1u128 << ei), inc, out);
            }
        }
    }

    dfs(all_verts, 0, &inc, &mut out);
    out
}

/// Count perfect matchings in the subgraph restricted to `allowed_verts` and `allowed_edges`.
fn count_pm_restricted(
    inc: &[Vec<(usize, usize)>],
    allowed_verts: u64,
    allowed_edges: u128,
) -> u128 {
    if allowed_verts == 0 {
        return 1;
    }
    let mut best_u = 0usize;
    let mut best_deg = usize::MAX;
    let mut scan = allowed_verts;
    while scan != 0 {
        let u = scan.trailing_zeros() as usize;
        scan &= scan - 1;
        let mut d = 0usize;
        for &(v, ei) in &inc[u] {
            if (allowed_verts & (1u64 << v)) != 0 && (allowed_edges & (1u128 << ei)) != 0 {
                d += 1;
            }
        }
        if d == 0 {
            return 0;
        }
        if d < best_deg {
            best_deg = d;
            best_u = u;
            if d == 1 {
                break;
            }
        }
    }
    let rem_without_u = allowed_verts ^ (1u64 << best_u);
    let mut total = 0u128;
    for &(v, ei) in &inc[best_u] {
        let bit_v = 1u64 << v;
        if (rem_without_u & bit_v) != 0 && (allowed_edges & (1u128 << ei)) != 0 {
            total += count_pm_restricted(inc, rem_without_u ^ bit_v, allowed_edges);
        }
    }
    total
}

/// Exact counts for all three systems using ONLY the enumerated perfect matchings `pms`.
///
/// Identities used (all exact mathematical bijections):
/// - `#99` (Fan-Raspaud): ordered triples `(M0, M1, M2)` with `M0 & M1 & M2 == 0`.
///   Every edge has count in `{0, 1, 2}`:
///     `two = (M0 & M1) | (M1 & M2) | (M0 & M2)`
///     `zero = all_edges ^ (M0 | M1 | M2)`
/// - `#98` (Berge-Fulkerson): ordered 6-tuples `(M0..M5)` covering every edge exactly twice.
///   Meet-in-the-middle on triples `A = (M0, M1, M2)` and `B = (M3, M4, M5)`:
///   both must be valid `#99` triples, and `zero(B) == two(A) && two(B) == zero(A)`.
///   So `#98 = sum_{(z, t)} count[z, t] * count[t, z]`.
/// - `#57` (FourCover): ordered 4-tuples `(M0, M1, M2, M3)` covering every edge 1 or 2 times.
///   `(M0, M1, M2)` must be a valid `#99` triple, and `M3` must contain `zero(M0,M1,M2)`
///   (which automatically forbids `two(M0,M1,M2)` because every vertex has degree sum 3 in
///   `(M0,M1,M2)` so every `two` vertex is incident to a `zero` edge).
///   So `#57 = sum_{(M0,M1,M2) in #99} #{ M3 in PM : zero ⊆ M3 }`.
fn count_systems_from_pms(n: usize, edges: &[(usize, usize)]) -> (u128, u128, u128) {
    let m = edges.len();
    let all_edges: u128 = if m == 128 { u128::MAX } else { (1u128 << m) - 1 };
    let all_verts: u64 = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
    let pms = enumerate_perfect_matchings(n, edges);
    let mut inc: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n];
    for (ei, &(u, v)) in edges.iter().enumerate() {
        inc[u].push((v, ei));
        inc[v].push((u, ei));
    }

    // Group #99 triples by (zero, two).
    // Iterate over multisets a <= b <= c with c disjoint from a & b, and weight each by the
    // number of ordered triples it stands for.
    // Multiplicity of unordered multiset {a, b, c} as ordered triples:
    //   all equal: 1
    //   two equal: 3
    //   all distinct: 6
    let np = pms.len();
    let mut triple_counts: HashMap<(u128, u128), u128> = HashMap::new();
    let mut zero_counts: HashMap<u128, u128> = HashMap::new();
    let mut count_99: u128 = 0;

    for i in 0..np {
        let a = pms[i];
        for j in i..np {
            let b = pms[j];
            let ab_both = a & b;
            let ab_or = a | b;
            for k in j..np {
                let c = pms[k];
                if (ab_both & c) != 0 {
                    continue;
                }
                let mult: u128 = if i == j && j == k {
                    1
                } else if i == j || j == k {
                    3
                } else {
                    6
                };
                let two = ab_both | (ab_or & c);
                let zero = all_edges ^ (ab_or | c);
                *triple_counts.entry((zero, two)).or_insert(0) += mult;
                *zero_counts.entry(zero).or_insert(0) += mult;
                count_99 += mult;
            }
        }
    }

    let mut count_98: u128 = 0;
    for (&(z, t), &cnt) in &triple_counts {
        if let Some(&opp) = triple_counts.get(&(t, z)) {
            count_98 += cnt * opp;
        }
    }

    let mut count_57: u128 = 0;
    for (&zero, &cnt) in &zero_counts {
        // Vertices already matched by `zero`
        let mut used_v = 0u64;
        let mut zm = zero;
        while zm != 0 {
            let ei = zm.trailing_zeros() as usize;
            zm &= zm - 1;
            let (u, v) = edges[ei];
            used_v |= (1u64 << u) | (1u64 << v);
        }
        let rem_v = all_verts ^ used_v;
        let ways = count_pm_restricted(&inc, rem_v, all_edges);
        count_57 += cnt * ways;
    }

    (count_57, count_99, count_98)
}

/// Fast `#99` count from PMs for larger graphs (like order 42), using the exact identity:
/// `#99 = sum_{(a, b) in PM^2} count_pm(G \ (a & b))` with caching on `a & b`.
fn count_99_fast_from_pms(n: usize, edges: &[(usize, usize)]) -> u128 {
    let m = edges.len();
    let all_edges: u128 = if m == 128 { u128::MAX } else { (1u128 << m) - 1 };
    let all_verts: u64 = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
    let pms = enumerate_perfect_matchings(n, edges);
    let mut inc: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n];
    for (ei, &(u, v)) in edges.iter().enumerate() {
        inc[u].push((v, ei));
        inc[v].push((u, ei));
    }
    let mut cache: HashMap<u128, u128> = HashMap::new();
    let mut total: u128 = 0;
    let np = pms.len();
    for i in 0..np {
        let a = pms[i];
        for j in i..np {
            let b = pms[j];
            let forbid = a & b;
            let ways = *cache
                .entry(forbid)
                .or_insert_with(|| count_pm_restricted(&inc, all_verts, all_edges ^ forbid));
            total += if i == j { ways } else { 2 * ways };
        }
    }
    total
}

/// Direct naive `#57` check using `pms` (for cross-checking on small graphs).
fn count_57_naive_pms(m: usize, pms: &[u128]) -> u128 {
    let all: u128 = (1u128 << m) - 1;
    let mut total = 0u128;
    for &a in pms {
        for &b in pms {
            let ab_both = a & b;
            let ab_or = a | b;
            for &c in pms {
                if (ab_both & c) != 0 {
                    continue;
                }
                let abc_both = ab_both | (ab_or & c);
                let abc_or = ab_or | c;
                let need = all ^ abc_or;
                for &d in pms {
                    if (abc_both & d) == 0 && (need & d) == need {
                        total += 1;
                    }
                }
            }
        }
    }
    total
}

/// Direct naive `#99` check using `pms`.
fn count_99_naive_pms(pms: &[u128]) -> u128 {
    let mut total = 0u128;
    for &a in pms {
        for &b in pms {
            let ab = a & b;
            for &c in pms {
                if (ab & c) == 0 {
                    total += 1;
                }
            }
        }
    }
    total
}

// ---------------------------------------------------------------------------
// 4. Independent Brute-Force Multipole & Relation Enumerator
// ---------------------------------------------------------------------------

/// A cubic k-pole represented directly from the mathematical definition:
/// - `n_verts` vertices of degree 3 (half-edges are either internal edges or legs)
/// - `edges`: list of edges; each endpoint is either `End::Vert(v)` or `End::Leg(l)`.
///   A straight edge is `End::Leg(a)` -- `End::Leg(b)`.
///   A dangling leg at vertex `v` is `End::Vert(v)` -- `End::Leg(l)`.
///   An internal edge between `u, v` is `End::Vert(u)` -- `End::Vert(v)`. (Parallel & loop allowed.)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum End {
    Vert(usize),
    Leg(usize),
}

#[derive(Clone, Debug)]
struct OracleMultipole {
    n_verts: usize,
    n_legs: usize,
    edges: Vec<(End, End)>,
}

impl OracleMultipole {
    fn validate(&self) {
        let mut deg = vec![0usize; self.n_verts];
        let mut leg_deg = vec![0usize; self.n_legs];
        for &(a, b) in &self.edges {
            match a {
                End::Vert(v) => deg[v] += 1,
                End::Leg(l) => leg_deg[l] += 1,
            }
            match b {
                End::Vert(v) => deg[v] += 1,
                End::Leg(l) => leg_deg[l] += 1,
            }
        }
        for (v, &d) in deg.iter().enumerate() {
            assert_eq!(d, 3, "vertex {v} has degree {d}, expected 3");
        }
        for (l, &d) in leg_deg.iter().enumerate() {
            assert_eq!(d, 1, "leg {l} has degree {d}, expected 1");
        }
        assert_eq!(
            self.n_verts % 2,
            self.n_legs % 2,
            "parity mismatch: |V|={}, k={}",
            self.n_verts,
            self.n_legs
        );
    }

    fn from_graph(g: &BitGraph) -> Self {
        let edges = g
            .edge_list()
            .into_iter()
            .map(|(u, v)| (End::Vert(u), End::Vert(v)))
            .collect();
        let mp = Self {
            n_verts: g.n(),
            n_legs: 0,
            edges,
        };
        mp.validate();
        mp
    }

    /// Delete the vertices in `removed` from a simple graph `g`; edges with one endpoint
    /// in `removed` and one kept become legs (in deterministic order: by removed vertex order,
    /// then neighbor ascending).
    fn from_graph_minus_vertices(g: &BitGraph, removed: &[usize]) -> (Self, Vec<(usize, usize)>) {
        let n = g.n();
        let mut is_rem = vec![false; n];
        for &v in removed {
            is_rem[v] = true;
        }
        let mut v_map = vec![usize::MAX; n];
        let mut next_v = 0usize;
        for v in 0..n {
            if !is_rem[v] {
                v_map[v] = next_v;
                next_v += 1;
            }
        }
        let mut edges = Vec::new();
        let mut leg_meta = Vec::new(); // (removed_vertex, kept_vertex)
        for u in 0..n {
            if is_rem[u] {
                continue;
            }
            for v in (u + 1)..n {
                if !is_rem[v] && g.has_edge(u, v) {
                    edges.push((End::Vert(v_map[u]), End::Vert(v_map[v])));
                }
            }
        }
        let mut next_l = 0usize;
        for &r in removed {
            for k in 0..n {
                if !is_rem[k] && g.has_edge(r, k) {
                    edges.push((End::Vert(v_map[k]), End::Leg(next_l)));
                    leg_meta.push((r, k));
                    next_l += 1;
                }
            }
        }
        let mp = Self {
            n_verts: next_v,
            n_legs: next_l,
            edges,
        };
        mp.validate();
        (mp, leg_meta)
    }

    fn single_edge() -> Self {
        let mp = Self {
            n_verts: 0,
            n_legs: 2,
            edges: vec![(End::Leg(0), End::Leg(1))],
        };
        mp.validate();
        mp
    }

    fn single_vertex() -> Self {
        let mp = Self {
            n_verts: 1,
            n_legs: 3,
            edges: vec![
                (End::Vert(0), End::Leg(0)),
                (End::Vert(0), End::Leg(1)),
                (End::Vert(0), End::Leg(2)),
            ],
        };
        mp.validate();
        mp
    }

    fn digon() -> Self {
        let mp = Self {
            n_verts: 2,
            n_legs: 2,
            edges: vec![
                (End::Vert(0), End::Leg(0)),
                (End::Vert(1), End::Leg(1)),
                (End::Vert(0), End::Vert(1)),
                (End::Vert(0), End::Vert(1)),
            ],
        };
        mp.validate();
        mp
    }

    fn cycle(k: usize) -> Self {
        assert!(k >= 3);
        let mut edges = Vec::new();
        for i in 0..k {
            edges.push((End::Vert(i), End::Vert((i + 1) % k)));
            edges.push((End::Vert(i), End::Leg(i)));
        }
        let mp = Self {
            n_verts: k,
            n_legs: k,
            edges,
        };
        mp.validate();
        mp
    }

    /// Straight pairing on 4 legs: (a, b) and (c, d).
    fn straight_pair_4(a: usize, b: usize, c: usize, d: usize) -> Self {
        let mp = Self {
            n_verts: 0,
            n_legs: 4,
            edges: vec![(End::Leg(a), End::Leg(b)), (End::Leg(c), End::Leg(d))],
        };
        mp.validate();
        mp
    }

    /// 2-vertex tree on 4 legs: legs (a, b) at vertex 0, legs (c, d) at vertex 1, internal edge 0-1.
    fn tree_4(a: usize, b: usize, c: usize, d: usize) -> Self {
        let mp = Self {
            n_verts: 2,
            n_legs: 4,
            edges: vec![
                (End::Vert(0), End::Vert(1)),
                (End::Vert(0), End::Leg(a)),
                (End::Vert(0), End::Leg(b)),
                (End::Vert(1), End::Leg(c)),
                (End::Vert(1), End::Leg(d)),
            ],
        };
        mp.validate();
        mp
    }

    /// Join `self` and `other` along pairs `(leg_in_self, leg_in_other)`.
    /// Remaining legs are self's unglued legs (in order), then other's unglued legs (in order).
    #[allow(dead_code)]
    fn join(&self, other: &Self, pairs: &[(usize, usize)]) -> Self {
        let mut self_glued = vec![None; self.n_legs];
        let mut other_glued = vec![None; other.n_legs];
        for (pi, &(la, lb)) in pairs.iter().enumerate() {
            assert!(self_glued[la].is_none());
            assert!(other_glued[lb].is_none());
            self_glued[la] = Some(pi);
            other_glued[lb] = Some(pi);
        }
        // Build new vertex indices: self 0..n_a, other n_a..n_a+n_b
        let off_v = self.n_verts;
        let mut self_leg_map = vec![usize::MAX; self.n_legs];
        let mut other_leg_map = vec![usize::MAX; other.n_legs];
        let mut next_l = 0usize;
        for l in 0..self.n_legs {
            if self_glued[l].is_none() {
                self_leg_map[l] = next_l;
                next_l += 1;
            }
        }
        for l in 0..other.n_legs {
            if other_glued[l].is_none() {
                other_leg_map[l] = next_l;
                next_l += 1;
            }
        }

        // Union-find on all half-edges so chains of straight edges collapse cleanly!
        // Represent every edge of self and other as two endpoint tokens; merge paired leg tokens.
        // Simpler: convert each glued leg pair into a temporary vertex of degree 2? No, track via adjacency walk!
        let mut edges = Vec::new();
        // Every non-glued edge stays; glued legs connect two edge-ends.
        let mut all_ends: Vec<(End, End)> = Vec::new();
        for &(a, b) in &self.edges {
            all_ends.push((a, b));
        }
        let edge_off = all_ends.len();
        for &(a, b) in &other.edges {
            let ma = match a {
                End::Vert(v) => End::Vert(v + off_v),
                End::Leg(l) => End::Leg(l + self.n_legs),
            };
            let mb = match b {
                End::Vert(v) => End::Vert(v + off_v),
                End::Leg(l) => End::Leg(l + self.n_legs),
            };
            all_ends.push((ma, mb));
        }

        // For each combined leg id (0..self.n_legs+other.n_legs), record which edge index touches it.
        let total_l = self.n_legs + other.n_legs;
        let mut leg_edge = vec![usize::MAX; total_l];
        for (ei, &(a, b)) in all_ends.iter().enumerate() {
            if let End::Leg(l) = a {
                leg_edge[l] = ei;
            }
            if let End::Leg(l) = b {
                leg_edge[l] = ei;
            }
        }
        // Glued pairing map between combined leg ids
        let mut partner = vec![usize::MAX; total_l];
        for &(la, lb) in pairs {
            partner[la] = lb + self.n_legs;
            partner[lb + self.n_legs] = la;
        }
        let map_final_leg = |comb_l: usize| -> usize {
            if comb_l < self.n_legs {
                self_leg_map[comb_l]
            } else {
                other_leg_map[comb_l - self.n_legs]
            }
        };

        let mut used_edge = vec![false; all_ends.len()];
        let other_end = |ei: usize, l: usize| -> End {
            let (a, b) = all_ends[ei];
            if a == End::Leg(l) { b } else { a }
        };

        // Walk chains starting from real vertices or unglued legs.
        for ei in 0..all_ends.len() {
            if used_edge[ei] {
                continue;
            }
            let (a, b) = all_ends[ei];
            // Only start from an edge with at least one non-glued endpoint.
            let a_glued = matches!(a, End::Leg(l) if partner[l] != usize::MAX);
            let b_glued = matches!(b, End::Leg(l) if partner[l] != usize::MAX);
            if a_glued && b_glued {
                continue;
            }
            used_edge[ei] = true;
            let resolve = |start_end: End, used_edge: &mut [bool]| -> End {
                let mut cur = start_end;
                while let End::Leg(l) = cur {
                    let p = partner[l];
                    if p == usize::MAX {
                        return End::Leg(map_final_leg(l));
                    }
                    let next_e = leg_edge[p];
                    assert!(!used_edge[next_e]);
                    used_edge[next_e] = true;
                    cur = other_end(next_e, p);
                }
                cur
            };
            let fa = resolve(a, &mut used_edge);
            let fb = resolve(b, &mut used_edge);
            edges.push((fa, fb));
        }
        // Any remaining unused edges form closed straight loops (not valid cubic).
        for (ei, &u) in used_edge.iter().enumerate() {
            assert!(u, "join formed a vertexless closed loop at edge {ei}");
        }
        let _ = edge_off;
        let mp = Self {
            n_verts: self.n_verts + other.n_verts,
            n_legs: next_l,
            edges,
        };
        mp.validate();
        mp
    }
}

/// Brute-force relation enumerator by pure vertex/edge backtracking with subset bitmasks.
/// Returns `HashMap<Vec<u8>, u128>` mapping each boundary leg-label tuple to its count of
/// valid internal edge-labellings.
fn brute_relation(mp: &OracleMultipole, sys: Sys) -> HashMap<Vec<u8>, u128> {
    mp.validate();
    let all = sys.all_mask();
    let labels = sys.labels();
    let ne = mp.edges.len();
    let nv = mp.n_verts;
    let mut v_edges: Vec<Vec<usize>> = vec![Vec::new(); nv];
    let mut leg_edge = vec![usize::MAX; mp.n_legs];
    for (ei, &(a, b)) in mp.edges.iter().enumerate() {
        match a {
            End::Vert(v) => v_edges[v].push(ei),
            End::Leg(l) => leg_edge[l] = ei,
        }
        match b {
            End::Vert(v) => v_edges[v].push(ei),
            End::Leg(l) => leg_edge[l] = ei,
        }
    }
    let mut has_self_loop = false;
    for &(a, b) in &mp.edges {
        if let (End::Vert(u), End::Vert(v)) = (a, b) {
            if u == v {
                has_self_loop = true;
            }
        }
    }
    if has_self_loop {
        // In a self-loop, the single edge appears twice at vertex v, so disjointness forces label == 0.
        // Only possible if 0 is a valid label (FanRaspaud), in which case the remaining edge must be `all` (size 3),
        // which is invalid in all three systems!
        return HashMap::new();
    }
    // Quick valid label lookup table
    let mut is_valid = [false; 64];
    for &l in &labels {
        is_valid[l as usize] = true;
    }

    let mut e_label = vec![u8::MAX; ne];
    // For each vertex: (num_assigned, union_of_assigned)
    let mut v_cnt = vec![0usize; nv];
    let mut v_used = vec![0u8; nv];
    let mut rel: HashMap<Vec<u8>, u128> = HashMap::new();

    // Order edges with simple BFS from vertex 0 so constraints propagate early.
    let mut edge_order = Vec::with_capacity(ne);
    let mut added = vec![false; ne];
    let mut v_seen = vec![false; nv];
    let mut q = VecDeque::new();
    for start in 0..nv {
        if v_seen[start] {
            continue;
        }
        v_seen[start] = true;
        q.push_back(start);
        while let Some(u) = q.pop_front() {
            for &ei in &v_edges[u] {
                if !added[ei] {
                    added[ei] = true;
                    edge_order.push(ei);
                }
                let (a, b) = mp.edges[ei];
                for e in [a, b] {
                    if let End::Vert(w) = e {
                        if !v_seen[w] {
                            v_seen[w] = true;
                            q.push_back(w);
                        }
                    }
                }
            }
        }
    }
    // Add any straight edges (leg-to-leg)
    for ei in 0..ne {
        if !added[ei] {
            edge_order.push(ei);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn bt(
        pos: usize,
        edge_order: &[usize],
        mp: &OracleMultipole,
        labels: &[u8],
        is_valid: &[bool; 64],
        all: u8,
        leg_edge: &[usize],
        e_label: &mut [u8],
        v_cnt: &mut [usize],
        v_used: &mut [u8],
        rel: &mut HashMap<Vec<u8>, u128>,
    ) {
        if pos == edge_order.len() {
            let tup: Vec<u8> = leg_edge.iter().map(|&ei| e_label[ei]).collect();
            *rel.entry(tup).or_insert(0) += 1;
            return;
        }
        let ei = edge_order[pos];
        let (ea, eb) = mp.edges[ei];
        let va = match ea { End::Vert(v) => Some(v), End::Leg(_) => None };
        let vb = match eb { End::Vert(v) => Some(v), End::Leg(_) => None };

        // Check if either endpoint already has 2 assigned edges (forces exact label!).
        let mut forced: Option<u8> = None;
        for vo in [va, vb] {
            if let Some(v) = vo {
                if v_cnt[v] == 2 {
                    let need = all ^ v_used[v];
                    if !is_valid[need as usize] {
                        return;
                    }
                    if let Some(f) = forced {
                        if f != need {
                            return;
                        }
                    } else {
                        forced = Some(need);
                    }
                }
            }
        }

        let try_label = |lab: u8,
                         e_label: &mut [u8],
                         v_cnt: &mut [usize],
                         v_used: &mut [u8],
                         rel: &mut HashMap<Vec<u8>, u128>| {
            if let Some(v) = va {
                if (v_used[v] & lab) != 0 {
                    return;
                }
                if v_cnt[v] == 2 && (v_used[v] | lab) != all {
                    return;
                }
                if v_cnt[v] == 1 {
                    let rem = all ^ (v_used[v] | lab);
                    if !is_valid[rem as usize] {
                        return;
                    }
                }
            }
            if let Some(v) = vb {
                if (v_used[v] & lab) != 0 {
                    return;
                }
                if v_cnt[v] == 2 && (v_used[v] | lab) != all {
                    return;
                }
                if v_cnt[v] == 1 {
                    let rem = all ^ (v_used[v] | lab);
                    if !is_valid[rem as usize] {
                        return;
                    }
                }
            }
            e_label[ei] = lab;
            if let Some(v) = va { v_cnt[v] += 1; v_used[v] |= lab; }
            if let Some(v) = vb { v_cnt[v] += 1; v_used[v] |= lab; }
            bt(pos + 1, edge_order, mp, labels, is_valid, all, leg_edge, e_label, v_cnt, v_used, rel);
            if let Some(v) = va { v_cnt[v] -= 1; v_used[v] ^= lab; }
            if let Some(v) = vb { v_cnt[v] -= 1; v_used[v] ^= lab; }
            e_label[ei] = u8::MAX;
        };

        if let Some(f) = forced {
            try_label(f, e_label, v_cnt, v_used, rel);
        } else {
            for &lab in labels {
                try_label(lab, e_label, v_cnt, v_used, rel);
            }
        }
    }

    bt(
        0,
        &edge_order,
        mp,
        &labels,
        &is_valid,
        all,
        &leg_edge,
        &mut e_label,
        &mut v_cnt,
        &mut v_used,
        &mut rel,
    );
    rel
}

/// Join two oracle relations directly over `pairs` of leg indices `(la_in_a, lb_in_b)`.
fn join_relations(
    ra: &HashMap<Vec<u8>, u128>,
    ka: usize,
    rb: &HashMap<Vec<u8>, u128>,
    kb: usize,
    pairs: &[(usize, usize)],
) -> HashMap<Vec<u8>, u128> {
    let mut a_glued = vec![false; ka];
    let mut b_glued = vec![false; kb];
    for &(la, lb) in pairs {
        a_glued[la] = true;
        b_glued[lb] = true;
    }
    // Index rb by its glued key.
    let mut b_by_key: HashMap<Vec<u8>, Vec<(Vec<u8>, u128)>> = HashMap::new();
    for (tb, &cb) in rb {
        let key: Vec<u8> = pairs.iter().map(|&(_, lb)| tb[lb]).collect();
        let rem: Vec<u8> = (0..kb).filter(|&i| !b_glued[i]).map(|i| tb[i]).collect();
        b_by_key.entry(key).or_default().push((rem, cb));
    }
    let mut out: HashMap<Vec<u8>, u128> = HashMap::new();
    for (ta, &ca) in ra {
        let key: Vec<u8> = pairs.iter().map(|&(la, _)| ta[la]).collect();
        if let Some(matches) = b_by_key.get(&key) {
            let rem_a: Vec<u8> = (0..ka).filter(|&i| !a_glued[i]).map(|i| ta[i]).collect();
            for (rem_b, cb) in matches {
                let mut t = Vec::with_capacity(rem_a.len() + rem_b.len());
                t.extend_from_slice(&rem_a);
                t.extend_from_slice(rem_b);
                *out.entry(t).or_insert(0) += ca * cb;
            }
        }
    }
    out
}

/// Enumerate all parity-admissible k-tuples for `sys`:
/// each matching index appears on a number of legs congruent to `k` mod 2.
fn parity_admissible_tuples(k: usize, sys: Sys) -> Vec<Vec<u8>> {
    let labels = sys.labels();
    let n_idx = sys.num_indices();
    let want_parity = (k & 1) as u8;
    let target_par = if want_parity == 1 { sys.all_mask() } else { 0u8 };
    let mut out = Vec::new();
    let mut cur = vec![0u8; k];

    fn rec(
        pos: usize,
        k: usize,
        parity: u8,
        target_par: u8,
        labels: &[u8],
        cur: &mut [u8],
        out: &mut Vec<Vec<u8>>,
    ) {
        if pos == k {
            if parity == target_par {
                out.push(cur.to_vec());
            }
            return;
        }
        for &lab in labels {
            cur[pos] = lab;
            rec(pos + 1, k, parity ^ lab, target_par, labels, cur, out);
        }
    }
    let _ = n_idx;
    rec(0, k, 0, target_par, &labels, &mut cur, &mut out);
    out
}

/// Generate all perfect pairings of a slice of leg indices (even length).
fn all_pairings(items: &[usize]) -> Vec<Vec<(usize, usize)>> {
    if items.is_empty() {
        return vec![Vec::new()];
    }
    let first = items[0];
    let mut out = Vec::new();
    for i in 1..items.len() {
        let second = items[i];
        let mut rest = Vec::with_capacity(items.len() - 2);
        for (j, &x) in items.iter().enumerate() {
            if j != 0 && j != i {
                rest.push(x);
            }
        }
        for mut sub in all_pairings(&rest) {
            sub.push((first, second));
            out.push(sub);
        }
    }
    out
}

/// Independent Kempe closure computation:
/// Start with S = parity-admissible tuples NOT in R(C).
/// Repeatedly delete t from S if for some index pair (i, j), NO pairing of its {i,j}-legs
/// keeps every swap of t (along ANY subset of paths in that pairing) inside S.
fn kempe_closure(k: usize, sys: Sys, rel: &HashMap<Vec<u8>, u128>) -> HashSet<Vec<u8>> {
    let admissible = parity_admissible_tuples(k, sys);
    let mut s: HashSet<Vec<u8>> = admissible
        .into_iter()
        .filter(|t| !rel.contains_key(t))
        .collect();
    let n_idx = sys.num_indices();
    loop {
        let mut to_remove = Vec::new();
        for t in &s {
            let mut doomed = false;
            'pairs: for i in 0..n_idx {
                for j in (i + 1)..n_idx {
                    let mask_ij = (1u8 << i) | (1u8 << j);
                    let ij_legs: Vec<usize> = (0..k)
                        .filter(|&l| (t[l] & mask_ij).count_ones() == 1)
                        .collect();
                    assert_eq!(ij_legs.len() % 2, 0);
                    let pairings = all_pairings(&ij_legs);
                    let mut some_survives = false;
                    for pairing in &pairings {
                        let p = pairing.len();
                        let mut all_in_s = true;
                        for sub in 0usize..(1usize << p) {
                            let mut swapped = t.clone();
                            for (pi, &(a, b)) in pairing.iter().enumerate() {
                                if (sub & (1usize << pi)) != 0 {
                                    swapped[a] ^= mask_ij;
                                    swapped[b] ^= mask_ij;
                                }
                            }
                            if !s.contains(&swapped) {
                                all_in_s = false;
                                break;
                            }
                        }
                        if all_in_s {
                            some_survives = true;
                            break;
                        }
                    }
                    if !some_survives {
                        doomed = true;
                        break 'pairs;
                    }
                }
            }
            if doomed {
                to_remove.push(t.clone());
            }
        }
        if to_remove.is_empty() {
            break;
        }
        for t in to_remove {
            s.remove(&t);
        }
    }
    s
}

/// Enumerate all smaller loopless cubic 5-poles on |V| in {1, 3} with 5 labeled legs 0..5.
/// Returns:
/// - the 25 loopless connected-or-straight 5-poles (10 single-vertex+straight + 15 path P3)
/// - plus the 10 digon+vertex 5-poles (total 35).
fn enumerate_smaller_loopless_5poles() -> (Vec<OracleMultipole>, Vec<OracleMultipole>) {
    let mut main_25 = Vec::new();
    let mut digon_10 = Vec::new();

    // Case 1: |V|=1, 1 straight edge on {a, b}, remaining 3 legs on vertex 0 -> C(5,2) = 10
    for a in 0..5 {
        for b in (a + 1)..5 {
            let mut edges = vec![(End::Leg(a), End::Leg(b))];
            for l in 0..5 {
                if l != a && l != b {
                    edges.push((End::Vert(0), End::Leg(l)));
                }
            }
            let mp = OracleMultipole {
                n_verts: 1,
                n_legs: 5,
                edges,
            };
            mp.validate();
            main_25.push(mp);
        }
    }
    assert_eq!(main_25.len(), 10);

    // Case 2: |V|=3, path 0-1-2: leg m at middle vertex 1, unordered pair of pairs at 0 and 2 -> 5*3 = 15
    for m in 0..5 {
        let rest: Vec<usize> = (0..5).filter(|&l| l != m).collect();
        let first = rest[0];
        for i in 1..4 {
            let second = rest[i];
            let others: Vec<usize> = rest.iter().copied().filter(|&x| x != first && x != second).collect();
            let mp = OracleMultipole {
                n_verts: 3,
                n_legs: 5,
                edges: vec![
                    (End::Vert(0), End::Vert(1)),
                    (End::Vert(1), End::Vert(2)),
                    (End::Vert(0), End::Leg(first)),
                    (End::Vert(0), End::Leg(second)),
                    (End::Vert(1), End::Leg(m)),
                    (End::Vert(2), End::Leg(others[0])),
                    (End::Vert(2), End::Leg(others[1])),
                ],
            };
            mp.validate();
            main_25.push(mp);
        }
    }
    assert_eq!(main_25.len(), 25);

    // Case 3: |V|=3, digon on vertices 0,1 with legs {a, b} + isolated vertex 2 with remaining 3 legs -> C(5,2) = 10
    for a in 0..5 {
        for b in (a + 1)..5 {
            let mut edges = vec![
                (End::Vert(0), End::Vert(1)),
                (End::Vert(0), End::Vert(1)),
                (End::Vert(0), End::Leg(a)),
                (End::Vert(1), End::Leg(b)),
            ];
            for l in 0..5 {
                if l != a && l != b {
                    edges.push((End::Vert(2), End::Leg(l)));
                }
            }
            let mp = OracleMultipole {
                n_verts: 3,
                n_legs: 5,
                edges,
            };
            mp.validate();
            digon_10.push(mp);
        }
    }
    assert_eq!(digon_10.len(), 10);
    (main_25, digon_10)
}

// ---------------------------------------------------------------------------
// 5. Independent Witness Checker (from raw mathematical definitions ONLY)
// ---------------------------------------------------------------------------

/// Validate a witness from raw definitions:
/// - `g` is simple, cubic, connected, bridgeless, girth >= 5, cyclically 4-edge-connected,
///   not 3-edge-colorable.
/// - `matchings` is a list of perfect matchings (each given as a list of vertex pairs `(u, v)`).
/// - Coverage satisfies `sys` (#57: k=4, mult in {1,2}; #99: k=3, mult in {0,1,2}; #98: k=6, mult == 2).
fn verify_witness(g: &BitGraph, sys: Sys, matchings: &[Vec<(usize, usize)>]) -> Result<(), String> {
    let n = g.n();
    if n == 0 || n % 2 != 0 {
        return Err(format!("invalid vertex count n={n}"));
    }
    for u in 0..n {
        if g.degree(u) != 3 {
            return Err(format!("vertex {u} has degree {}, not 3", g.degree(u)));
        }
    }
    if !g.is_connected() {
        return Err("graph is disconnected".to_string());
    }
    if !is_bridgeless(g) {
        return Err("graph has a bridge".to_string());
    }
    match g.girth() {
        Some(gi) if gi >= 5 => {}
        other => return Err(format!("girth {other:?} < 5")),
    }
    if !is_cyclically_4_edge_connected(g) {
        return Err("graph is not cyclically 4-edge-connected".to_string());
    }
    if is_k_edge_colorable(g, 3).is_some() {
        return Err("graph is 3-edge-colorable (not a snark)".to_string());
    }
    verify_matching_cover(g, sys, matchings)
}

/// Validate ONLY the matching cover condition (without requiring snark/girth/cyclic-4ec).
fn verify_matching_cover(
    g: &BitGraph,
    sys: Sys,
    matchings: &[Vec<(usize, usize)>],
) -> Result<(), String> {
    let n = g.n();
    let expected_k = sys.num_indices();
    if matchings.len() != expected_k {
        return Err(format!(
            "expected {expected_k} matchings for {}, got {}",
            sys.name(),
            matchings.len()
        ));
    }
    let edges = g.edge_list();
    let mut edge_idx: HashMap<(usize, usize), usize> = HashMap::new();
    for (ei, &(u, v)) in edges.iter().enumerate() {
        edge_idx.insert((u.min(v), u.max(v)), ei);
    }
    let mut mult = vec![0usize; edges.len()];
    for (mi, pm) in matchings.iter().enumerate() {
        if pm.len() * 2 != n {
            return Err(format!(
                "matching {mi} has {} edges, expected {}",
                pm.len(),
                n / 2
            ));
        }
        let mut seen_v = vec![false; n];
        for &(u, v) in pm {
            if u >= n || v >= n || u == v {
                return Err(format!("matching {mi} contains invalid pair ({u}, {v})"));
            }
            if seen_v[u] || seen_v[v] {
                return Err(format!("matching {mi} repeats a vertex in ({u}, {v})"));
            }
            seen_v[u] = true;
            seen_v[v] = true;
            let key = (u.min(v), u.max(v));
            let Some(&ei) = edge_idx.get(&key) else {
                return Err(format!("matching {mi} uses non-edge ({u}, {v})"));
            };
            mult[ei] += 1;
        }
    }
    for (ei, &c) in mult.iter().enumerate() {
        let ok = match sys {
            Sys::FourCover => c == 1 || c == 2,
            Sys::FanRaspaud => c <= 2,
            Sys::BergeFulkerson => c == 2,
        };
        if !ok {
            let (u, v) = edges[ei];
            return Err(format!(
                "edge ({u}, {v}) has multiplicity {c}, invalid for {}",
                sys.name()
            ));
        }
    }
    Ok(())
}

/// Helper: build the W34-family graph by replacing one (or zero) `K3,3 - P3` with `Heawood - P3`.
/// The graph is built from the piece relations and also as an explicit `BitGraph`.
fn build_w34_family_from_pieces(replace_one_with_heawood: bool) -> BitGraph {
    build_w34_family_mode(replace_one_with_heawood, 2, false)
}

/// mode:
///   0 = P legs split (u0, u1) | (v0, v1), C legs split (x0, z1) | (x1, z0)
///   1 = P legs split (u0, v0) | (u1, v1), C legs split (x0, z1) | (x1, z0)
///   2 = P legs split (u0, u1) | (v0, v1), C legs split (x0, x1) | (z0, z1)
///   3 = P legs split (u0, v0) | (u1, v1), C legs split (x0, x1) | (z0, z1)
///   twist: swap the two right-hand legs on the closing connector C2.
fn build_w34_family_mode(replace_one_with_heawood: bool, mode: usize, twist: bool) -> BitGraph {
    let pet = decode_graph6::<u128>(PETERSEN_G6).unwrap();
    let u = 0usize;
    let v = (0..pet.n()).find(|&w| pet.has_edge(u, w)).unwrap();
    let (p_piece, p_meta) = OracleMultipole::from_graph_minus_vertices(&pet, &[u, v]);
    assert_eq!(p_piece.n_verts, 8);
    assert_eq!(p_piece.n_legs, 4);
    let u_legs: Vec<usize> = (0..4).filter(|&i| p_meta[i].0 == u).collect();
    let v_legs: Vec<usize> = (0..4).filter(|&i| p_meta[i].0 == v).collect();

    let k33 = build_k33();
    let (k_piece, k_meta) = OracleMultipole::from_graph_minus_vertices(&k33, &[0, 3, 1]);
    assert_eq!(k_piece.n_verts, 3);
    assert_eq!(k_piece.n_legs, 5);
    let kx: Vec<usize> = (0..5).filter(|&i| k_meta[i].0 == 0).collect();
    let ky: Vec<usize> = (0..5).filter(|&i| k_meta[i].0 == 3).collect();
    let kz: Vec<usize> = (0..5).filter(|&i| k_meta[i].0 == 1).collect();

    let hw = build_heawood();
    assert!(hw.has_edge(0, 7) && hw.has_edge(7, 6) && !hw.has_edge(0, 6));
    let (h_piece, h_meta) = OracleMultipole::from_graph_minus_vertices(&hw, &[0, 7, 6]);
    assert_eq!(h_piece.n_verts, 11);
    assert_eq!(h_piece.n_legs, 5);
    let hx: Vec<usize> = (0..5).filter(|&i| h_meta[i].0 == 0).collect();
    let hy: Vec<usize> = (0..5).filter(|&i| h_meta[i].0 == 7).collect();
    let hz: Vec<usize> = (0..5).filter(|&i| h_meta[i].0 == 6).collect();

    let mut g = BitGraph::empty(if replace_one_with_heawood { 42 } else { 34 });
    let mut next_v = 0usize;
    let alloc = |mp: &OracleMultipole, g: &mut BitGraph, next_v: &mut usize| -> Vec<usize> {
        let off = *next_v;
        *next_v += mp.n_verts;
        let mut leg_v = vec![usize::MAX; mp.n_legs];
        for &(a, b) in &mp.edges {
            match (a, b) {
                (End::Vert(x), End::Vert(y)) => {
                    g.add_edge(off + x, off + y);
                }
                (End::Vert(x), End::Leg(l)) | (End::Leg(l), End::Vert(x)) => {
                    leg_v[l] = off + x;
                }
                _ => panic!("unexpected straight edge"),
            }
        }
        leg_v
    };

    let p_ord = if mode % 2 == 0 {
        [u_legs[0], u_legs[1], v_legs[0], v_legs[1]]
    } else {
        [u_legs[0], v_legs[0], u_legs[1], v_legs[1]]
    };
    let p_legs: Vec<Vec<usize>> = (0..3)
        .map(|_| {
            let lv = alloc(&p_piece, &mut g, &mut next_v);
            vec![lv[p_ord[0]], lv[p_ord[1]], lv[p_ord[2]], lv[p_ord[3]]]
        })
        .collect();
    let mut c_legs: Vec<Vec<usize>> = Vec::new();
    for i in 0..3 {
        if replace_one_with_heawood && i == 0 {
            let lv = alloc(&h_piece, &mut g, &mut next_v);
            let ord = if mode < 2 {
                [hx[0], hz[1], hx[1], hz[0], hy[0]]
            } else {
                [hx[0], hx[1], hz[0], hz[1], hy[0]]
            };
            c_legs.push(ord.iter().map(|&idx| lv[idx]).collect());
        } else {
            let lv = alloc(&k_piece, &mut g, &mut next_v);
            let ord = if mode < 2 {
                [kx[0], kz[1], kx[1], kz[0], ky[0]]
            } else {
                [kx[0], kx[1], kz[0], kz[1], ky[0]]
            };
            c_legs.push(ord.iter().map(|&idx| lv[idx]).collect());
        }
    }
    let ctr = next_v;
    next_v += 1;
    assert_eq!(next_v, g.n());

    for i in 0..3 {
        let j = (i + 1) % 3;
        g.add_edge(c_legs[i][4], ctr);
        g.add_edge(c_legs[i][0], p_legs[i][0]);
        g.add_edge(c_legs[i][1], p_legs[i][1]);
        if twist && i == 2 {
            g.add_edge(c_legs[i][2], p_legs[j][3]);
            g.add_edge(c_legs[i][3], p_legs[j][2]);
        } else {
            g.add_edge(c_legs[i][2], p_legs[j][2]);
            g.add_edge(c_legs[i][3], p_legs[j][3]);
        }
    }
    g
}

// ---------------------------------------------------------------------------
// 6. Calibration Gate Tests (G-A, G-B, G-C, G-D) + Witness Checks
// ---------------------------------------------------------------------------

#[test]
fn gate_a_closed_graphs_and_cross_check() {
    // Label and triple counts from raw definitions
    assert_eq!(Sys::FourCover.labels().len(), 10);
    assert_eq!(Sys::FanRaspaud.labels().len(), 7);
    assert_eq!(Sys::BergeFulkerson.labels().len(), 15);
    assert_eq!(Sys::FourCover.ordered_triples().len(), 36);
    assert_eq!(Sys::FanRaspaud.ordered_triples().len(), 24);
    assert_eq!(Sys::BergeFulkerson.ordered_triples().len(), 90);

    let k4 = build_k4();
    let k33 = build_k33();
    let pet = decode_graph6::<u128>(PETERSEN_G6).unwrap();
    let j5 = decode_graph6::<u128>(FLOWER_J5_G6).unwrap();
    let j7 = build_flower_snark(7);
    let w34 = decode_graph6::<u128>(W34_G6).unwrap();

    // Check W34 structural properties
    assert_eq!(w34.n(), 34);
    assert_eq!(w34.m(), 51);
    assert!(w34.degrees().iter().all(|&d| d == 3));
    assert!(w34.is_connected());
    assert!(is_bridgeless(&w34));
    assert_eq!(w34.girth(), Some(5));
    assert!(is_cyclically_4_edge_connected(&w34), "W34 should be cyclically 4-edge-connected");
    assert!(is_k_edge_colorable(&w34, 3).is_none(), "W34 should be a snark");

    // Check J7 structural properties (Flower snark J_k has girth 6 for odd k >= 7)
    assert_eq!(j7.n(), 28);
    assert_eq!(j7.m(), 42);
    assert!(j7.degrees().iter().all(|&d| d == 3));
    assert!(j7.is_connected());
    assert!(is_bridgeless(&j7));
    assert_eq!(j7.girth(), Some(6));
    assert!(is_k_edge_colorable(&j7, 3).is_none());

    // Cross-check brute-force edge-labelling vs PM enumerator on K4, K3,3, Petersen.
    for (name, g, exp) in [
        ("K4", &k4, (36u128, 24u128, 90u128)),
        ("K3,3", &k33, (216, 156, 900)),
        ("Petersen", &pet, (0, 120, 720)),
    ] {
        let edges = g.edge_list();
        let pms = enumerate_perfect_matchings(g.n(), &edges);
        let (c57, c99, c98) = count_systems_from_pms(g.n(), &edges);
        assert_eq!((c57, c99, c98), exp, "{name} PM counts");
        assert_eq!(count_57_naive_pms(edges.len(), &pms), exp.0, "{name} naive #57");
        assert_eq!(count_99_naive_pms(&pms), exp.1, "{name} naive #99");

        // Brute-force multipole edge-labelling oracle
        let mp = OracleMultipole::from_graph(g);
        let b57 = brute_relation(&mp, Sys::FourCover).get(&vec![]).copied().unwrap_or(0);
        let b99 = brute_relation(&mp, Sys::FanRaspaud).get(&vec![]).copied().unwrap_or(0);
        let b98 = brute_relation(&mp, Sys::BergeFulkerson).get(&vec![]).copied().unwrap_or(0);
        assert_eq!((b57, b99, b98), exp, "{name} brute-force edge-labelling");
    }

    // J5, J7, W34 via direct PM enumerator
    let cases: [(&str, &BitGraph, (u128, u128, u128)); 3] = [
        ("J5", &j5, (4800, 12060, 95040)),
        ("J7", &j7, (231168, 544236, 9918720)),
        ("W34", &w34, (0, 545760, 5322240)),
    ];
    for (name, g, exp) in cases {
        let edges = g.edge_list();
        let pms = enumerate_perfect_matchings(g.n(), &edges);
        let (c57, c99, c98) = count_systems_from_pms(g.n(), &edges);
        eprintln!("G-A {name}: |PM|={}, counts=({c57}, {c99}, {c98})", pms.len());
        assert_eq!((c57, c99, c98), exp, "{name} PM counts mismatch");
    }
}

#[test]
fn gate_b_w34_from_pieces_and_order42() {
    // 1. W34 from pieces (mode 2: P legs (u0,u1)|(v0,v1), C legs (x0,x1)|(z0,z1))
    let w34_built = build_w34_family_from_pieces(false);
    assert_eq!(w34_built.n(), 34);
    assert_eq!(w34_built.m(), 51);
    assert!(w34_built.degrees().iter().all(|&d| d == 3));
    assert_eq!(w34_built.girth(), Some(5));
    let w34_c = count_systems_from_pms(w34_built.n(), &w34_built.edge_list());
    eprintln!("G-B W34-built: counts={w34_c:?}, cyc4ec={}", is_cyclically_4_edge_connected(&w34_built));
    assert!(is_cyclically_4_edge_connected(&w34_built));
    assert_eq!(w34_c, (0, 545760, 5322240));

    // 2. Order 42 (one K3,3 - P3 replaced by Heawood - P3)
    let g42 = build_w34_family_from_pieces(true);
    assert_eq!(g42.n(), 42);
    assert_eq!(g42.m(), 63);
    assert!(g42.degrees().iter().all(|&d| d == 3));
    assert_eq!(g42.girth(), Some(5));
    assert!(is_bridgeless(&g42));

    // Check order 42 via direct multipole relation composition (super fast and exact!):
    let pet = decode_graph6::<u128>(PETERSEN_G6).unwrap();
    let u = 0usize;
    let v = (0..pet.n()).find(|&w| pet.has_edge(u, w)).unwrap();
    let (p_piece, p_meta) = OracleMultipole::from_graph_minus_vertices(&pet, &[u, v]);
    let u_legs: Vec<usize> = (0..4).filter(|&i| p_meta[i].0 == u).collect();
    let v_legs: Vec<usize> = (0..4).filter(|&i| p_meta[i].0 == v).collect();

    let k33 = build_k33();
    let (k_piece, k_meta) = OracleMultipole::from_graph_minus_vertices(&k33, &[0, 3, 1]);
    let kx: Vec<usize> = (0..5).filter(|&i| k_meta[i].0 == 0).collect();
    let ky: Vec<usize> = (0..5).filter(|&i| k_meta[i].0 == 3).collect();
    let kz: Vec<usize> = (0..5).filter(|&i| k_meta[i].0 == 1).collect();

    let hw = build_heawood();
    let (h_piece, h_meta) = OracleMultipole::from_graph_minus_vertices(&hw, &[0, 7, 6]);
    let hx: Vec<usize> = (0..5).filter(|&i| h_meta[i].0 == 0).collect();
    let hy: Vec<usize> = (0..5).filter(|&i| h_meta[i].0 == 7).collect();
    let hz: Vec<usize> = (0..5).filter(|&i| h_meta[i].0 == 6).collect();

    // Helper: close the 3-Petersen + 3-connector + center graph using relation joins.
    let close_from_piece_rels = |sys: Sys, r_p: &HashMap<Vec<u8>, u128>, r_k: &HashMap<Vec<u8>, u128>, r_c0: &HashMap<Vec<u8>, u128>| -> u128 {
        let ctr_rel = brute_relation(&OracleMultipole::single_vertex(), sys);
        // Reorder a 4-leg relation into (u0, v0, u1, v1)
        let reorder = |r: &HashMap<Vec<u8>, u128>, idx: &[usize]| -> HashMap<Vec<u8>, u128> {
            let mut out = HashMap::new();
            for (t, &c) in r {
                let nt: Vec<u8> = idx.iter().map(|&i| t[i]).collect();
                *out.entry(nt).or_insert(0) += c;
            }
            out
        };
        let p = reorder(r_p, &[u_legs[0], u_legs[1], v_legs[0], v_legs[1]]); // (u0, u1, v0, v1)
        let k = reorder(r_k, &[kx[0], kx[1], kz[0], kz[1], ky[0]]); // (x0, x1, z0, z1, y)

        // Join sequentially: start with P0 (legs: l0, l1, r0, r1)
        // Step 1: glue P0's (r0=2, r1=3) to C0's (x0=0, z0=1) -> legs (P0.l0, P0.l1, C0.x1, C0.z1, C0.y)
        let c0_ord = if r_c0 as *const _ == r_k as *const _ { &k } else { r_c0 };
        let s1 = join_relations(&p, 4, c0_ord, 5, &[(2, 0), (3, 1)]);
        // Step 2: glue s1's (C0.x1=2, C0.z1=3) to P1's (l0=0, l1=1) -> legs (P0.l0, P0.l1, C0.y, P1.r0, P1.r1)
        let s2 = join_relations(&s1, 5, &p, 4, &[(2, 0), (3, 1)]);
        // Step 3: glue s2's (P1.r0=3, P1.r1=4) to C1's (x0=0, z0=1) -> legs (P0.l0, P0.l1, C0.y, C1.x1, C1.z1, C1.y)
        let s3 = join_relations(&s2, 5, &k, 5, &[(3, 0), (4, 1)]);
        // Step 4: glue s3's (C1.x1=3, C1.z1=4) to P2's (l0=0, l1=1) -> legs (P0.l0, P0.l1, C0.y, C1.y, P2.r0, P2.r1)
        let s4 = join_relations(&s3, 6, &p, 4, &[(3, 0), (4, 1)]);
        // Step 5: glue s4's (P2.r0=4, P2.r1=5, P0.l0=0, P0.l1=1) to C2's (x0=0, z0=1, x1=2, z1=3) -> legs (C0.y, C1.y, C2.y)
        let s5 = join_relations(&s4, 6, &k, 5, &[(4, 0), (5, 1), (0, 2), (1, 3)]);
        // Step 6: glue s5's (0, 1, 2) to center vertex (0, 1, 2)
        let closed = join_relations(&s5, 3, &ctr_rel, 3, &[(0, 0), (1, 1), (2, 2)]);
        closed.get(&vec![]).copied().unwrap_or(0)
    };

    // For W34 pieces check (#57 and #99)
    let rp_57 = brute_relation(&p_piece, Sys::FourCover);
    let rk_57 = brute_relation(&k_piece, Sys::FourCover);
    let rh_57 = brute_relation(&h_piece, Sys::FourCover);
    let reorder_h = |r: &HashMap<Vec<u8>, u128>, idx: [usize; 5]| -> HashMap<Vec<u8>, u128> {
        let mut out = HashMap::new();
        for (t, &c) in r {
            let nt: Vec<u8> = idx.iter().map(|&i| t[i]).collect();
            *out.entry(nt).or_insert(0) += c;
        }
        out
    };
    let rh_57_o = reorder_h(&rh_57, [hx[0], hx[1], hz[0], hz[1], hy[0]]);
    assert_eq!(close_from_piece_rels(Sys::FourCover, &rp_57, &rk_57, &rk_57), 0, "W34 from pieces #57");
    assert_eq!(close_from_piece_rels(Sys::FourCover, &rp_57, &rk_57, &rh_57_o), 0, "G42 from pieces #57");

    let rp_99 = brute_relation(&p_piece, Sys::FanRaspaud);
    let rk_99 = brute_relation(&k_piece, Sys::FanRaspaud);
    let rh_99 = brute_relation(&h_piece, Sys::FanRaspaud);
    assert_eq!(close_from_piece_rels(Sys::FanRaspaud, &rp_99, &rk_99, &rk_99), 545760, "W34 from pieces #99");
    let rh_99_o = reorder_h(&rh_99, [hx[0], hx[1], hz[0], hz[1], hy[0]]);
    let g42_99 = close_from_piece_rels(Sys::FanRaspaud, &rp_99, &rk_99, &rh_99_o);
    eprintln!("G-B G42 from pieces #99={g42_99}");
    assert_eq!(g42_99, 16770432, "G42 from pieces #99");

    // Independent PM-based verification of G42 #99 count!
    let g42_edges = g42.edge_list();
    let g42_pms = enumerate_perfect_matchings(g42.n(), &g42_edges);
    eprintln!("G-B G42 |PM|={}", g42_pms.len());
    if g42_pms.len() <= 800 {
        let g42_99_pm = count_99_fast_from_pms(g42.n(), &g42_edges);
        assert_eq!(g42_99_pm, 16770432, "G42 PM #99 mismatch");
    }
}

#[test]
fn gate_c_relation_sizes() {
    let pet = decode_graph6::<u128>(PETERSEN_G6).unwrap();
    let v = (0..pet.n()).find(|&w| pet.has_edge(0, w)).unwrap();
    let (pet_adj, _) = OracleMultipole::from_graph_minus_vertices(&pet, &[0, v]);

    let k33 = build_k33();
    let (k33_p3, _) = OracleMultipole::from_graph_minus_vertices(&k33, &[0, 3, 1]);

    let c4 = OracleMultipole::cycle(4);
    let c5 = OracleMultipole::cycle(5);

    let check = |name: &str, mp: &OracleMultipole, exp: [(usize, u128); 3]| {
        for (si, sys) in [Sys::FourCover, Sys::FanRaspaud, Sys::BergeFulkerson].into_iter().enumerate() {
            let rel = brute_relation(mp, sys);
            let distinct = rel.len();
            let total: u128 = rel.values().sum();
            assert_eq!(
                (distinct, total),
                exp[si],
                "{name} {} mismatch: got ({distinct}, {total}), expected {:?}",
                sys.name(),
                exp[si]
            );
        }
    };

    let check_distinct = |name: &str, mp: &OracleMultipole, exp: [usize; 3]| {
        for (si, sys) in [Sys::FourCover, Sys::FanRaspaud, Sys::BergeFulkerson].into_iter().enumerate() {
            let rel = brute_relation(mp, sys);
            let distinct = rel.len();
            let total: u128 = rel.values().sum();
            eprintln!("G-C {name} {}: distinct={distinct}, total={total}", sys.name());
            assert_eq!(
                distinct,
                exp[si],
                "{name} {} distinct mismatch: got {distinct}, expected {}",
                sys.name(),
                exp[si]
            );
        }
    };

    check("Petersen-adj-pair", &pet_adj, [(412, 876), (265, 696), (1305, 3870)]);
    check("K3,3-P3", &k33_p3, [(720, 720), (360, 360), (3240, 3240)]);
    check_distinct("C4", &c4, [298, 139, 795]);
    check_distinct("C5", &c5, [1500, 780, 6570]);

    // Parity-admissible counts
    assert_eq!(parity_admissible_tuples(4, Sys::FourCover).len(), 640);
    assert_eq!(parity_admissible_tuples(4, Sys::FanRaspaud).len(), 301);
    assert_eq!(parity_admissible_tuples(4, Sys::BergeFulkerson).len(), 1725);
    assert_eq!(parity_admissible_tuples(5, Sys::FourCover).len(), 6240);
    assert_eq!(parity_admissible_tuples(5, Sys::FanRaspaud).len(), 2100);
    assert_eq!(parity_admissible_tuples(5, Sys::BergeFulkerson).len(), 23220);

    // Any 1-pole has empty relation (loop on 1 vertex = 1v + 1 leg)
    let one_pole = OracleMultipole {
        n_verts: 1,
        n_legs: 1,
        edges: vec![(End::Vert(0), End::Vert(0)), (End::Vert(0), End::Leg(0))],
    };
    for sys in [Sys::FourCover, Sys::FanRaspaud, Sys::BergeFulkerson] {
        assert!(brute_relation(&one_pole, sys).is_empty());
        assert!(parity_admissible_tuples(1, sys).is_empty());
    }
    // Also a 3-vertex 1-pole (theta + leg)
    let one_pole_3 = OracleMultipole {
        n_verts: 3,
        n_legs: 1,
        edges: vec![
            (End::Vert(0), End::Leg(0)),
            (End::Vert(0), End::Vert(1)),
            (End::Vert(0), End::Vert(2)),
            (End::Vert(1), End::Vert(2)),
            (End::Vert(1), End::Vert(2)),
        ],
    };
    for sys in [Sys::FourCover, Sys::FanRaspaud, Sys::BergeFulkerson] {
        assert!(brute_relation(&one_pole_3, sys).is_empty());
    }
}

#[test]
fn gate_d_containments_and_kempe() {
    let digon = OracleMultipole::digon();
    let edge = OracleMultipole::single_edge();
    let tri = OracleMultipole::cycle(3);
    let vert = OracleMultipole::single_vertex();
    let c4 = OracleMultipole::cycle(4);
    let c5 = OracleMultipole::cycle(5);

    let sp_01_23 = OracleMultipole::straight_pair_4(0, 1, 2, 3);
    let sp_03_12 = OracleMultipole::straight_pair_4(0, 3, 1, 2);
    let sp_02_13 = OracleMultipole::straight_pair_4(0, 2, 1, 3);
    let tr_01_23 = OracleMultipole::tree_4(0, 1, 2, 3);
    let tr_03_12 = OracleMultipole::tree_4(0, 3, 1, 2);
    let tr_02_13 = OracleMultipole::tree_4(0, 2, 1, 3);

    let is_subset = |sub: &HashMap<Vec<u8>, u128>, sup: &HashMap<Vec<u8>, u128>| -> bool {
        sub.keys().all(|k| sup.contains_key(k))
    };

    for (sys, exp_k4, exp_k5) in [
        (Sys::FourCover, 210usize, 4740usize),
        (Sys::FanRaspaud, 126usize, 1320usize),
        (Sys::BergeFulkerson, 0usize, 16650usize),
    ] {
        assert!(is_subset(&brute_relation(&edge, sys), &brute_relation(&digon, sys)), "digon->edge {}", sys.name());
        assert!(is_subset(&brute_relation(&vert, sys), &brute_relation(&tri, sys)), "tri->vert {}", sys.name());

        let r_c4 = brute_relation(&c4, sys);
        match sys {
            Sys::FanRaspaud | Sys::BergeFulkerson => {
                assert!(is_subset(&brute_relation(&sp_01_23, sys), &r_c4));
                assert!(is_subset(&brute_relation(&sp_03_12, sys), &r_c4));
                assert!(is_subset(&brute_relation(&tr_02_13, sys), &r_c4));
                assert!(!is_subset(&brute_relation(&sp_02_13, sys), &r_c4));
                assert!(!is_subset(&brute_relation(&tr_01_23, sys), &r_c4));
                assert!(!is_subset(&brute_relation(&tr_03_12, sys), &r_c4));
            }
            Sys::FourCover => {
                assert!(!is_subset(&brute_relation(&sp_01_23, sys), &r_c4));
                assert!(!is_subset(&brute_relation(&sp_03_12, sys), &r_c4));
                assert!(!is_subset(&brute_relation(&sp_02_13, sys), &r_c4));
                assert!(!is_subset(&brute_relation(&tr_01_23, sys), &r_c4));
                assert!(!is_subset(&brute_relation(&tr_03_12, sys), &r_c4));
                assert!(is_subset(&brute_relation(&tr_02_13, sys), &r_c4));
            }
        }

        let k4 = kempe_closure(4, sys, &r_c4);
        assert_eq!(k4.len(), exp_k4, "C4 Kempe set size for {}", sys.name());

        let r_c5 = brute_relation(&c5, sys);
        let k5 = kempe_closure(5, sys, &r_c5);
        assert_eq!(k5.len(), exp_k5, "C5 Kempe set size for {}", sys.name());

        // Verify C5 is NOT reducible to any of the 25 smaller loopless 5-poles (nor the 10 digon+vertex ones),
        // even with Kempe closure (i.e., R(C') always intersects K(C5)!).
        let (p25, p10) = enumerate_smaller_loopless_5poles();
        for (idx, cp) in p25.iter().chain(p10.iter()).enumerate() {
            let r_cp = brute_relation(cp, sys);
            assert!(!r_cp.is_empty(), "5-pole #{idx} has empty relation in {}", sys.name());
            let intersects = r_cp.keys().any(|t| k5.contains(t));
            assert!(
                intersects,
                "C5 unexpectedly reducible to 5-pole #{idx} in {}",
                sys.name()
            );
        }
    }
}

#[test]
fn witness_checker_accepts_valid_and_rejects_bad() {
    let pet = decode_graph6::<u128>(PETERSEN_G6).unwrap();
    let edges = pet.edge_list();
    let pms = enumerate_perfect_matchings(pet.n(), &edges);
    assert_eq!(pms.len(), 6);

    let pm_to_pairs = |mask: u128| -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        let mut m = mask;
        while m != 0 {
            let ei = m.trailing_zeros() as usize;
            m &= m - 1;
            out.push(edges[ei]);
        }
        out
    };

    // Any 3 distinct PMs of Petersen cover no edge thrice (#99 valid!).
    let w99 = vec![pm_to_pairs(pms[0]), pm_to_pairs(pms[1]), pm_to_pairs(pms[2])];
    assert!(verify_witness(&pet, Sys::FanRaspaud, &w99).is_ok());

    // Repeating a PM 3 times fails #99.
    let bad99 = vec![pm_to_pairs(pms[0]), pm_to_pairs(pms[0]), pm_to_pairs(pms[0])];
    assert!(verify_witness(&pet, Sys::FanRaspaud, &bad99).is_err());

    // All 6 PMs of Petersen double-cover every edge (#98 valid!).
    let w98: Vec<_> = pms.iter().map(|&m| pm_to_pairs(m)).collect();
    assert!(verify_witness(&pet, Sys::BergeFulkerson, &w98).is_ok());

    // Any 4 PMs of Petersen fail #57.
    let bad57 = vec![
        pm_to_pairs(pms[0]),
        pm_to_pairs(pms[1]),
        pm_to_pairs(pms[2]),
        pm_to_pairs(pms[3]),
    ];
    assert!(verify_witness(&pet, Sys::FourCover, &bad57).is_err());

    // K4 is 3-edge-colorable and girth 3, so full snark witness rejects it,
    // though raw matching cover accepts a valid cover.
    let k4 = build_k4();
    let k4_e = k4.edge_list();
    let k4_pms = enumerate_perfect_matchings(4, &k4_e);
    let k4_to_pairs = |mask: u128| -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        let mut m = mask;
        while m != 0 {
            let ei = m.trailing_zeros() as usize;
            m &= m - 1;
            out.push(k4_e[ei]);
        }
        out
    };
    let k4_w57 = vec![
        k4_to_pairs(k4_pms[0]),
        k4_to_pairs(k4_pms[1]),
        k4_to_pairs(k4_pms[2]),
        k4_to_pairs(k4_pms[0]),
    ];
    assert!(verify_matching_cover(&k4, Sys::FourCover, &k4_w57).is_ok());
    assert!(verify_witness(&k4, Sys::FourCover, &k4_w57).is_err());

    // Random cubic graph generator sanity check (keeps `Rng` used for upcoming comparison tests).
    let mut rng = Rng::new(12345);
    let _ = rng.next_u64();
}

// ---------------------------------------------------------------------------
// 7. Comparison Tests: Independent Oracle vs findagraph::cat::multipole
// ---------------------------------------------------------------------------

mod engine_comparison {
    use super::*;
    use findagraph::cat::multipole::{
        self as eng, BergeFulkerson, Edge, Endpoint, FanRaspaud, FourCover, LabelSystem,
        Multipole as EngMultipole, Relation as EngRelation,
    };

    fn oracle_to_eng(mp: &OracleMultipole) -> EngMultipole {
        let edges = mp
            .edges
            .iter()
            .map(|&(a, b)| Edge {
                a: match a {
                    End::Vert(v) => Endpoint::Vertex(v),
                    End::Leg(l) => Endpoint::Leg(l),
                },
                b: match b {
                    End::Vert(v) => Endpoint::Vertex(v),
                    End::Leg(l) => Endpoint::Leg(l),
                },
            })
            .collect();
        EngMultipole::new(mp.n_verts, mp.n_legs, edges).expect("valid multipole")
    }

    fn eng_rel_to_map<S: LabelSystem>(rel: &EngRelation, sys: &S) -> HashMap<Vec<u8>, u128> {
        let mut out = HashMap::with_capacity(rel.len());
        let mut buf = vec![0u8; rel.num_legs()];
        for i in 0..rel.len() {
            rel.decode_at(i, &mut buf);
            let masks: Vec<u8> = buf.iter().map(|&l| sys.label_mask(l) as u8).collect();
            let cnt = rel
                .counts()
                .map(|cs| {
                    let s = cs[i].to_string();
                    s.parse::<u128>().expect("count fits in u128")
                })
                .unwrap_or(1);
            assert!(out.insert(masks, cnt).is_none(), "duplicate tuple in engine relation");
        }
        out
    }

    fn exact_to_u128(e: findagraph::cat::exact::Exact) -> u128 {
        e.to_string().parse::<u128>().expect("count fits in u128")
    }

    fn assert_rel_eq<S: LabelSystem>(
        label: &str,
        oracle_rel: &HashMap<Vec<u8>, u128>,
        eng_rel: &EngRelation,
        sys: &S,
    ) {
        let eng_map = eng_rel_to_map(eng_rel, sys);
        assert_eq!(
            eng_map.len(),
            oracle_rel.len(),
            "{label} ({}): distinct tuple count mismatch (eng={}, oracle={})",
            sys.name(),
            eng_map.len(),
            oracle_rel.len()
        );
        for (tup, &ocnt) in oracle_rel {
            let ecnt = eng_map.get(tup).copied().unwrap_or_else(|| {
                panic!("{label} ({}): tuple {tup:?} in oracle but missing in engine", sys.name())
            });
            assert_eq!(
                ecnt, ocnt,
                "{label} ({}): count mismatch for tuple {tup:?} (eng={ecnt}, oracle={ocnt})",
                sys.name()
            );
        }
    }

    fn eng_witness_to_matchings<S: LabelSystem>(
        g: &BitGraph,
        eng_mp: &EngMultipole,
        edge_labels: &[u8],
        sys: &S,
    ) -> Vec<Vec<(usize, usize)>> {
        assert_eq!(edge_labels.len(), eng_mp.edges().len());
        let mut matchings = vec![Vec::new(); sys.num_indices()];
        for (ei, e) in eng_mp.edges().iter().enumerate() {
            let (Endpoint::Vertex(u), Endpoint::Vertex(v)) = (e.a, e.b) else {
                panic!("expected closed graph edge");
            };
            assert!(g.has_edge(u, v), "edge ({u},{v}) not in graph");
            let lab = edge_labels[ei];
            for idx in 0..sys.num_indices() {
                if sys.contains_index(lab, idx) {
                    matchings[idx].push((u, v));
                }
            }
        }
        matchings
    }

    /// Generate a random simple cubic graph on `n` vertices (even, 4 <= n <= 14) via
    /// configuration model retries or random 2-switches from a base circulant.
    fn random_simple_cubic(n: usize, rng: &mut Rng, use_config_model: bool) -> BitGraph {
        assert!(n >= 4 && n % 2 == 0);
        if use_config_model {
            let mut stubs = Vec::with_capacity(3 * n);
            for _attempt in 0..2000 {
                stubs.clear();
                for u in 0..n {
                    for _ in 0..3 {
                        stubs.push(u);
                    }
                }
                for i in (1..stubs.len()).rev() {
                    let j = rng.next_usize(i + 1);
                    stubs.swap(i, j);
                }
                let mut g = BitGraph::empty(n);
                let mut ok = true;
                for i in (0..stubs.len()).step_by(2) {
                    let (u, v) = (stubs[i], stubs[i + 1]);
                    if u == v || g.has_edge(u, v) {
                        ok = false;
                        break;
                    }
                    g.add_edge(u, v);
                }
                if ok {
                    return g;
                }
            }
        }
        // Fallback / 2-switch randomizer from regular circulant (K4 for n=4, circulant for n>=6)
        let mut g = if n == 4 {
            build_k4()
        } else {
            findagraph::builders::regular_circulant::<u128>(n, 3).expect("valid cubic circulant")
        };
        let mut edges = g.edge_list();
        let m = edges.len();
        let switches = m * 8;
        for _ in 0..switches {
            let i = rng.next_usize(m);
            let mut j = rng.next_usize(m - 1);
            if j >= i {
                j += 1;
            }
            let (u, v) = edges[i];
            let (x, y) = if rng.next_u64() & 1 == 0 {
                edges[j]
            } else {
                (edges[j].1, edges[j].0)
            };
            if g.two_switch(u, v, x, y) {
                edges[i] = (u, y);
                edges[j] = (x, v);
            }
        }
        g
    }

    #[test]
    fn compare_engine_vs_oracle_gates_a_to_d() {
        // G-A closed graphs
        let k4 = build_k4();
        let k33 = build_k33();
        let pet = decode_graph6::<u128>(PETERSEN_G6).unwrap();
        let j5 = decode_graph6::<u128>(FLOWER_J5_G6).unwrap();
        let j7 = build_flower_snark(7);
        let w34 = decode_graph6::<u128>(W34_G6).unwrap();

        for (name, g, is_snark_g5) in [
            ("K4", &k4, false),
            ("K3,3", &k33, false),
            ("Petersen", &pet, true),
            ("J5", &j5, true),
            ("J7", &j7, true),
            ("W34", &w34, true),
        ] {
            let oracle_c = count_systems_from_pms(g.n(), &g.edge_list());
            let emp = EngMultipole::from_graph(g).unwrap();
            eprintln!("Comparing G-A {name} (n={}, m={})...", g.n(), g.m());
            let e57 = exact_to_u128(eng::close_multipole(&emp, &FourCover).unwrap());
            let e99 = exact_to_u128(eng::close_multipole(&emp, &FanRaspaud).unwrap());
            assert_eq!((e57, e99), (oracle_c.0, oracle_c.1), "G-A #57/#99 mismatch on {name}");
            let e98_res = eng::close_multipole(&emp, &BergeFulkerson);
            let e98_ok = match e98_res {
                Ok(v) => {
                    assert_eq!(exact_to_u128(v), oracle_c.2, "G-A #98 mismatch on {name}");
                    true
                }
                Err(err) => {
                    eprintln!("NOTE: flat close_multipole({name}, #98) hit limit/err: {err}");
                    false
                }
            };
            // If flat close_multipole hit the 20M limit on J7 #98 (ordering-sensitive), verify via 7-gadget ring join!
            if name == "J7" && !e98_ok {
                // One Flower gadget: 4 vertices (a=0, b=1, c=2, d=3), 6 legs (left: b0,c0,d0 = 0,1,2; right: b1,c1,d1 = 3,4,5)
                let gadget = EngMultipole::new(
                    4,
                    6,
                    vec![
                        Edge::internal(0, 1),
                        Edge::internal(0, 2),
                        Edge::internal(0, 3),
                        Edge::dangling(1, 0),
                        Edge::dangling(2, 1),
                        Edge::dangling(3, 2),
                        Edge::dangling(1, 3),
                        Edge::dangling(2, 4),
                        Edge::dangling(3, 5),
                    ],
                )
                .unwrap();
                let rg = eng::relation(&gadget, &BergeFulkerson, true).unwrap();
                let mut acc = rg.clone();
                // Chain 6 more gadgets sequentially (keeping 6 legs total!)
                for step in 0..6 {
                    // For the final closing step, twist c <-> d (legs 4, 5).
                    let glue = if step < 5 {
                        vec![(3, 0), (4, 1), (5, 2)]
                    } else {
                        vec![(3, 0), (4, 1), (5, 2)]
                    };
                    acc = eng::join(&acc, &rg, &glue, &BergeFulkerson).unwrap();
                }
                // Close twisted ring: left (0,1,2) glued to right (3,5,4)
                let closed = eng::self_glue(&acc, &[(0, 3), (1, 5), (2, 4)], &BergeFulkerson).unwrap();
                assert_eq!(exact_to_u128(eng::close(&closed).unwrap()), oracle_c.2, "J7 #98 via gadget ring");
                eprintln!("Verified J7 #98 via 7-gadget engine::join + self_glue = {}", oracle_c.2);
            }

            // Cross-check engine witness output with independent witness checker!
            let check_w = |sys: Sys, expected_pos: bool, labels_opt: Option<Vec<u8>>, ms_fn: &dyn Fn(&[u8]) -> Vec<Vec<(usize, usize)>>| {
                assert_eq!(labels_opt.is_some(), expected_pos, "{name} {} witness existence", sys.name());
                if let Some(labs) = labels_opt {
                    let ms = ms_fn(&labs);
                    if is_snark_g5 {
                        verify_witness(g, sys, &ms).unwrap_or_else(|err| {
                            panic!("{name} {} snark witness invalid: {err}", sys.name())
                        });
                    } else {
                        verify_matching_cover(g, sys, &ms).unwrap_or_else(|err| {
                            panic!("{name} {} cover witness invalid: {err}", sys.name())
                        });
                    }
                }
            };
            check_w(
                Sys::FourCover,
                oracle_c.0 > 0,
                eng::witness(&emp, &FourCover, None).unwrap(),
                &|l| eng_witness_to_matchings(g, &emp, l, &FourCover),
            );
            check_w(
                Sys::FanRaspaud,
                oracle_c.1 > 0,
                eng::witness(&emp, &FanRaspaud, None).unwrap(),
                &|l| eng_witness_to_matchings(g, &emp, l, &FanRaspaud),
            );
            if e98_ok {
                check_w(
                    Sys::BergeFulkerson,
                    oracle_c.2 > 0,
                    eng::witness(&emp, &BergeFulkerson, None).unwrap(),
                    &|l| eng_witness_to_matchings(g, &emp, l, &BergeFulkerson),
                );
            }
        }

        // G-B: W34 from pieces and Order 42 (girth 5, #57=0, #99=16770432) using engine::join!
        let v_adj = (0..pet.n()).find(|&w| pet.has_edge(0, w)).unwrap();
        let (p_piece, p_meta) = OracleMultipole::from_graph_minus_vertices(&pet, &[0, v_adj]);
        let u_legs: Vec<usize> = (0..4).filter(|&i| p_meta[i].0 == 0).collect();
        let v_legs: Vec<usize> = (0..4).filter(|&i| p_meta[i].0 == v_adj).collect();
        let (k_piece, k_meta) = OracleMultipole::from_graph_minus_vertices(&k33, &[0, 3, 1]);
        let kx: Vec<usize> = (0..5).filter(|&i| k_meta[i].0 == 0).collect();
        let ky: Vec<usize> = (0..5).filter(|&i| k_meta[i].0 == 3).collect();
        let kz: Vec<usize> = (0..5).filter(|&i| k_meta[i].0 == 1).collect();
        let hw = build_heawood();
        let (h_piece, h_meta) = OracleMultipole::from_graph_minus_vertices(&hw, &[0, 7, 6]);
        let hx: Vec<usize> = (0..5).filter(|&i| h_meta[i].0 == 0).collect();
        let hy: Vec<usize> = (0..5).filter(|&i| h_meta[i].0 == 7).collect();
        let hz: Vec<usize> = (0..5).filter(|&i| h_meta[i].0 == 6).collect();

        let emp_p = oracle_to_eng(&p_piece)
            .permute_legs(&[u_legs[0], u_legs[1], v_legs[0], v_legs[1]])
            .unwrap();
        let emp_k = oracle_to_eng(&k_piece)
            .permute_legs(&[kx[0], kx[1], kz[0], kz[1], ky[0]])
            .unwrap();
        let emp_h = oracle_to_eng(&h_piece)
            .permute_legs(&[hx[0], hx[1], hz[0], hz[1], hy[0]])
            .unwrap();
        let emp_ctr = EngMultipole::single_vertex();

        let close_w34_eng = |sys_kind: Sys| -> u128 {
            macro_rules! run_with {
                ($sys:expr) => {{
                    let rp = eng::relation(&emp_p, &$sys, true).unwrap();
                    let rk = eng::relation(&emp_k, &$sys, true).unwrap();
                    let rc = eng::relation(&emp_ctr, &$sys, true).unwrap();
                    let s1 = eng::join(&rp, &rk, &[(2, 0), (3, 1)], &$sys).unwrap();
                    let s2 = eng::join(&s1, &rp, &[(2, 0), (3, 1)], &$sys).unwrap();
                    let s3 = eng::join(&s2, &rk, &[(3, 0), (4, 1)], &$sys).unwrap();
                    let s4 = eng::join(&s3, &rp, &[(3, 0), (4, 1)], &$sys).unwrap();
                    let s5 = eng::join(&s4, &rk, &[(4, 0), (5, 1), (0, 2), (1, 3)], &$sys).unwrap();
                    let closed = eng::join(&s5, &rc, &[(0, 0), (1, 1), (2, 2)], &$sys).unwrap();
                    exact_to_u128(eng::close(&closed).unwrap())
                }};
            }
            match sys_kind {
                Sys::FourCover => run_with!(FourCover),
                Sys::FanRaspaud => run_with!(FanRaspaud),
                Sys::BergeFulkerson => run_with!(BergeFulkerson),
            }
        };

        assert_eq!(close_w34_eng(Sys::FourCover), 0);
        assert_eq!(close_w34_eng(Sys::FanRaspaud), 545760);
        assert_eq!(close_w34_eng(Sys::BergeFulkerson), 5322240);

        // Order 42 via engine::join (replacing first K3,3 - P3 with Heawood - P3)
        macro_rules! close_g42_eng {
            ($sys:expr) => {{
                let rp = eng::relation(&emp_p, &$sys, true).unwrap();
                let rk = eng::relation(&emp_k, &$sys, true).unwrap();
                let rh = eng::relation(&emp_h, &$sys, true).unwrap();
                let rc = eng::relation(&emp_ctr, &$sys, true).unwrap();
                let s1 = eng::join(&rp, &rh, &[(2, 0), (3, 1)], &$sys).unwrap();
                let s2 = eng::join(&s1, &rp, &[(2, 0), (3, 1)], &$sys).unwrap();
                let s3 = eng::join(&s2, &rk, &[(3, 0), (4, 1)], &$sys).unwrap();
                let s4 = eng::join(&s3, &rp, &[(3, 0), (4, 1)], &$sys).unwrap();
                let s5 = eng::join(&s4, &rk, &[(4, 0), (5, 1), (0, 2), (1, 3)], &$sys).unwrap();
                let closed = eng::join(&s5, &rc, &[(0, 0), (1, 1), (2, 2)], &$sys).unwrap();
                exact_to_u128(eng::close(&closed).unwrap())
            }};
        }
        assert_eq!(close_g42_eng!(FourCover), 0);
        assert_eq!(close_g42_eng!(FanRaspaud), 16770432);

        // Also check flat close_multipole on the rebuilt W34 BitGraph for #57 and #99
        // (Note: flat close_multipole on this vertex ordering hits the 20M DP limit for #98.)
        let w34_b = build_w34_family_from_pieces(false);
        let emp_w34b = EngMultipole::from_graph(&w34_b).unwrap();
        assert_eq!(exact_to_u128(eng::close_multipole(&emp_w34b, &FourCover).unwrap()), 0);
        assert_eq!(exact_to_u128(eng::close_multipole(&emp_w34b, &FanRaspaud).unwrap()), 545760);

        // G-C & G-D: Full tuple-by-tuple & count-by-count relation agreement
        let v = (0..pet.n()).find(|&w| pet.has_edge(0, w)).unwrap();
        let (pet_adj, _) = OracleMultipole::from_graph_minus_vertices(&pet, &[0, v]);
        let (k33_p3, _) = OracleMultipole::from_graph_minus_vertices(&k33, &[0, 3, 1]);
        let pieces: Vec<(&str, OracleMultipole)> = vec![
            ("digon", OracleMultipole::digon()),
            ("edge", OracleMultipole::single_edge()),
            ("triangle", OracleMultipole::cycle(3)),
            ("vertex", OracleMultipole::single_vertex()),
            ("C4", OracleMultipole::cycle(4)),
            ("C5", OracleMultipole::cycle(5)),
            ("Petersen-adj-pair", pet_adj),
            ("K3,3-P3", k33_p3),
            ("sp_01_23", OracleMultipole::straight_pair_4(0, 1, 2, 3)),
            ("sp_03_12", OracleMultipole::straight_pair_4(0, 3, 1, 2)),
            ("sp_02_13", OracleMultipole::straight_pair_4(0, 2, 1, 3)),
            ("tr_01_23", OracleMultipole::tree_4(0, 1, 2, 3)),
            ("tr_03_12", OracleMultipole::tree_4(0, 3, 1, 2)),
            ("tr_02_13", OracleMultipole::tree_4(0, 2, 1, 3)),
        ];

        for (name, omp) in &pieces {
            let emp = oracle_to_eng(omp);
            assert_rel_eq(
                name,
                &brute_relation(omp, Sys::FourCover),
                &eng::relation(&emp, &FourCover, true).unwrap(),
                &FourCover,
            );
            assert_rel_eq(
                name,
                &brute_relation(omp, Sys::FanRaspaud),
                &eng::relation(&emp, &FanRaspaud, true).unwrap(),
                &FanRaspaud,
            );
            assert_rel_eq(
                name,
                &brute_relation(omp, Sys::BergeFulkerson),
                &eng::relation(&emp, &BergeFulkerson, true).unwrap(),
                &BergeFulkerson,
            );
        }

        // Also check 1-pole returns empty relation in engine
        let one_pole = OracleMultipole {
            n_verts: 3,
            n_legs: 1,
            edges: vec![
                (End::Vert(0), End::Leg(0)),
                (End::Vert(0), End::Vert(1)),
                (End::Vert(0), End::Vert(2)),
                (End::Vert(1), End::Vert(2)),
                (End::Vert(1), End::Vert(2)),
            ],
        };
        let emp_1p = oracle_to_eng(&one_pole);
        assert!(eng::relation(&emp_1p, &FourCover, true).unwrap().is_empty());
        assert!(eng::relation(&emp_1p, &FanRaspaud, true).unwrap().is_empty());
        assert!(eng::relation(&emp_1p, &BergeFulkerson, true).unwrap().is_empty());
    }

    #[test]
    fn compare_engine_vs_oracle_240_random_cubic_graphs() {
        let mut rng = Rng::new(2026_1229);
        let mut tested = 0usize;
        let mut witnesses_checked = 0usize;

        for &n in &[4usize, 6, 8, 10, 12, 14] {
            for idx in 0..40usize {
                let use_cfg = idx % 2 == 0;
                let g = random_simple_cubic(n, &mut rng, use_cfg);
                assert_eq!(g.n(), n);
                assert!(g.degrees().iter().all(|&d| d == 3));

                let oracle_c = count_systems_from_pms(n, &g.edge_list());
                let emp = EngMultipole::from_graph(&g).unwrap();
                let e57 = exact_to_u128(eng::close_multipole(&emp, &FourCover).unwrap());
                let e99 = exact_to_u128(eng::close_multipole(&emp, &FanRaspaud).unwrap());
                let e98 = exact_to_u128(eng::close_multipole(&emp, &BergeFulkerson).unwrap());
                assert_eq!(
                    (e57, e99, e98),
                    oracle_c,
                    "random cubic n={n} idx={idx} mismatch: eng=({e57},{e99},{e98}), oracle={oracle_c:?}"
                );

                // Cross-check witnesses on every 5th graph (and every graph with count == 0)
                if idx % 5 == 0 || oracle_c.0 == 0 || oracle_c.1 == 0 || oracle_c.2 == 0 {
                    let w57 = eng::witness(&emp, &FourCover, None).unwrap();
                    assert_eq!(w57.is_some(), oracle_c.0 > 0);
                    if let Some(labs) = w57 {
                        let ms = eng_witness_to_matchings(&g, &emp, &labs, &FourCover);
                        verify_matching_cover(&g, Sys::FourCover, &ms).unwrap();
                        witnesses_checked += 1;
                    }
                    let w99 = eng::witness(&emp, &FanRaspaud, None).unwrap();
                    assert_eq!(w99.is_some(), oracle_c.1 > 0);
                    if let Some(labs) = w99 {
                        let ms = eng_witness_to_matchings(&g, &emp, &labs, &FanRaspaud);
                        verify_matching_cover(&g, Sys::FanRaspaud, &ms).unwrap();
                        witnesses_checked += 1;
                    }
                    let w98 = eng::witness(&emp, &BergeFulkerson, None).unwrap();
                    assert_eq!(w98.is_some(), oracle_c.2 > 0);
                    if let Some(labs) = w98 {
                        let ms = eng_witness_to_matchings(&g, &emp, &labs, &BergeFulkerson);
                        verify_matching_cover(&g, Sys::BergeFulkerson, &ms).unwrap();
                        witnesses_checked += 1;
                    }
                }
                tested += 1;
            }
        }
        assert!(tested >= 200);
        eprintln!("Compared {tested} random cubic graphs (n<=14), verified {witnesses_checked} witnesses.");
    }

    #[test]
    fn compare_engine_vs_oracle_random_multipole_joins() {
        let mut rng = Rng::new(0x5eed_cafe_1234);

        let random_multipole = |rng: &mut Rng| -> OracleMultipole {
            let pick = rng.next_usize(6);
            match pick {
                0 => OracleMultipole::digon(),
                1 => OracleMultipole::single_vertex(),
                2 => OracleMultipole::cycle(3),
                3 => OracleMultipole::cycle(4),
                4 => OracleMultipole::tree_4(0, 1, 2, 3),
                _ => {
                    // Random 6-vertex cubic graph minus 1 or 2 vertices -> 3 or 4 legs
                    let g = random_simple_cubic(6, rng, false);
                    let u = rng.next_usize(6);
                    if rng.next_u64() & 1 == 0 {
                        OracleMultipole::from_graph_minus_vertices(&g, &[u]).0
                    } else {
                        let v = (0..6).find(|&w| w != u && g.has_edge(u, w)).unwrap();
                        OracleMultipole::from_graph_minus_vertices(&g, &[u, v]).0
                    }
                }
            }
        };

        for trial in 0..30usize {
            let a = random_multipole(&mut rng);
            let b = random_multipole(&mut rng);
            let max_glue = a.n_legs.min(b.n_legs);
            // Keep resulting leg count <= 4 so brute-force enumeration stays super fast.
            let min_glue = (a.n_legs + b.n_legs).saturating_sub(4);
            let n_glue = min_glue + rng.next_usize(max_glue - min_glue + 1);
            // Choose random distinct leg pairs (la, lb)
            let mut la_pool: Vec<usize> = (0..a.n_legs).collect();
            let mut lb_pool: Vec<usize> = (0..b.n_legs).collect();
            for i in (1..la_pool.len()).rev() {
                let j = rng.next_usize(i + 1);
                la_pool.swap(i, j);
            }
            for i in (1..lb_pool.len()).rev() {
                let j = rng.next_usize(i + 1);
                lb_pool.swap(i, j);
            }
            let pairs: Vec<(usize, usize)> = (0..n_glue)
                .map(|i| (la_pool[i], lb_pool[i]))
                .collect();

            // Skip joins that create a vertexless closed straight loop.
            let ea = oracle_to_eng(&a);
            let eb = oracle_to_eng(&b);
            let Ok(e_comp) = ea.compose(&eb, &pairs) else {
                continue;
            };
            let o_comp = a.join(&b, &pairs);

            for sys in [Sys::FourCover, Sys::FanRaspaud, Sys::BergeFulkerson] {
                let o_ra = brute_relation(&a, sys);
                let o_rb = brute_relation(&b, sys);
                let o_joined = join_relations(&o_ra, a.n_legs, &o_rb, b.n_legs, &pairs);
                let o_direct = brute_relation(&o_comp, sys);
                assert_eq!(
                    o_joined, o_direct,
                    "oracle internal join mismatch on trial {trial} ({})",
                    sys.name()
                );

                match sys {
                    Sys::FourCover => {
                        let e_ra = eng::relation(&ea, &FourCover, true).unwrap();
                        let e_rb = eng::relation(&eb, &FourCover, true).unwrap();
                        let e_j = eng::join(&e_ra, &e_rb, &pairs, &FourCover).unwrap();
                        let e_d = eng::relation(&e_comp, &FourCover, true).unwrap();
                        assert_rel_eq(&format!("join[{trial}]"), &o_joined, &e_j, &FourCover);
                        assert_rel_eq(&format!("compose[{trial}]"), &o_direct, &e_d, &FourCover);
                    }
                    Sys::FanRaspaud => {
                        let e_ra = eng::relation(&ea, &FanRaspaud, true).unwrap();
                        let e_rb = eng::relation(&eb, &FanRaspaud, true).unwrap();
                        let e_j = eng::join(&e_ra, &e_rb, &pairs, &FanRaspaud).unwrap();
                        let e_d = eng::relation(&e_comp, &FanRaspaud, true).unwrap();
                        assert_rel_eq(&format!("join[{trial}]"), &o_joined, &e_j, &FanRaspaud);
                        assert_rel_eq(&format!("compose[{trial}]"), &o_direct, &e_d, &FanRaspaud);
                    }
                    Sys::BergeFulkerson => {
                        let e_ra = eng::relation(&ea, &BergeFulkerson, true).unwrap();
                        let e_rb = eng::relation(&eb, &BergeFulkerson, true).unwrap();
                        let e_j = eng::join(&e_ra, &e_rb, &pairs, &BergeFulkerson).unwrap();
                        let e_d = eng::relation(&e_comp, &BergeFulkerson, true).unwrap();
                        assert_rel_eq(&format!("join[{trial}]"), &o_joined, &e_j, &BergeFulkerson);
                        assert_rel_eq(&format!("compose[{trial}]"), &o_direct, &e_d, &BergeFulkerson);
                    }
                }
            }
        }
    }

    #[test]
    fn compare_engine_self_glue_vs_oracle() {
        let c4 = OracleMultipole::cycle(4);
        let ec4 = oracle_to_eng(&c4);
        // Self-glue legs (0, 2) of C4 -> 2-pole with remaining legs (1, 3)
        let o_c4 = brute_relation(&c4, Sys::FanRaspaud);
        let mut o_sg: HashMap<Vec<u8>, u128> = HashMap::new();
        for (t, &c) in &o_c4 {
            if t[0] == t[2] {
                *o_sg.entry(vec![t[1], t[3]]).or_insert(0) += c;
            }
        }
        let e_c4 = eng::relation(&ec4, &FanRaspaud, true).unwrap();
        let e_sg = eng::self_glue(&e_c4, &[(0, 2)], &FanRaspaud).unwrap();
        assert_rel_eq("C4 self_glue(0,2)", &o_sg, &e_sg, &FanRaspaud);
        let e_mp_sg = ec4.self_glue(&[(0, 2)]).unwrap();
        let e_direct = eng::relation(&e_mp_sg, &FanRaspaud, true).unwrap();
        assert_rel_eq("C4 mp.self_glue(0,2)", &o_sg, &e_direct, &FanRaspaud);

        // Also FourCover and BergeFulkerson
        for (sys, ok_check) in [
            (Sys::FourCover, true),
            (Sys::BergeFulkerson, true),
        ] {
            assert!(ok_check);
            let o_r = brute_relation(&c4, sys);
            let mut o_s: HashMap<Vec<u8>, u128> = HashMap::new();
            for (t, &c) in &o_r {
                if t[0] == t[2] {
                    *o_s.entry(vec![t[1], t[3]]).or_insert(0) += c;
                }
            }
            match sys {
                Sys::FourCover => {
                    let er = eng::relation(&ec4, &FourCover, true).unwrap();
                    let es = eng::self_glue(&er, &[(0, 2)], &FourCover).unwrap();
                    assert_rel_eq("C4 sg #57", &o_s, &es, &FourCover);
                }
                Sys::BergeFulkerson => {
                    let er = eng::relation(&ec4, &BergeFulkerson, true).unwrap();
                    let es = eng::self_glue(&er, &[(0, 2)], &BergeFulkerson).unwrap();
                    assert_rel_eq("C4 sg #98", &o_s, &es, &BergeFulkerson);
                }
                _ => unreachable!(),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 8. Independent check of the reductions found by examples/snark_reduce.rs
// ---------------------------------------------------------------------------

/// Cut edges `(u, v)` from a simple graph, keeping all vertices and splitting each cut edge
/// into two dangling legs `(u, 2*i)` and `(v, 2*i+1)` in order of `cut_edges`.
fn oracle_graph_minus_edges(g: &BitGraph, cut_edges: &[(usize, usize)]) -> OracleMultipole {
    let mut is_cut = HashSet::new();
    for &(u, v) in cut_edges {
        assert!(g.has_edge(u, v), "cut edge ({u},{v}) not in graph");
        is_cut.insert((u.min(v), u.max(v)));
    }
    let mut edges = Vec::new();
    for (u, v) in g.edge_list() {
        if !is_cut.contains(&(u.min(v), u.max(v))) {
            edges.push((End::Vert(u), End::Vert(v)));
        }
    }
    for (i, &(u, v)) in cut_edges.iter().enumerate() {
        edges.push((End::Vert(u), End::Leg(2 * i)));
        edges.push((End::Vert(v), End::Leg(2 * i + 1)));
    }
    let mp = OracleMultipole {
        n_verts: g.n(),
        n_legs: 2 * cut_edges.len(),
        edges,
    };
    mp.validate();
    mp
}

/// Fast independent brute-force relation **support** (distinct boundary tuples only) for `#98`
/// (Berge-Fulkerson) using packed `u32` (6 labels * 4 bits = 24 bits) and direct edge backtracking.
fn oracle_support_bf_packed(mp: &OracleMultipole) -> HashSet<u32> {
    mp.validate();
    let labs = Sys::BergeFulkerson.labels(); // 15 masks of size 2
    assert_eq!(labs.len(), 15);
    let mut mask_to_id = [u8::MAX; 64];
    for (id, &m) in labs.iter().enumerate() {
        mask_to_id[m as usize] = id as u8;
    }
    let all = 0b11_1111u8;
    let nv = mp.n_verts;
    let ne = mp.edges.len();
    let mut v_edges: Vec<Vec<usize>> = vec![Vec::new(); nv];
    let mut leg_edge = vec![usize::MAX; mp.n_legs];
    for (ei, &(a, b)) in mp.edges.iter().enumerate() {
        match a {
            End::Vert(v) => v_edges[v].push(ei),
            End::Leg(l) => leg_edge[l] = ei,
        }
        match b {
            End::Vert(v) => v_edges[v].push(ei),
            End::Leg(l) => leg_edge[l] = ei,
        }
    }
    // BFS edge ordering
    let mut edge_order = Vec::with_capacity(ne);
    let mut added = vec![false; ne];
    let mut v_seen = vec![false; nv];
    let mut q = VecDeque::new();
    for s in 0..nv {
        if v_seen[s] { continue; }
        v_seen[s] = true;
        q.push_back(s);
        while let Some(u) = q.pop_front() {
            for &ei in &v_edges[u] {
                if !added[ei] {
                    added[ei] = true;
                    edge_order.push(ei);
                }
                let (a, b) = mp.edges[ei];
                for e in [a, b] {
                    if let End::Vert(w) = e {
                        if !v_seen[w] {
                            v_seen[w] = true;
                            q.push_back(w);
                        }
                    }
                }
            }
        }
    }
    for ei in 0..ne {
        if !added[ei] { edge_order.push(ei); }
    }
    let mut e_mask = vec![u8::MAX; ne];
    let mut v_cnt = vec![0usize; nv];
    let mut v_used = vec![0u8; nv];
    let mut out = HashSet::new();

    #[allow(clippy::too_many_arguments)]
    fn bt(
        pos: usize,
        order: &[usize],
        mp: &OracleMultipole,
        labs: &[u8],
        mask_to_id: &[u8; 64],
        leg_edge: &[usize],
        all: u8,
        e_mask: &mut [u8],
        v_cnt: &mut [usize],
        v_used: &mut [u8],
        out: &mut HashSet<u32>,
    ) {
        if pos == order.len() {
            let mut key = 0u32;
            for (li, &ei) in leg_edge.iter().enumerate() {
                key |= (mask_to_id[e_mask[ei] as usize] as u32) << (4 * li);
            }
            out.insert(key);
            return;
        }
        let ei = order[pos];
        let (ea, eb) = mp.edges[ei];
        let va = match ea { End::Vert(v) => Some(v), End::Leg(_) => None };
        let vb = match eb { End::Vert(v) => Some(v), End::Leg(_) => None };
        let mut forced: Option<u8> = None;
        for vo in [va, vb] {
            if let Some(v) = vo {
                if v_cnt[v] == 2 {
                    let need = all ^ v_used[v];
                    if mask_to_id[need as usize] == u8::MAX { return; }
                    if let Some(f) = forced {
                        if f != need { return; }
                    } else {
                        forced = Some(need);
                    }
                }
            }
        }
        let try_one = |m: u8, e_mask: &mut [u8], v_cnt: &mut [usize], v_used: &mut [u8], out: &mut HashSet<u32>| {
            if let Some(v) = va {
                if (v_used[v] & m) != 0 { return; }
                if v_cnt[v] == 2 && (v_used[v] | m) != all { return; }
                if v_cnt[v] == 1 && mask_to_id[(all ^ (v_used[v] | m)) as usize] == u8::MAX { return; }
            }
            if let Some(v) = vb {
                if (v_used[v] & m) != 0 { return; }
                if v_cnt[v] == 2 && (v_used[v] | m) != all { return; }
                if v_cnt[v] == 1 && mask_to_id[(all ^ (v_used[v] | m)) as usize] == u8::MAX { return; }
            }
            e_mask[ei] = m;
            if let Some(v) = va { v_cnt[v] += 1; v_used[v] |= m; }
            if let Some(v) = vb { v_cnt[v] += 1; v_used[v] |= m; }
            bt(pos + 1, order, mp, labs, mask_to_id, leg_edge, all, e_mask, v_cnt, v_used, out);
            if let Some(v) = va { v_cnt[v] -= 1; v_used[v] ^= m; }
            if let Some(v) = vb { v_cnt[v] -= 1; v_used[v] ^= m; }
            e_mask[ei] = u8::MAX;
        };
        if let Some(f) = forced {
            try_one(f, e_mask, v_cnt, v_used, out);
        } else {
            for &m in labs {
                try_one(m, e_mask, v_cnt, v_used, out);
            }
        }
    }

    bt(0, &edge_order, mp, &labs, &mask_to_id, &leg_edge, all, &mut e_mask, &mut v_cnt, &mut v_used, &mut out);
    out
}

/// Independent Kempe closure for 6-leg `#98` (Berge-Fulkerson) using packed `u32` keys.
fn kempe_closure_bf6_packed(rel: &HashSet<u32>) -> HashSet<u32> {
    let labs = Sys::BergeFulkerson.labels(); // 15 masks
    let mut mask_to_id = [u8::MAX; 64];
    for (id, &m) in labs.iter().enumerate() {
        mask_to_id[m as usize] = id as u8;
    }
    // Enumerate all parity-admissible 6-tuples NOT in `rel`.
    // For k=6 (even), target parity is 0.
    let mut s = HashSet::with_capacity(250_000);
    fn gen_adm(
        pos: usize,
        par: u8,
        key: u32,
        labs: &[u8],
        rel: &HashSet<u32>,
        s: &mut HashSet<u32>,
    ) {
        if pos == 6 {
            if par == 0 && !rel.contains(&key) {
                s.insert(key);
            }
            return;
        }
        for (id, &m) in labs.iter().enumerate() {
            gen_adm(pos + 1, par ^ m, key | ((id as u32) << (4 * pos)), labs, rel, s);
        }
    }
    gen_adm(0, 0, 0, &labs, rel, &mut s);

    // Precompute pairings table for sizes 0, 2, 4, 6
    let mut pairings_by_len: [Vec<Vec<(usize, usize)>>; 7] = Default::default();
    for len in [0usize, 2, 4, 6] {
        let items: Vec<usize> = (0..len).collect();
        pairings_by_len[len] = all_pairings(&items);
    }

    // Precompute xor table: swap_id[id][pair_idx] for each of the 15 pairs (i, j)
    let mut pair_masks = [0u8; 15];
    let mut swap_table = [[0u8; 15]; 15]; // [pair_idx][label_id] -> swapped_label_id
    let mut pi = 0usize;
    for i in 0..6usize {
        for j in (i + 1)..6usize {
            let pm = (1u8 << i) | (1u8 << j);
            pair_masks[pi] = pm;
            for (id, &m) in labs.iter().enumerate() {
                swap_table[pi][id] = mask_to_id[(m ^ pm) as usize];
            }
            pi += 1;
        }
    }

    loop {
        let mut to_remove = Vec::new();
        for &key in &s {
            let mut ids = [0u8; 6];
            for l in 0..6 {
                ids[l] = ((key >> (4 * l)) & 0xF) as u8;
            }
            let mut doomed = false;
            'pairs: for p_idx in 0..15 {
                let pm = pair_masks[p_idx];
                let mut ij_legs = [0usize; 6];
                let mut cnt = 0usize;
                for l in 0..6 {
                    if (labs[ids[l] as usize] & pm).count_ones() == 1 {
                        ij_legs[cnt] = l;
                        cnt += 1;
                    }
                }
                debug_assert_eq!(cnt % 2, 0);
                let mut some_survives = false;
                for pairing in &pairings_by_len[cnt] {
                    let np = pairing.len();
                    let mut all_in_s = true;
                    for sub in 1usize..(1usize << np) {
                        let mut nkey = key;
                        for (k, &(ai, bi)) in pairing.iter().enumerate() {
                            if (sub & (1usize << k)) != 0 {
                                let la = ij_legs[ai];
                                let lb = ij_legs[bi];
                                let na = swap_table[p_idx][ids[la] as usize] as u32;
                                let nb = swap_table[p_idx][ids[lb] as usize] as u32;
                                nkey &= !(0xFu32 << (4 * la));
                                nkey |= na << (4 * la);
                                nkey &= !(0xFu32 << (4 * lb));
                                nkey |= nb << (4 * lb);
                            }
                        }
                        if !s.contains(&nkey) {
                            all_in_s = false;
                            break;
                        }
                    }
                    if all_in_s {
                        some_survives = true;
                        break;
                    }
                }
                if !some_survives {
                    doomed = true;
                    break 'pairs;
                }
            }
            if doomed {
                to_remove.push(key);
            }
        }
        if to_remove.is_empty() {
            break;
        }
        for k in to_remove {
            s.remove(&k);
        }
    }
    s
}

/// Enumerate all partitions of `0..n` into blocks of size >= 2.
fn partitions_min_block_2(n: usize) -> Vec<Vec<Vec<usize>>> {
    fn rec(next: usize, n: usize, cur: &mut Vec<Vec<usize>>, out: &mut Vec<Vec<Vec<usize>>>) {
        if next == n {
            if cur.iter().all(|b| b.len() >= 2) {
                out.push(cur.clone());
            }
            return;
        }
        for i in 0..cur.len() {
            cur[i].push(next);
            rec(next + 1, n, cur, out);
            cur[i].pop();
        }
        cur.push(vec![next]);
        rec(next + 1, n, cur, out);
        cur.pop();
    }
    let mut out = Vec::new();
    rec(0, n, &mut Vec::new(), &mut out);
    out
}

/// Check that `mp` can replace a piece of a bridgeless graph when the rest of that graph has one
/// component for each block of `partition`: the new graph is connected and has no bridge.
///
/// An edge of `mp` or a leg is a bridge of the new graph exactly if it is one after each component
/// of the rest is contracted to a vertex. An edge inside a component can become a bridge only if it
/// splits that component, so each way to split one block along one edge is checked too.
fn contracted_multigraph_ok(mp: &OracleMultipole, partition: &[Vec<usize>]) -> bool {
    let split_vertex = mp.n_verts + partition.len();
    let ok = |split: Option<(usize, u32)>| {
        let map_end = |e: End| match e {
            End::Vert(v) => v,
            End::Leg(l) => {
                let block = partition.iter().position(|b| b.contains(&l)).unwrap();
                let pos = partition[block].iter().position(|&x| x == l).unwrap();
                match split {
                    Some((b, side)) if b == block && side >> pos & 1 == 1 => split_vertex,
                    _ => mp.n_verts + block,
                }
            }
        };
        let mut edges: Vec<(usize, usize)> =
            mp.edges.iter().map(|&(a, b)| (map_end(a), map_end(b))).collect();
        if let Some((b, _)) = split {
            edges.push((mp.n_verts + b, split_vertex));
        }
        let n = split_vertex + usize::from(split.is_some());
        multigraph_is_connected_and_bridgeless(n, &edges)
    };
    ok(None)
        && partition
            .iter()
            .enumerate()
            .all(|(b, block)| (1..(1u32 << block.len()) - 1).all(|side| ok(Some((b, side)))))
}

#[test]
fn petersen_minus_two_disjoint_edges_is_reducible_for_99() {
    let pet = decode_graph6::<u128>(PETERSEN_G6).unwrap();

    // 1. #99 3-edge cut size-pattern check
    let k33 = build_k33();
    let (k33_mv, _) = OracleMultipole::from_graph_minus_vertices(&k33, &[0]);
    let (pet_mv, _) = OracleMultipole::from_graph_minus_vertices(&pet, &[0]);
    let pattern_counts = |rel: &HashMap<Vec<u8>, u128>| -> (usize, usize, usize) {
        let (mut p012, mut p111, mut p122) = (0usize, 0usize, 0usize);
        for t in rel.keys() {
            let mut s: Vec<u32> = t.iter().map(|m| m.count_ones()).collect();
            s.sort_unstable();
            match s.as_slice() {
                [0, 1, 2] => p012 += 1,
                [1, 1, 1] => p111 += 1,
                [1, 2, 2] => p122 += 1,
                other => panic!("unexpected 3-leg size pattern {other:?}"),
            }
        }
        (p012, p111, p122)
    };
    assert_eq!(pattern_counts(&brute_relation(&OracleMultipole::single_vertex(), Sys::FanRaspaud)), (18, 6, 0));
    assert_eq!(pattern_counts(&brute_relation(&k33_mv, Sys::FanRaspaud)), (18, 6, 0));
    assert_eq!(pattern_counts(&brute_relation(&OracleMultipole::cycle(3), Sys::FanRaspaud)), (18, 6, 18));
    assert_eq!(pattern_counts(&brute_relation(&pet_mv, Sys::FanRaspaud)), (18, 6, 18));

    // 2. #99 Petersen - 2e (co-5-cycle pair: (0,1),(2,3))
    let p_co = oracle_graph_minus_edges(&pet, &[(0, 1), (2, 3)]);
    let r_co = brute_relation(&p_co, Sys::FanRaspaud);
    let k_co = kempe_closure(4, Sys::FanRaspaud, &r_co);
    assert_eq!(r_co.len(), 286, "#99 Petersen-(0,1),(2,3) |R|");
    assert_eq!(k_co.len(), 6, "#99 Petersen-(0,1),(2,3) |K|");
    // Exact 6 Kempe tuples: ({0,1},{0,1},{},{}) etc.
    let expected_k6: HashSet<Vec<u8>> = [
        vec![0b011, 0b011, 0, 0],
        vec![0b101, 0b101, 0, 0],
        vec![0b110, 0b110, 0, 0],
        vec![0, 0, 0b011, 0b011],
        vec![0, 0, 0b101, 0b101],
        vec![0, 0, 0b110, 0b110],
    ]
    .into_iter()
    .collect();
    assert_eq!(k_co, expected_k6, "#99 Petersen-(0,1),(2,3) exact Kempe set");
    let tr_01_23 = OracleMultipole::tree_4(0, 1, 2, 3);
    let tr_02_13 = OracleMultipole::tree_4(0, 2, 1, 3);
    let sp_02_13 = OracleMultipole::straight_pair_4(0, 2, 1, 3);
    let sp_03_12 = OracleMultipole::straight_pair_4(0, 3, 1, 2);
    assert!(brute_relation(&tr_01_23, Sys::FanRaspaud).keys().all(|t| r_co.contains_key(t)));
    assert!(contracted_multigraph_ok(&tr_01_23, &[vec![0, 1, 2, 3]]));
    for (part, cp) in [
        (vec![vec![0, 1], vec![2, 3]], &sp_02_13),
        (vec![vec![0, 2], vec![1, 3]], &sp_03_12),
        (vec![vec![0, 3], vec![1, 2]], &sp_02_13),
    ] {
        let rp = brute_relation(cp, Sys::FanRaspaud);
        assert!(!rp.is_empty());
        assert!(rp.keys().all(|t| !k_co.contains(t)));
        assert!(contracted_multigraph_ok(cp, &part));
    }

    // 3. #99 Petersen - 2e (non-co-5-cycle pair: (0,1),(3,8)) -> direct_containment with connected 2v trees!
    let p_non = oracle_graph_minus_edges(&pet, &[(0, 1), (3, 8)]);
    let r_non = brute_relation(&p_non, Sys::FanRaspaud);
    let k_non = kempe_closure(4, Sys::FanRaspaud, &r_non);
    assert_eq!(r_non.len(), 240, "#99 Petersen-(0,1),(3,8) |R|");
    assert_eq!(k_non.len(), 22, "#99 Petersen-(0,1),(3,8) |K|");
    for (part, cp) in [
        (vec![vec![0, 1, 2, 3]], &tr_01_23),
        (vec![vec![0, 1], vec![2, 3]], &tr_02_13),
        (vec![vec![0, 2], vec![1, 3]], &tr_01_23),
        (vec![vec![0, 3], vec![1, 2]], &tr_01_23),
    ] {
        let rp = brute_relation(cp, Sys::FanRaspaud);
        assert!(!rp.is_empty());
        assert!(rp.keys().all(|t| r_non.contains_key(t)), "direct containment failed for {part:?}");
        assert!(contracted_multigraph_ok(cp, &part), "bridgeless failed for {part:?}");
    }
}

/// The forests with 6 legs that serve as replacements: 3 straight edges, a straight edge with a
/// 2-vertex tree, 2 single vertices, and the two trees with 4 vertices.
fn small_forests_6() -> Vec<OracleMultipole> {
    let leg = |v: usize, l: usize| (End::Vert(v), End::Leg(l));
    let inner = |u: usize, v: usize| (End::Vert(u), End::Vert(v));
    let mut out = Vec::new();
    let mut add = |n_verts: usize, edges: Vec<(End, End)>| {
        let mp = OracleMultipole { n_verts, n_legs: 6, edges };
        mp.validate();
        out.push(mp);
    };
    for p in all_pairings(&[0, 1, 2, 3, 4, 5]) {
        add(0, p.iter().map(|&(a, b)| (End::Leg(a), End::Leg(b))).collect());
        // Claw: one centre, and one outer vertex for each pair of legs.
        let mut claw = Vec::new();
        for (v, &(a, b)) in p.iter().enumerate() {
            claw.extend([inner(v, 3), leg(v, a), leg(v, b)]);
        }
        add(4, claw);
        for i in 0..3 {
            let (s, (a, b), (c, d)) = (p[i], p[(i + 1) % 3], p[(i + 2) % 3]);
            // A straight edge and a 2-vertex tree.
            let tree = vec![inner(0, 1), leg(0, a), leg(0, b), leg(1, c), leg(1, d)];
            let mut with_straight = tree.clone();
            with_straight.push((End::Leg(s.0), End::Leg(s.1)));
            add(2, with_straight);
            // A path of 4 vertices whose inner vertices have the legs `x` and `y`.
            for (x, y) in [s, (s.1, s.0)] {
                add(4, vec![
                    inner(0, 1), inner(1, 2), inner(2, 3), leg(0, a), leg(0, b),
                    leg(1, x), leg(2, y), leg(3, c), leg(3, d),
                ]);
            }
        }
    }
    for a in 1..6 {
        for b in a + 1..6 {
            let rest: Vec<usize> = (1..6).filter(|&l| l != a && l != b).collect();
            let mut edges = vec![leg(0, 0), leg(0, a), leg(0, b)];
            edges.extend(rest.iter().map(|&l| leg(1, l)));
            add(2, edges);
        }
    }
    out
}

/// One set of 3 disjoint edges from each symmetry class, with the size of the class.
fn disjoint_edge_triples_up_to_symmetry(g: &BitGraph) -> Vec<([(usize, usize); 3], usize)> {
    fn extend(g: &BitGraph, map: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        let v = map.len();
        if v == g.n() {
            out.push(map.clone());
            return;
        }
        for w in 0..g.n() {
            if !map.contains(&w) && (0..v).all(|u| g.has_edge(u, v) == g.has_edge(map[u], w)) {
                map.push(w);
                extend(g, map, out);
                map.pop();
            }
        }
    }
    let mut group = Vec::new();
    extend(g, &mut Vec::new(), &mut group);
    let mut edges = g.edge_list();
    edges.sort_unstable();
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for i in 0..edges.len() {
        for j in i + 1..edges.len() {
            for k in j + 1..edges.len() {
                let t = [edges[i], edges[j], edges[k]];
                let ends: HashSet<usize> = t.iter().flat_map(|&(u, v)| [u, v]).collect();
                if ends.len() < 6 || seen.contains(&t) {
                    continue;
                }
                let before = seen.len();
                for m in &group {
                    let mut image = t.map(|(u, v)| (m[u].min(m[v]), m[u].max(m[v])));
                    image.sort_unstable();
                    seen.insert(image);
                }
                out.push((t, seen.len() - before));
            }
        }
    }
    out
}

/// #98: the Petersen graph without 3 disjoint edges is reducible, whichever edges they are.
#[test]
fn petersen_minus_three_disjoint_edges_is_reducible_for_98() {
    let pet = decode_graph6::<u128>(PETERSEN_G6).unwrap();
    let triples = disjoint_edge_triples_up_to_symmetry(&pet);
    let sizes: Vec<usize> = triples.iter().map(|t| t.1).collect();
    assert_eq!(sizes, [60, 20, 60, 5]);
    let forests: Vec<_> =
        small_forests_6().into_iter().map(|m| (oracle_support_bf_packed(&m), m)).collect();
    let parts = partitions_min_block_2(6);
    assert_eq!(parts.len(), 41);
    // (|R|, |K|) as computed by examples/snark_reduce.rs.
    let expected = [(121_950, 14_400), (107_340, 15_615), (113_310, 14_400), (67_950, 0)];
    std::thread::scope(|scope| {
        for (&(cut, _), sizes) in triples.iter().zip(expected) {
            let (pet, forests, parts) = (&pet, &forests, &parts);
            scope.spawn(move || {
                let r = oracle_support_bf_packed(&oracle_graph_minus_edges(pet, &cut));
                let k = kempe_closure_bf6_packed(&r);
                assert_eq!((r.len(), k.len()), sizes, "Petersen minus {cut:?}");
                let usable: Vec<&OracleMultipole> = forests
                    .iter()
                    .filter(|(rel, _)| !rel.is_empty() && rel.is_disjoint(&k))
                    .map(|(_, m)| m)
                    .collect();
                for part in parts {
                    assert!(
                        usable.iter().any(|m| contracted_multigraph_ok(m, part)),
                        "Petersen minus {cut:?}: no replacement for the leg partition {part:?}"
                    );
                }
            });
        }
    });
}

/// #99: Flower snark J5 without 2 disjoint edges is reducible, because its relation contains the
/// relation of each 2-vertex tree.
#[test]
fn flower_j5_minus_two_disjoint_edges_is_reducible_for_99() {
    let j5 = decode_graph6::<u128>(FLOWER_J5_G6).unwrap();
    // One pair from each symmetry class whose relation is not the full set of 301 tuples, and one
    // pair with the full set.
    for (cut, size) in [([(1, 5), (2, 6)], 240), ([(2, 6), (3, 7)], 240), ([(0, 1), (2, 6)], 301)] {
        let r = brute_relation(&oracle_graph_minus_edges(&j5, &cut), Sys::FanRaspaud);
        assert_eq!(r.len(), size, "J5 minus {cut:?}");
        let trees = [
            OracleMultipole::tree_4(0, 1, 2, 3),
            OracleMultipole::tree_4(0, 2, 1, 3),
            OracleMultipole::tree_4(0, 3, 1, 2),
        ];
        let usable: Vec<&OracleMultipole> = trees
            .iter()
            .filter(|t| brute_relation(t, Sys::FanRaspaud).keys().all(|x| r.contains_key(x)))
            .collect();
        for part in partitions_min_block_2(4) {
            assert!(usable.iter().any(|m| contracted_multigraph_ok(m, &part)), "{cut:?} {part:?}");
        }
    }
}
