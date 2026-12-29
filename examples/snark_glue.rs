//! Command line tool for multipole pieces: piece generation, a check that it finds W34 again,
//! witness verification, and order-40 #57 search by gluing cubic multipoles.
//!
//! IMPORTANT: Gluing along 4-cuts cannot reach cyclically 5-edge-connected graphs.
//! Any search run via 4-cut gluing only explores cyclically 4-edge-connected (or lower)
//! graphs. This disclaimer is repeated in `--help` and every summary/output.
//!
//! Exact multipole boundary-relation evaluation (`#57`, `#99`, `#98`) is wired to
//! `findagraph::cat::multipole`.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use findagraph::builders::Rng;
use findagraph::cat::multipole::{
    self, close_multipole, decode_tuple, BergeFulkerson, Edge as MpEdge, FanRaspaud, FourCover,
    LabelSystem, Multipole, Relation,
};
use findagraph::cospectral::are_isomorphic;
use findagraph::graph::BitGraph;
use findagraph::graph6::{decode_graph6, encode_graph6};
use findagraph::snark::{chromatic_index, is_bridgeless};

const DISCLAIMER: &str =
    "NOTE: Gluing along 4-cuts cannot reach cyclically 5-edge-connected graphs.";

const PETERSEN_G6: &str = "IheA@GUAo";
const FLOWER_J5_G6: &str = "Ss@HOo?@GD?K???C_@O?K??@?@G_@P??o";
const W34_G6: &str =
    "agAQpW?_GP???@?C_@????@G?Ao?Ao????C@??CO??????@???H???C????????Q???@W???Ao????@???OCO???a?G?O?_";

const DIST_CAP: u8 = 5;
const MAX_CHECKPOINT_INTERVAL_SECS: u64 = 600;
const DEFAULT_THREADS: usize = 4;
const MAX_SEARCH_THREADS: usize = 4;
const DEFAULT_OUT_DIR: &str = "research/snark-cluster/search";

// ---------------------------------------------------------------------------
// Graph checks & exact cyclic 4-edge-connectivity
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct WitnessReport {
    graph6: String,
    order: usize,
    edges: usize,
    is_simple: bool,
    is_cubic: bool,
    is_connected: bool,
    is_bridgeless: bool,
    girth: Option<usize>,
    girth_ge_5: bool,
    cyclic_cut_le_3: Option<Vec<(usize, usize)>>,
    cyclically_4_edge_connected: bool,
    chi_prime: usize,
    is_snark: bool,
    count_57: Option<String>,
    count_99: Option<String>,
    count_98: Option<String>,
}

impl WitnessReport {
    fn passes_structural_gates(&self) -> bool {
        self.is_simple
            && self.is_cubic
            && self.is_connected
            && self.is_bridgeless
            && self.girth_ge_5
            && self.cyclically_4_edge_connected
            && self.chi_prime == 4
    }

    fn format_text(&self) -> String {
        let mut s = String::new();
        s.push_str(&format!("{DISCLAIMER}\n"));
        s.push_str(&format!("graph6: {}\n", self.graph6));
        s.push_str(&format!(
            "order={}, edges={}, simple={}, cubic={}, connected={}, bridgeless={}\n",
            self.order,
            self.edges,
            self.is_simple,
            self.is_cubic,
            self.is_connected,
            self.is_bridgeless
        ));
        s.push_str(&format!(
            "girth={:?}, girth>=5={}, cyclically_4_edge_connected={}",
            self.girth, self.girth_ge_5, self.cyclically_4_edge_connected
        ));
        if let Some(ref cut) = self.cyclic_cut_le_3 {
            s.push_str(&format!(" (found cyclic cut: {:?})", cut));
        }
        s.push('\n');
        s.push_str(&format!(
            "chi_prime={}, structural_snark_pass={}\n",
            self.chi_prime,
            self.passes_structural_gates()
        ));
        s.push_str(&format!(
            "exact_counts: #57={}, #99={}, #98={}\n",
            self.count_57.as_deref().unwrap_or("SKIPPED"),
            self.count_99.as_deref().unwrap_or("SKIPPED"),
            self.count_98.as_deref().unwrap_or("SKIPPED"),
        ));
        s
    }
}

fn is_cubic(g: &BitGraph) -> bool {
    let n = g.n();
    n >= 4 && n % 2 == 0 && (0..n).all(|u| g.degree(u) == 3) && g.m() == 3 * n / 2
}

/// Checks whether a subgraph induced by `mask` contains at least one cycle.
/// A simple graph component (or union of components) contains a cycle iff
/// `|E(G[S])| >= |S| - c(S) + 1`, or even simpler: run a fast DFS looking for a back-edge.
fn induced_has_cycle(g: &BitGraph, mask: u128) -> bool {
    if mask.count_ones() < 3 {
        return false;
    }
    let mut visited = 0u128;
    let mut todo = mask;
    let mut stack = Vec::with_capacity(mask.count_ones() as usize);
    while todo != 0 {
        let start = todo.trailing_zeros() as usize;
        visited |= 1u128 << start;
        todo &= !(1u128 << start);
        stack.push((start, usize::MAX));
        while let Some((u, p)) = stack.pop() {
            let mut nbrs = g.row(u) & mask;
            while nbrs != 0 {
                let v = nbrs.trailing_zeros() as usize;
                nbrs &= nbrs - 1;
                if v == p {
                    continue;
                }
                let bit = 1u128 << v;
                if (visited & bit) != 0 {
                    return true;
                }
                visited |= bit;
                todo &= !bit;
                stack.push((v, u));
            }
        }
    }
    false
}

/// Iterative Tarjan bridge finder on `g` ignoring a small set of forbidden edges.
/// Returns `(visited_count, bridges_with_subtree_mask)`.
fn find_bridges_excluding(
    g: &BitGraph,
    excluded: &[(usize, usize)],
) -> (usize, Vec<((usize, usize), u128)>) {
    let n = g.n();
    if n == 0 {
        return (0, Vec::new());
    }
    let mut adj = vec![0u128; n];
    for u in 0..n {
        adj[u] = g.row(u);
    }
    for &(u, v) in excluded {
        adj[u] &= !(1u128 << v);
        adj[v] &= !(1u128 << u);
    }

    let mut disc = vec![0u32; n];
    let mut low = vec![0u32; n];
    let mut parent = vec![usize::MAX; n];
    let mut sub_mask = vec![0u128; n];
    let mut iter = adj.clone();
    let mut stack = Vec::with_capacity(n);
    let mut bridges = Vec::new();
    let mut timer = 1u32;

    disc[0] = timer;
    low[0] = timer;
    timer += 1;
    sub_mask[0] = 1u128;
    stack.push(0usize);

    while let Some(&u) = stack.last() {
        if iter[u] != 0 {
            let v = iter[u].trailing_zeros() as usize;
            iter[u] &= iter[u] - 1;
            if v == parent[u] {
                continue;
            }
            if disc[v] == 0 {
                parent[v] = u;
                disc[v] = timer;
                low[v] = timer;
                timer += 1;
                sub_mask[v] = 1u128 << v;
                stack.push(v);
            } else if disc[v] < low[u] {
                low[u] = disc[v];
            }
        } else {
            stack.pop();
            let p = parent[u];
            if p != usize::MAX {
                sub_mask[p] |= sub_mask[u];
                if low[u] > disc[p] {
                    let e = if p < u { (p, u) } else { (u, p) };
                    bridges.push((e, sub_mask[u]));
                }
                if low[u] < low[p] {
                    low[p] = low[u];
                }
            }
        }
    }

    ((timer - 1) as usize, bridges)
}

/// Checks if `g` has an edge cut of size <= 3 with cycles on both sides.
/// Returns `Some(cut_edges)` if a cyclic cut of size <= 3 exists, `None` otherwise.
/// Requires `g.n() <= 128`.
fn find_cyclic_edge_cut_le_3(g: &BitGraph) -> Option<Vec<(usize, usize)>> {
    let n = g.n();
    if n < 6 {
        return None;
    }
    let all = if n == 128 {
        u128::MAX
    } else {
        (1u128 << n) - 1
    };

    // Size 1 cuts (bridges)
    let (vis0, bridges0) = find_bridges_excluding(g, &[]);
    if vis0 < n {
        // Already disconnected: check if two components have cycles (report empty cut).
        let mut comp = 0u128;
        let mut stack = vec![0usize];
        comp |= 1u128;
        while let Some(u) = stack.pop() {
            let mut m = g.row(u) & !comp;
            while m != 0 {
                let v = m.trailing_zeros() as usize;
                m &= m - 1;
                comp |= 1u128 << v;
                stack.push(v);
            }
        }
        if induced_has_cycle(g, comp) && induced_has_cycle(g, all & !comp) {
            return Some(Vec::new());
        }
        return None;
    }
    for (e, side_a) in bridges0 {
        let side_b = all & !side_a;
        if induced_has_cycle(g, side_a) && induced_has_cycle(g, side_b) {
            return Some(vec![e]);
        }
    }

    let edges = g.edge_list();
    let m = edges.len();

    // Size 2 cuts: remove e1, find bridges e2
    for i in 0..m {
        let e1 = edges[i];
        let (vis1, bridges1) = find_bridges_excluding(g, &[e1]);
        if vis1 < n {
            continue;
        }
        for (e2, side_a) in bridges1 {
            let side_b = all & !side_a;
            if induced_has_cycle(g, side_a) && induced_has_cycle(g, side_b) {
                return Some(vec![e1, e2]);
            }
        }
    }

    // Size 3 cuts: remove e1, e2, find bridges e3
    for i in 0..m {
        let e1 = edges[i];
        for j in (i + 1)..m {
            let e2 = edges[j];
            let (vis2, bridges2) = find_bridges_excluding(g, &[e1, e2]);
            if vis2 < n {
                continue;
            }
            for (e3, side_a) in bridges2 {
                // Fast skip for trivial cuts isolating a single vertex.
                let ca = side_a.count_ones() as usize;
                if ca < 3 || n - ca < 3 {
                    continue;
                }
                let side_b = all & !side_a;
                if induced_has_cycle(g, side_a) && induced_has_cycle(g, side_b) {
                    return Some(vec![e1, e2, e3]);
                }
            }
        }
    }

    None
}

fn is_cyclically_4_edge_connected(g: &BitGraph) -> bool {
    g.is_connected() && is_bridgeless(g) && find_cyclic_edge_cut_le_3(g).is_none()
}

/// Finds non-trivial cyclic 4-edge-cuts (returning `(side_a_mask, cut_edges)`).
/// Stops after `limit` cuts to stay fast.
fn find_cyclic_4_cuts(g: &BitGraph, limit: usize) -> Vec<(u128, Vec<(usize, usize)>)> {
    let n = g.n();
    let all = if n == 128 {
        u128::MAX
    } else {
        (1u128 << n) - 1
    };
    let edges = g.edge_list();
    let m = edges.len();
    let mut seen_masks = BTreeSet::new();
    let mut out = Vec::new();

    'outer: for i in 0..m {
        let e1 = edges[i];
        for j in (i + 1)..m {
            let e2 = edges[j];
            for k in (j + 1)..m {
                let e3 = edges[k];
                let (vis, bridges) = find_bridges_excluding(g, &[e1, e2, e3]);
                if vis < n {
                    continue;
                }
                for (e4, side_a) in bridges {
                    let ca = side_a.count_ones() as usize;
                    if ca < 5 || n - ca < 5 {
                        continue;
                    }
                    let side_b = all & !side_a;
                    let canon = side_a.min(side_b);
                    if seen_masks.contains(&canon) {
                        continue;
                    }
                    if induced_has_cycle(g, side_a) && induced_has_cycle(g, side_b) {
                        seen_masks.insert(canon);
                        let mut cut = vec![e1, e2, e3, e4];
                        cut.sort_unstable();
                        out.push((side_a, cut));
                        if out.len() >= limit {
                            break 'outer;
                        }
                    }
                }
            }
        }
    }
    out
}

fn verify_graph(g: &BitGraph) -> WitnessReport {
    let n = g.n();
    let edges = g.m();
    let cubic = is_cubic(g);
    let connected = g.is_connected();
    let bridgeless = connected && is_bridgeless(g);
    let girth = g.girth();
    let girth_ge_5 = girth.is_some_and(|gv| gv >= 5);
    let cyclic_cut_le_3 = if cubic && connected {
        find_cyclic_edge_cut_le_3(g)
    } else {
        None
    };
    let c4ec = cubic && connected && bridgeless && cyclic_cut_le_3.is_none();
    let chi_prime = if cubic && connected && bridgeless {
        chromatic_index(g)
    } else {
        0
    };
    let is_snark = cubic && connected && bridgeless && girth_ge_5 && c4ec && chi_prime == 4;

    WitnessReport {
        graph6: encode_graph6(g),
        order: n,
        edges,
        is_simple: true, // BitGraph forbids loops and parallel edges.
        is_cubic: cubic,
        is_connected: connected,
        is_bridgeless: bridgeless,
        girth,
        girth_ge_5,
        cyclic_cut_le_3,
        cyclically_4_edge_connected: c4ec,
        chi_prime,
        is_snark,
        count_57: None,
        count_99: None,
        count_98: None,
    }
}

/// Fast pairwise BFS distances capped at `cap` (`cap` means `>= cap` or unreachable).
fn capped_distances(g: &BitGraph, sources: &[usize], cap: u8) -> Vec<Vec<u8>> {
    let k = sources.len();
    let n = g.n();
    let mut out = vec![vec![cap; k]; k];
    let mut dist = vec![u8::MAX; n];
    let mut queue = Vec::with_capacity(n);

    for (si, &s) in sources.iter().enumerate() {
        dist.fill(u8::MAX);
        queue.clear();
        dist[s] = 0;
        queue.push(s);
        let mut head = 0usize;
        while head < queue.len() {
            let u = queue[head];
            head += 1;
            let d = dist[u];
            if d >= cap {
                continue;
            }
            let mut nbrs = g.row(u);
            while nbrs != 0 {
                let v = nbrs.trailing_zeros() as usize;
                nbrs &= nbrs - 1;
                if dist[v] == u8::MAX {
                    dist[v] = d + 1;
                    queue.push(v);
                }
            }
        }
        for (sj, &t) in sources.iter().enumerate() {
            let d = dist[t];
            out[si][sj] = if d == u8::MAX { cap } else { d.min(cap) };
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Known snark & base graph constructors
// ---------------------------------------------------------------------------

fn petersen() -> BitGraph {
    decode_graph6::<u128>(PETERSEN_G6).expect("valid Petersen graph6")
}

fn flower_snark(odd_k: usize) -> BitGraph {
    assert!(odd_k >= 3 && odd_k % 2 == 1, "flower snark needs odd k >= 3");
    let mut g = BitGraph::empty(4 * odd_k);
    // Vertex layout: a=0..k, b=k..2k, c=2k..3k, d=3k..4k
    for i in 0..odd_k {
        let a = i;
        let b = odd_k + i;
        let c = 2 * odd_k + i;
        let d = 3 * odd_k + i;
        let next = (i + 1) % odd_k;
        g.add_edge(b, a);
        g.add_edge(b, c);
        g.add_edge(b, d);
        g.add_edge(a, next);
        if i + 1 < odd_k {
            g.add_edge(c, 2 * odd_k + next);
            g.add_edge(d, 3 * odd_k + next);
        } else {
            g.add_edge(c, 3 * odd_k);
            g.add_edge(d, 2 * odd_k);
        }
    }
    g
}

fn k33() -> BitGraph {
    let mut g = BitGraph::empty(6);
    for u in 0..3 {
        for v in 3..6 {
            g.add_edge(u, v);
        }
    }
    g
}

/// Heawood graph (14 vertices, cubic, bipartite, girth 6).
fn heawood() -> BitGraph {
    let mut g = BitGraph::empty(14);
    for i in 0..14 {
        g.add_edge(i, (i + 1) % 14);
        if i % 2 == 0 {
            g.add_edge(i, (i + 5) % 14);
        }
    }
    g
}

fn w34() -> BitGraph {
    decode_graph6::<u128>(W34_G6).expect("valid W34 graph6")
}

/// Isaacs dot product of cubic graphs `g` (removing two non-adjacent edges `e1`, `e2`)
/// and `h` (removing adjacent vertices `x`, `y`).
fn dot_product(
    g: &BitGraph,
    e1: (usize, usize),
    e2: (usize, usize),
    h: &BitGraph,
    x: usize,
    y: usize,
) -> Result<BitGraph, String> {
    let (a, b) = e1;
    let (c, d) = e2;
    if !g.has_edge(a, b) || !g.has_edge(c, d) {
        return Err("dot_product: missing edge in g".into());
    }
    if a == c || a == d || b == c || b == d {
        return Err("dot_product: edges e1, e2 must be disjoint".into());
    }
    if !h.has_edge(x, y) {
        return Err("dot_product: x, y must be adjacent in h".into());
    }
    let mut xn = Vec::new();
    let mut yn = Vec::new();
    for u in 0..h.n() {
        if u != y && h.has_edge(x, u) {
            xn.push(u);
        }
        if u != x && h.has_edge(y, u) {
            yn.push(u);
        }
    }
    if xn.len() != 2 || yn.len() != 2 {
        return Err("dot_product: h must be cubic at x, y".into());
    }

    let gn = g.n();
    let mut h_map = vec![usize::MAX; h.n()];
    let mut next_v = gn;
    for u in 0..h.n() {
        if u == x || u == y {
            continue;
        }
        h_map[u] = next_v;
        next_v += 1;
    }

    let mut out = BitGraph::empty(next_v);
    for (u, v) in g.edge_list() {
        if (u == a && v == b) || (u == b && v == a) || (u == c && v == d) || (u == d && v == c) {
            continue;
        }
        out.add_edge(u, v);
    }
    for (u, v) in h.edge_list() {
        if u == x || u == y || v == x || v == y {
            continue;
        }
        out.add_edge(h_map[u], h_map[v]);
    }
    out.add_edge(a, h_map[xn[0]]);
    out.add_edge(b, h_map[xn[1]]);
    out.add_edge(c, h_map[yn[0]]);
    out.add_edge(d, h_map[yn[1]]);
    Ok(out)
}

/// Generates Blanuša 1 and Blanuša 2 (order 18) via dot product of two Petersen graphs.
fn blanusa_snarks() -> (BitGraph, BitGraph) {
    let pet = petersen();
    let mut found = Vec::new();
    let edges = pet.edge_list();
    for i in 0..edges.len() {
        let e1 = edges[i];
        for j in (i + 1)..edges.len() {
            let e2 = edges[j];
            if e1.0 == e2.0 || e1.0 == e2.1 || e1.1 == e2.0 || e1.1 == e2.1 {
                continue;
            }
            if let Ok(cand) = dot_product(&pet, e1, e2, &pet, 0, 1) {
                let rep = verify_graph(&cand);
                if rep.is_snark {
                    // Distinguish B1 and B2 by number of 5-cycles (B1 has 12, B2 has 13)
                    // or by girth-5 edge/triangle/c5 spectrum: here use count of vertices in 5-cycles
                    // or simply compare c5 count.
                    let c5 = count_c5(&cand);
                    if !found.iter().any(|(_, fc5)| *fc5 == c5) {
                        found.push((cand, c5));
                    }
                    if found.len() == 2 {
                        break;
                    }
                }
            }
        }
        if found.len() == 2 {
            break;
        }
    }
    if found.len() < 2 {
        // Fallback: return first twice if second orbit wasn't distinct in c5
        let first = found[0].0.clone();
        return (first.clone(), first);
    }
    found.sort_by_key(|(_, c5)| *c5);
    (found[0].0.clone(), found[1].0.clone())
}

fn count_c5(g: &BitGraph) -> usize {
    let n = g.n();
    let mut count = 0usize;
    for a in 0..n {
        let mut mb = g.row(a);
        while mb != 0 {
            let b = mb.trailing_zeros() as usize;
            mb &= mb - 1;
            if b <= a {
                continue;
            }
            let mut mc = g.row(b) & !(1u128 << a);
            while mc != 0 {
                let c = mc.trailing_zeros() as usize;
                mc &= mc - 1;
                if c <= a {
                    continue;
                }
                let mut md = g.row(c) & !((1u128 << a) | (1u128 << b));
                while md != 0 {
                    let d = md.trailing_zeros() as usize;
                    md &= md - 1;
                    if d <= a {
                        continue;
                    }
                    let common =
                        g.row(d) & g.row(a) & !((1u128 << b) | (1u128 << c) | (1u128 << d));
                    count += common.count_ones() as usize;
                }
            }
        }
    }
    // Each 5-cycle is counted twice (once per orientation around minimum vertex a).
    count / 2
}

/// Builds a Loupekine-type snark of order `3 * (|V(base)| - 3) + 1` (for Petersen: 22).
/// Uses 3 copies of `base` minus a 3-vertex path `(u-v-w)` -> 5 legs per copy;
/// connects adjacent copies with 2 edges in a ring, and joins the 3 remaining middle legs
/// to a single center vertex.
fn loupekine_from_base(base: &BitGraph, u: usize, v: usize, w: usize, twist: bool) -> Result<BitGraph, String> {
    if !base.has_edge(u, v) || !base.has_edge(v, w) || u == w {
        return Err("loupekine_from_base: (u,v,w) must be a 3-vertex path".into());
    }
    let bn = base.n();
    let piece = make_piece_remove_vertices(base, &[u, v, w], "tmp", "tmp")?;
    if piece.legs.len() != 5 {
        return Err(format!("expected 5 legs after removing P3, got {}", piece.legs.len()));
    }
    // Separate legs: 2 from u, 1 from v, 2 from w.
    let leg_end_v = |idx: usize| -> usize {
        match piece.legs[idx] {
            LegEnd::Vertex(x) => x,
            LegEnd::Straight(_) => usize::MAX,
        }
    };
    let mut u_legs = Vec::new();
    let mut v_legs = Vec::new();
    let mut w_legs = Vec::new();
    for (li, &src_removed) in piece.leg_origin.iter().enumerate() {
        if src_removed == u {
            u_legs.push(leg_end_v(li));
        } else if src_removed == v {
            v_legs.push(leg_end_v(li));
        } else if src_removed == w {
            w_legs.push(leg_end_v(li));
        }
    }
    if u_legs.len() != 2 || v_legs.len() != 1 || w_legs.len() != 2 {
        return Err("unexpected leg counts from P3 removal".into());
    }

    let pn = bn - 3;
    let total_n = 3 * pn + 1;
    let center = 3 * pn;
    let mut g = BitGraph::empty(total_n);

    for copy in 0..3 {
        let off = copy * pn;
        for &(a, b) in &piece.internal_edges {
            g.add_edge(off + a, off + b);
        }
        g.add_edge(center, off + v_legs[0]);
    }
    for copy in 0..3 {
        let a_off = copy * pn;
        let b_off = ((copy + 1) % 3) * pn;
        let (b0, b1) = if twist && copy == 2 {
            (u_legs[1], u_legs[0])
        } else {
            (u_legs[0], u_legs[1])
        };
        g.add_edge(a_off + w_legs[0], b_off + b0);
        g.add_edge(a_off + w_legs[1], b_off + b1);
    }
    Ok(g)
}

fn loupekine_snarks() -> Vec<(String, BitGraph)> {
    let pet = petersen();
    let mut out = Vec::new();
    for twist in [false, true] {
        if let Ok(g) = loupekine_from_base(&pet, 0, 1, 2, twist) {
            if verify_graph(&g).is_snark {
                let name = if twist { "Loupekine-twist" } else { "Loupekine-plain" };
                out.push((name.to_string(), g));
            }
        }
    }
    out
}

/// Builds the Tietze graph (12 vertices, snark with one triangle -> girth 3).
fn tietze() -> BitGraph {
    // Petersen with one vertex expanded to a triangle.
    let pet = petersen();
    let mut t = BitGraph::empty(12);
    let nbrs: Vec<usize> = (0..10).filter(|&v| pet.has_edge(0, v)).collect();
    for (u, v) in pet.edge_list() {
        if u == 0 || v == 0 {
            continue;
        }
        t.add_edge(u - 1, v - 1);
    }
    // Triangle on 9, 10, 11
    t.add_edge(9, 10);
    t.add_edge(10, 11);
    t.add_edge(11, 9);
    t.add_edge(9, nbrs[0] - 1);
    t.add_edge(10, nbrs[1] - 1);
    t.add_edge(11, nbrs[2] - 1);
    t
}

/// Builds W34 from its exact piece recipe:
/// 3 copies of (Petersen - adj pair, 8v) joined to (K3,3 - P3, 3v) in a ring,
/// plus 1 center vertex joined to the 3 leftover legs.
fn build_w34_from_pieces() -> Result<BitGraph, String> {
    build_w34_like(&k33(), 0, 3, 1)
}

/// Builds the order-42 graph by replacing ONE K3,3 - P3 with Heawood - P3.
fn build_order42_from_pieces() -> Result<BitGraph, String> {
    let pet = petersen();
    let k = k33();
    let hw = heawood();
    let p_piece = make_piece_remove_vertices(&pet, &[0, 1], "pet-adj", "petersen")?;
    let k_piece = make_piece_remove_vertices(&k, &[0, 3, 1], "k33-p3", "k33")?;
    let h_piece = make_piece_remove_vertices(&hw, &[0, 1, 2], "heawood-p3", "heawood")?;
    assemble_ring_3(&p_piece, &[&h_piece, &k_piece, &k_piece])
}

fn build_w34_like(bridge_graph: &BitGraph, u: usize, v: usize, w: usize) -> Result<BitGraph, String> {
    let pet = petersen();
    let p_piece = make_piece_remove_vertices(&pet, &[0, 1], "pet-adj", "petersen")?;
    let b_piece = make_piece_remove_vertices(bridge_graph, &[u, v, w], "bridge-p3", "bridge")?;
    assemble_ring_3(&p_piece, &[&b_piece, &b_piece, &b_piece])
}

fn assemble_ring_3(p_piece: &Piece, bridges: &[&Piece; 3]) -> Result<BitGraph, String> {
    if p_piece.legs.len() != 4 {
        return Err("assemble_ring_3: p_piece must be a 4-pole".into());
    }
    let leg_v = |p: &Piece, idx: usize| -> Result<usize, String> {
        match p.legs[idx] {
            LegEnd::Vertex(v) => Ok(v),
            LegEnd::Straight(_) => Err("unexpected straight edge in ring piece".into()),
        }
    };

    // Group the 4 legs of p_piece by which deleted vertex (0 or 1) they came from.
    let mut p_left = Vec::new();
    let mut p_right = Vec::new();
    for (i, &orig) in p_piece.leg_origin.iter().enumerate() {
        if orig == 0 {
            p_left.push(leg_v(p_piece, i)?);
        } else {
            p_right.push(leg_v(p_piece, i)?);
        }
    }
    if p_left.len() != 2 || p_right.len() != 2 {
        return Err("expected 2+2 leg split on Petersen - adj pair".into());
    }

    let mut total_n = 1usize; // center vertex at index 0
    let mut p_off = [0usize; 3];
    let mut b_off = [0usize; 3];
    for i in 0..3 {
        p_off[i] = total_n;
        total_n += p_piece.num_vertices;
        b_off[i] = total_n;
        total_n += bridges[i].num_vertices;
    }

    let mut g = BitGraph::empty(total_n);
    for i in 0..3 {
        for &(a, b) in &p_piece.internal_edges {
            g.add_edge(p_off[i] + a, p_off[i] + b);
        }
        let br = bridges[i];
        if br.legs.len() != 5 {
            return Err("assemble_ring_3: bridge piece must be a 5-pole".into());
        }
        for &(a, b) in &br.internal_edges {
            g.add_edge(b_off[i] + a, b_off[i] + b);
        }

        // Group bridge legs by degree-of-removal (the middle vertex has 1 leg, endpoints have 2 each).
        let mut by_orig: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (li, &orig) in br.leg_origin.iter().enumerate() {
            by_orig.entry(orig).or_default().push(leg_v(br, li)?);
        }
        let mut sides: Vec<Vec<usize>> = Vec::new();
        let mut mid = Vec::new();
        for (_, vs) in by_orig {
            if vs.len() == 1 {
                mid = vs;
            } else if vs.len() == 2 {
                sides.push(vs);
            }
        }
        if sides.len() != 2 || mid.len() != 1 {
            return Err("assemble_ring_3: unexpected bridge leg grouping".into());
        }

        // Join p[i].right to br[i].sides[0]
        g.add_edge(p_off[i] + p_right[0], b_off[i] + sides[0][0]);
        g.add_edge(p_off[i] + p_right[1], b_off[i] + sides[0][1]);
        // Join br[i].sides[1] to p[(i+1)%3].left
        let next_i = (i + 1) % 3;
        g.add_edge(b_off[i] + sides[1][0], p_off[next_i] + p_left[0]);
        g.add_edge(b_off[i] + sides[1][1], p_off[next_i] + p_left[1]);
        // Join leftover middle leg to center vertex 0.
        g.add_edge(0, b_off[i] + mid[0]);
    }
    Ok(g)
}

// ---------------------------------------------------------------------------
// Multipole pieces, gluing, cache keys, and relation canonicalization helpers
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum LegEnd {
    Vertex(usize),
    #[allow(dead_code)]
    Straight(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Piece {
    name: String,
    source: String,
    num_vertices: usize,
    internal_edges: Vec<(usize, usize)>,
    legs: Vec<LegEnd>,
    /// Optional metadata: which vertex in the source graph this leg went to.
    leg_origin: Vec<usize>,
    /// Pairwise leg distances in internal graph, capped at DIST_CAP.
    leg_dists: Vec<Vec<u8>>,
}

impl Piece {
    fn k(&self) -> usize {
        self.legs.len()
    }

    fn has_straight_edge(&self) -> bool {
        self.legs.iter().any(|l| matches!(l, LegEnd::Straight(_)))
    }

    fn parity_ok(&self) -> bool {
        (self.num_vertices % 2) == (self.k() % 2)
    }

    fn compute_leg_dists(num_vertices: usize, internal_edges: &[(usize, usize)], legs: &[LegEnd]) -> Vec<Vec<u8>> {
        let mut g = BitGraph::empty(num_vertices);
        for &(u, v) in internal_edges {
            g.add_edge(u, v);
        }
        let mut sources = Vec::with_capacity(legs.len());
        let mut is_straight = vec![false; legs.len()];
        for (i, &le) in legs.iter().enumerate() {
            match le {
                LegEnd::Vertex(v) => sources.push(v),
                LegEnd::Straight(_) => {
                    sources.push(0);
                    is_straight[i] = true;
                }
            }
        }
        let mut dists = if num_vertices == 0 {
            vec![vec![DIST_CAP; legs.len()]; legs.len()]
        } else {
            capped_distances(&g, &sources, DIST_CAP)
        };
        for i in 0..legs.len() {
            if is_straight[i] {
                for j in 0..legs.len() {
                    dists[i][j] = DIST_CAP;
                    dists[j][i] = DIST_CAP;
                }
                dists[i][i] = 0;
            }
        }
        dists
    }

    fn flat_dists(&self) -> Vec<u8> {
        let k = self.k();
        let mut out = Vec::with_capacity(k * (k.saturating_sub(1)) / 2);
        for i in 0..k {
            for j in (i + 1)..k {
                out.push(self.leg_dists[i][j]);
            }
        }
        out
    }

    fn internal_girth(&self) -> Option<usize> {
        if self.num_vertices == 0 {
            return None;
        }
        let mut g = BitGraph::empty(self.num_vertices);
        for &(u, v) in &self.internal_edges {
            g.add_edge(u, v);
        }
        g.girth()
    }
}

fn make_piece_remove_vertices(
    g: &BitGraph,
    removed: &[usize],
    name: &str,
    source: &str,
) -> Result<Piece, String> {
    let n = g.n();
    let mut is_rem = vec![false; n];
    for &r in removed {
        if r >= n {
            return Err(format!("removed vertex {r} out of range for n={n}"));
        }
        is_rem[r] = true;
    }
    let mut map = vec![usize::MAX; n];
    let mut new_n = 0usize;
    for u in 0..n {
        if !is_rem[u] {
            map[u] = new_n;
            new_n += 1;
        }
    }
    let mut internal_edges = Vec::new();
    let mut legs = Vec::new();
    let mut leg_origin = Vec::new();
    for (u, v) in g.edge_list() {
        match (is_rem[u], is_rem[v]) {
            (false, false) => {
                let a = map[u];
                let b = map[v];
                internal_edges.push(if a < b { (a, b) } else { (b, a) });
            }
            (false, true) => {
                legs.push(LegEnd::Vertex(map[u]));
                leg_origin.push(v);
            }
            (true, false) => {
                legs.push(LegEnd::Vertex(map[v]));
                leg_origin.push(u);
            }
            (true, true) => {}
        }
    }
    internal_edges.sort_unstable();
    let leg_dists = Piece::compute_leg_dists(new_n, &internal_edges, &legs);
    Ok(Piece {
        name: name.to_string(),
        source: source.to_string(),
        num_vertices: new_n,
        internal_edges,
        legs,
        leg_origin,
        leg_dists,
    })
}

fn make_piece_remove_edges(
    g: &BitGraph,
    removed_edges: &[(usize, usize)],
    name: &str,
    source: &str,
) -> Result<Piece, String> {
    let mut rem_set = BTreeSet::new();
    for &(u, v) in removed_edges {
        let e = if u < v { (u, v) } else { (v, u) };
        if !g.has_edge(e.0, e.1) {
            return Err(format!("edge {:?} not in graph", e));
        }
        rem_set.insert(e);
    }
    let mut internal_edges = Vec::new();
    let mut legs = Vec::new();
    let mut leg_origin = Vec::new();
    for (u, v) in g.edge_list() {
        if rem_set.contains(&(u, v)) {
            legs.push(LegEnd::Vertex(u));
            leg_origin.push(v);
            legs.push(LegEnd::Vertex(v));
            leg_origin.push(u);
        } else {
            internal_edges.push((u, v));
        }
    }
    let leg_dists = Piece::compute_leg_dists(g.n(), &internal_edges, &legs);
    Ok(Piece {
        name: name.to_string(),
        source: source.to_string(),
        num_vertices: g.n(),
        internal_edges,
        legs,
        leg_origin,
        leg_dists,
    })
}

/// Cuts a graph along a vertex subset `side_mask` into a multipole piece.
fn make_piece_from_cut(g: &BitGraph, side_mask: u128, name: &str, source: &str) -> Piece {
    let n = g.n();
    let mut map = vec![usize::MAX; n];
    let mut new_n = 0usize;
    for u in 0..n {
        if (side_mask & (1u128 << u)) != 0 {
            map[u] = new_n;
            new_n += 1;
        }
    }
    let mut internal_edges = Vec::new();
    let mut legs = Vec::new();
    let mut leg_origin = Vec::new();
    for (u, v) in g.edge_list() {
        let iu = (side_mask & (1u128 << u)) != 0;
        let iv = (side_mask & (1u128 << v)) != 0;
        match (iu, iv) {
            (true, true) => {
                let a = map[u];
                let b = map[v];
                internal_edges.push(if a < b { (a, b) } else { (b, a) });
            }
            (true, false) => {
                legs.push(LegEnd::Vertex(map[u]));
                leg_origin.push(v);
            }
            (false, true) => {
                legs.push(LegEnd::Vertex(map[v]));
                leg_origin.push(u);
            }
            (false, false) => {}
        }
    }
    internal_edges.sort_unstable();
    let leg_dists = Piece::compute_leg_dists(new_n, &internal_edges, &legs);
    Piece {
        name: name.to_string(),
        source: source.to_string(),
        num_vertices: new_n,
        internal_edges,
        legs,
        leg_origin,
        leg_dists,
    }
}

/// Quick necessary condition on pairwise leg distances for gluing two simple pieces
/// to yield girth >= 5: `d_A(i, j) + d_B(perm[i], perm[j]) >= 3` for all `i < j`.
fn leg_distances_allow_girth5(a: &Piece, b: &Piece, perm: &[usize]) -> bool {
    let k = a.k();
    debug_assert_eq!(k, b.k());
    debug_assert_eq!(k, perm.len());
    for i in 0..k {
        for j in (i + 1)..k {
            if a.leg_dists[i][j].saturating_add(b.leg_dists[perm[i]][perm[j]]) < 3 {
                return false;
            }
        }
    }
    true
}

/// Glues two vertex-only pieces `a` and `b` via leg bijection `perm` (`a.legs[i]` <-> `b.legs[perm[i]]`).
/// Returns `None` if a loop or parallel edge would be created, or if `a.n + b.n > 128`.
fn glue_pieces(a: &Piece, b: &Piece, perm: &[usize]) -> Option<BitGraph> {
    let k = a.k();
    if k != b.k() || k != perm.len() {
        return None;
    }
    if a.has_straight_edge() || b.has_straight_edge() {
        return None;
    }
    let total_n = a.num_vertices + b.num_vertices;
    if total_n > 128 {
        return None;
    }
    let mut g = BitGraph::empty(total_n);
    for &(u, v) in &a.internal_edges {
        if !g.add_edge(u, v) {
            return None;
        }
    }
    let off = a.num_vertices;
    for &(u, v) in &b.internal_edges {
        if !g.add_edge(off + u, off + v) {
            return None;
        }
    }
    for i in 0..k {
        let LegEnd::Vertex(ua) = a.legs[i] else {
            return None;
        };
        let LegEnd::Vertex(ub) = b.legs[perm[i]] else {
            return None;
        };
        if !g.add_edge(ua, off + ub) {
            return None;
        }
    }
    Some(g)
}

// ---------------------------------------------------------------------------
// Canonical relation & cache key helpers
// ---------------------------------------------------------------------------

/// Cache key: `(order, canonical relation, pairwise leg distances capped at 5)`.
/// Relation alone is insufficient because girth after gluing depends on leg distances.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct PieceCacheKey {
    order: usize,
    num_legs: usize,
    /// Upper-triangle pairwise leg distances capped at `DIST_CAP`.
    leg_dists: Vec<u8>,
    /// Sorted packed canonical relation tuples (base `num_labels` encoding).
    canon_relation: Vec<u32>,
}

/// Pack a tuple of label indices in base `num_labels`.
fn pack_tuple(tuple: &[u8], num_labels: u32) -> u32 {
    let mut acc = 0u32;
    for &x in tuple {
        acc = acc * num_labels + x as u32;
    }
    acc
}

/// Unpack a base-`num_labels` tuple into `out` (length = `k`).
fn unpack_tuple(mut code: u32, num_labels: u32, out: &mut [u8]) {
    for slot in out.iter_mut().rev() {
        *slot = (code % num_labels) as u8;
        code /= num_labels;
    }
}

/// Enumerate all permutations of `0..k`.
fn all_permutations(k: usize) -> Vec<Vec<usize>> {
    let mut res = Vec::new();
    let mut cur: Vec<usize> = (0..k).collect();
    fn permute(cur: &mut [usize], start: usize, res: &mut Vec<Vec<usize>>) {
        if start == cur.len() {
            res.push(cur.to_vec());
            return;
        }
        for i in start..cur.len() {
            cur.swap(start, i);
            permute(cur, start + 1, res);
            cur.swap(start, i);
        }
    }
    permute(&mut cur, 0, &mut res);
    res
}

/// Computes the canonical `(leg_dists, relation)` pair over all leg permutations
/// (and optional label-symmetry permutations, if the caller provides non-symmetric relations).
/// Returns `(cache_key, best_leg_perm)` where `best_leg_perm[new_pos] = old_pos`.
fn canonicalize_piece_key(
    order: usize,
    num_legs: usize,
    leg_dists: &[Vec<u8>],
    sorted_tuples: &[u32],
    num_labels: u32,
) -> (PieceCacheKey, Vec<usize>) {
    let perms = all_permutations(num_legs);
    let mut best_dists: Option<Vec<u8>> = None;
    let mut best_rel: Option<Vec<u32>> = None;
    let mut best_perm: Vec<usize> = (0..num_legs).collect();
    let mut buf = vec![0u8; num_legs];
    let mut pbuf = vec![0u8; num_legs];
    let mut transformed = Vec::with_capacity(sorted_tuples.len());

    for perm in &perms {
        let mut flat = Vec::with_capacity(num_legs * (num_legs.saturating_sub(1)) / 2);
        for i in 0..num_legs {
            for j in (i + 1)..num_legs {
                flat.push(leg_dists[perm[i]][perm[j]]);
            }
        }
        if let Some(ref bd) = best_dists {
            if flat > *bd {
                continue;
            }
        }
        transformed.clear();
        for &code in sorted_tuples {
            unpack_tuple(code, num_labels, &mut buf);
            for i in 0..num_legs {
                pbuf[i] = buf[perm[i]];
            }
            transformed.push(pack_tuple(&pbuf, num_labels));
        }
        transformed.sort_unstable();
        let better = match (&best_dists, &best_rel) {
            (None, _) => true,
            (Some(bd), Some(br)) => flat < *bd || (flat == *bd && transformed < *br),
            _ => true,
        };
        if better {
            best_dists = Some(flat);
            best_rel = Some(transformed.clone());
            best_perm = perm.clone();
        }
    }

    (
        PieceCacheKey {
            order,
            num_legs,
            leg_dists: best_dists.unwrap_or_default(),
            canon_relation: best_rel.unwrap_or_default(),
        },
        best_perm,
    )
}

/// Checks if sorted slice `sub` is a subset of sorted slice `sup`.
fn sorted_is_subset(sub: &[u32], sup: &[u32]) -> bool {
    let mut i = 0usize;
    let mut j = 0usize;
    while i < sub.len() && j < sup.len() {
        if sub[i] == sup[j] {
            i += 1;
            j += 1;
        } else if sub[i] > sup[j] {
            j += 1;
        } else {
            return false;
        }
    }
    i == sub.len()
}

/// Returns `true` if piece `a` strictly dominates piece `b` for equal order and leg count:
/// `a`'s pairwise distances are all `>= b`'s (easier to keep girth >= 5) AND `R(a) ⊆ R(b)`
/// (harder to satisfy, so any partner incompatible with `b` is incompatible with `a`).
/// Callers must pass aligned leg orderings!
fn dominates_aligned(a: &PieceCacheKey, b: &PieceCacheKey) -> bool {
    if a.order != b.order || a.num_legs != b.num_legs {
        return false;
    }
    if a.leg_dists.len() != b.leg_dists.len() {
        return false;
    }
    let dists_ok = a.leg_dists.iter().zip(b.leg_dists.iter()).all(|(x, y)| x >= y);
    dists_ok && sorted_is_subset(&a.canon_relation, &b.canon_relation)
}

/// Check if two sorted relation slices are incompatible under a leg matching `perm`:
/// returns `true` iff there is NO tuple `t` in `rel_a` such that `perm(t)` is in `rel_b`.
/// (Since `dual` is identity for `#57`, `#98`, `#99`.)
fn relations_incompatible(
    rel_a: &[u32],
    rel_b: &[u32],
    perm: &[usize],
    num_legs: usize,
    num_labels: u32,
) -> bool {
    let mut buf = vec![0u8; num_legs];
    let mut pbuf = vec![0u8; num_legs];
    for &code in rel_a {
        unpack_tuple(code, num_labels, &mut buf);
        for i in 0..num_legs {
            pbuf[perm[i]] = buf[i];
        }
        let target = pack_tuple(&pbuf, num_labels);
        if rel_b.binary_search(&target).is_ok() {
            return false;
        }
    }
    true
}

fn piece_to_multipole(p: &Piece) -> Result<Multipole, String> {
    let mut edges = Vec::with_capacity(p.internal_edges.len() + p.legs.len());
    for &(u, v) in &p.internal_edges {
        edges.push(MpEdge::internal(u, v));
    }
    let mut seen_straight = BTreeSet::new();
    for (i, &le) in p.legs.iter().enumerate() {
        match le {
            LegEnd::Vertex(v) => edges.push(MpEdge::dangling(v, i)),
            LegEnd::Straight(j) => {
                let pair = (i.min(j), i.max(j));
                if seen_straight.insert(pair) {
                    edges.push(MpEdge::straight(pair.0, pair.1));
                }
            }
        }
    }
    Multipole::new(p.num_vertices, p.legs.len(), edges)
}

fn fill_exact_counts(g: &BitGraph, rep: &mut WitnessReport, include_98: bool) {
    if !rep.is_cubic || !rep.is_connected || !rep.is_bridgeless {
        return;
    }
    let Ok(mp) = Multipole::from_graph(g) else {
        return;
    };
    if let Ok(c57) = close_multipole(&mp, &FourCover) {
        rep.count_57 = Some(c57.to_string());
    }
    if let Ok(c99) = close_multipole(&mp, &FanRaspaud) {
        rep.count_99 = Some(c99.to_string());
    }
    if include_98 {
        match close_multipole(&mp, &BergeFulkerson) {
            Ok(c98) => rep.count_98 = Some(c98.to_string()),
            Err(e) => rep.count_98 = Some(format!("ERR({e})")),
        }
    }
}

fn permute_piece_legs(p: &Piece, perm: &[usize]) -> Piece {
    let k = p.k();
    let mut inv = vec![0usize; k];
    for (new_i, &old_i) in perm.iter().enumerate() {
        inv[old_i] = new_i;
    }
    let legs: Vec<LegEnd> = perm
        .iter()
        .map(|&old_i| match p.legs[old_i] {
            LegEnd::Vertex(v) => LegEnd::Vertex(v),
            LegEnd::Straight(j) => LegEnd::Straight(inv[j]),
        })
        .collect();
    let leg_origin: Vec<usize> = perm.iter().map(|&old_i| p.leg_origin[old_i]).collect();
    let mut leg_dists = vec![vec![0u8; k]; k];
    for i in 0..k {
        for j in 0..k {
            leg_dists[i][j] = p.leg_dists[perm[i]][perm[j]];
        }
    }
    Piece {
        name: p.name.clone(),
        source: p.source.clone(),
        num_vertices: p.num_vertices,
        internal_edges: p.internal_edges.clone(),
        legs,
        leg_origin,
        leg_dists,
    }
}

/// Convert a multipole `Relation` (little-endian base-L indices) into sorted big-endian u32 tuples
/// matching this file's `PieceCacheKey` helper.
fn relation_to_be_tuples(rel: &Relation) -> Vec<u32> {
    let k = rel.num_legs();
    let l = rel.num_labels();
    let mut buf = vec![0u8; k];
    let mut out = Vec::with_capacity(rel.len());
    for &idx in rel.indices() {
        decode_tuple(idx, k, l, &mut buf);
        out.push(pack_tuple(&buf, l as u32));
    }
    out.sort_unstable();
    out
}

/// Fast overlap count `|R(A) ∩ perm(R(B))|` using `sys.dual` and `b`'s dense bitset.
/// Stops early once `limit` matches are reached if `limit > 0` (`limit == 0` means full count).
fn relations_overlap_fast<S: LabelSystem>(
    rel_a: &Relation,
    rel_b_bits: &[u64],
    perm: &[usize],
    sys: &S,
    stop_at: usize,
) -> usize {
    let k = rel_a.num_legs();
    let l = sys.num_labels();
    let mut pow = [1u64; 8];
    for i in 1..k {
        pow[i] = pow[i - 1] * l as u64;
    }
    let mut buf = [0u8; 8];
    let mut hits = 0usize;
    for &idx in rel_a.indices() {
        decode_tuple(idx, k, l, &mut buf[..k]);
        let mut target = 0u64;
        for i in 0..k {
            let lbl = sys.dual(buf[i]) as u64;
            target += lbl * pow[perm[i]];
        }
        let w = (target >> 6) as usize;
        let bit = 1u64 << (target & 63);
        if (rel_b_bits[w] & bit) != 0 {
            hits += 1;
            if stop_at > 0 && hits >= stop_at {
                return hits;
            }
        }
    }
    hits
}

/// Fast incompatibility check between two `Relation`s under leg matching `perm`
/// (`a.legs[i]` <-> `b.legs[perm[i]]`), using `sys.dual` and `b`'s dense bitset.
fn relations_disjoint_fast<S: LabelSystem>(
    rel_a: &Relation,
    rel_b_bits: &[u64],
    perm: &[usize],
    sys: &S,
) -> bool {
    relations_overlap_fast(rel_a, rel_b_bits, perm, sys, 1) == 0
}

fn relation_to_bitset(rel: &Relation) -> Result<Vec<u64>, String> {
    let space = multipole::total_tuple_space(rel.num_legs(), rel.num_labels())
        .ok_or("tuple space overflow")? as usize;
    let mut bits = vec![0u64; (space + 63) / 64];
    for &idx in rel.indices() {
        let i = idx as usize;
        bits[i >> 6] |= 1u64 << (i & 63);
    }
    Ok(bits)
}

#[derive(Clone)]
struct CachedPiece {
    piece: Piece,
    key: PieceCacheKey,
    rel: Relation,
    bits: Vec<u64>,
}

const CACHE_DP_LIMIT: usize = 150_000;
const W34_CUT_DP_LIMIT: usize = 5_000_000;
/// Largest 5-pole kept in the static cache. A 5-pole of order 25 pairs with one of order 15.
const MAX_FIVE_POLE_ORDER: usize = 25;

fn build_cached_piece_with_limit(p: Piece, dp_limit: usize) -> Result<CachedPiece, String> {
    let mp = piece_to_multipole(&p)?;
    let raw_rel = multipole::relation_with_limit(&mp, &FourCover, false, dp_limit)?;
    let be_tuples = relation_to_be_tuples(&raw_rel);
    let (key, best_perm) =
        canonicalize_piece_key(p.num_vertices, p.k(), &p.leg_dists, &be_tuples, 10);
    let aligned_piece = permute_piece_legs(&p, &best_perm);
    let aligned_rel = multipole::permute_legs(&raw_rel, &best_perm)?;
    let bits = relation_to_bitset(&aligned_rel)?;
    Ok(CachedPiece {
        piece: aligned_piece,
        key,
        rel: aligned_rel,
        bits,
    })
}

fn build_cached_piece(p: Piece, dp_limit: usize) -> Result<CachedPiece, String> {
    let lim = if p.name.starts_with("W34-26v") {
        dp_limit.max(W34_CUT_DP_LIMIT)
    } else {
        dp_limit
    };
    build_cached_piece_with_limit(p, lim)
}

/// Deduplicates pieces by `(order, num_legs, leg_dists_capped_at_5, canon_relation)`
/// and discards dominated supersets within each `(order, num_legs)` bucket
/// (same order & leg count, `A.leg_dists >= B.leg_dists` pointwise, `R(A) ⊆ R(B)`).
fn build_piece_cache(pieces: Vec<Piece>, dp_limit: usize) -> Result<(Vec<CachedPiece>, usize, usize), String> {
    let mut seen = HashMap::<PieceCacheKey, usize>::new();
    let mut unique = Vec::new();
    let total = pieces.len();
    let mut skipped = 0usize;
    for (idx, p) in pieces.into_iter().enumerate() {
        let cp = match build_cached_piece(p, dp_limit) {
            Ok(c) => c,
            Err(_) => {
                skipped += 1;
                continue;
            }
        };
        if !seen.contains_key(&cp.key) {
            seen.insert(cp.key.clone(), unique.len());
            unique.push(cp);
        }
        if (idx + 1) % 50 == 0 || idx + 1 == total {
            eprintln!("[cache] processed {}/{total} (unique={}, skipped={skipped})", idx + 1, unique.len());
        }
    }
    let unique_count = unique.len();

    // Dominance pruning per (order, k) bucket: keep smaller relations first.
    let mut buckets: BTreeMap<(usize, usize), Vec<CachedPiece>> = BTreeMap::new();
    for cp in unique {
        buckets
            .entry((cp.key.order, cp.key.num_legs))
            .or_default()
            .push(cp);
    }

    let mut kept = Vec::new();
    for (_, mut bucket) in buckets {
        bucket.sort_by_key(|c| c.rel.len());
        let mut bucket_kept: Vec<CachedPiece> = Vec::new();
        for cand in bucket {
            let dominated = bucket_kept.iter().any(|k| {
                k.key.leg_dists.len() == cand.key.leg_dists.len()
                    && k.key
                        .leg_dists
                        .iter()
                        .zip(cand.key.leg_dists.iter())
                        .all(|(x, y)| x >= y)
                    && k.rel.is_subset_of(&cand.rel).unwrap_or(false)
            });
            if !dominated {
                bucket_kept.push(cand);
            }
        }
        kept.extend(bucket_kept);
    }
    let kept_count = kept.len();
    Ok((kept, unique_count, kept_count))
}

fn check_and_record_witness(
    g: &BitGraph,
    target_order: usize,
    out_dir: &Path,
    tag: &str,
    cp: &mut Checkpoint,
) -> Result<bool, String> {
    let mut rep = verify_graph(g);
    if rep.order != target_order || !rep.passes_structural_gates() {
        return Ok(false);
    }
    let mp = Multipole::from_graph(g)?;
    let c57 = close_multipole(&mp, &FourCover)?;
    rep.count_57 = Some(c57.to_string());
    if !c57.is_zero() {
        return Ok(false);
    }
    // Only compute #99 and #98 once #57 == 0 is confirmed!
    if let Ok(c99) = close_multipole(&mp, &FanRaspaud) {
        rep.count_99 = Some(c99.to_string());
    }
    match close_multipole(&mp, &BergeFulkerson) {
        Ok(c98) => rep.count_98 = Some(c98.to_string()),
        Err(e) => rep.count_98 = Some(format!("ERR({e})")),
    }
    let g6 = rep.graph6.clone();
    if target_order == 38 {
        eprintln!(
            "ALERT: order-38 #57=0 candidate ({g6}) contradicts published report \
             (arXiv 2605.09475 citing arXiv 2603.17789)! Treat as a BUG first!"
        );
    }
    fs::create_dir_all(out_dir).map_err(|e| format!("create_dir_all: {e}"))?;
    let log_path = out_dir.join(format!("witness_n{target_order}_{}.txt", cp.witnesses_found.len()));
    let mut body = format!("source_tag: {tag}\n");
    body.push_str(&rep.format_text());
    if target_order == 38 {
        body.push_str(
            "WARNING: order-38 #57=0 contradicts published report; treat as a BUG first!\n",
        );
    }
    fs::write(&log_path, &body).map_err(|e| format!("write witness log: {e}"))?;
    let g6_path = out_dir.join(format!("witness_n{target_order}.g6"));
    let mut existing = fs::read_to_string(&g6_path).unwrap_or_default();
    if !existing.lines().any(|l| l.trim() == g6) {
        existing.push_str(&g6);
        existing.push('\n');
        fs::write(&g6_path, &existing).map_err(|e| format!("write witness g6: {e}"))?;
    }
    cp.witnesses_found.push(g6);
    println!("WITNESS FOUND ({tag}):\n{body}");
    Ok(true)
}

fn verify_w34_cut_incompatibility(w: &BitGraph) -> Result<bool, String> {
    let all = (1u128 << w.n()) - 1;
    let cuts = find_cyclic_4_cuts(w, 8);
    if cuts.is_empty() {
        return Err("no cyclic 4-cuts found in W34".into());
    }
    for (ci, (mask, cut)) in cuts.iter().enumerate() {
        let pa = make_piece_from_cut(w, *mask, &format!("W34-c{ci}a"), "W34");
        let pb = make_piece_from_cut(w, all & !*mask, &format!("W34-c{ci}b"), "W34");
        // Align legs of pa and pb according to the matching defined by `cut` edges.
        let mut perm = vec![usize::MAX; pa.k()];
        let mut map_a = Vec::new();
        let mut map_b = Vec::new();
        for u in 0..w.n() {
            if (*mask & (1u128 << u)) != 0 {
                map_a.push(u);
            } else {
                map_b.push(u);
            }
        }
        let mut pa_orig_v = Vec::with_capacity(pa.k());
        let mut pb_orig_v = Vec::with_capacity(pb.k());
        for i in 0..pa.k() {
            let LegEnd::Vertex(la) = pa.legs[i] else {
                return Err("unexpected straight edge".into());
            };
            pa_orig_v.push(map_a[la]);
        }
        for j in 0..pb.k() {
            let LegEnd::Vertex(lb) = pb.legs[j] else {
                return Err("unexpected straight edge".into());
            };
            pb_orig_v.push(map_b[lb]);
        }
        for i in 0..pa.k() {
            let pair = (pa_orig_v[i], pa.leg_origin[i]);
            let pos = (0..pb.k())
                .find(|&j| pb_orig_v[j] == pair.1 && pb.leg_origin[j] == pair.0)
                .ok_or("failed to match W34 cut legs")?;
            perm[i] = pos;
        }
        let mpa = piece_to_multipole(&pa)?;
        let mpb = piece_to_multipole(&pb)?;
        let ra = multipole::relation(&mpa, &FourCover, false)?;
        let rb = multipole::relation(&mpb, &FourCover, false)?;
        let rb_bits = relation_to_bitset(&rb)?;
        let disj = relations_disjoint_fast(&ra, &rb_bits, &perm, &FourCover);
        // Cross-check via multipole::join + close!
        let pairs: Vec<(usize, usize)> = (0..pa.k()).map(|i| (i, perm[i])).collect();
        let joined = multipole::join(&ra, &rb, &pairs, &FourCover)?;
        let closed = multipole::close(&joined)?;
        println!(
            "  cut {ci} ({}v | {}v, edges={cut:?}): |R_A|={}, |R_B|={}, disjoint_fast={disj}, join_close={closed}",
            pa.num_vertices,
            pb.num_vertices,
            ra.len(),
            rb.len()
        );
        if !disj || !closed.is_zero() {
            return Err(format!("W34 cut {ci} unexpectedly had a #57 4-cover!"));
        }
    }
    Ok(true)
}

#[derive(Clone, Debug)]
struct Checkpoint {
    version: u32,
    target_order: usize,
    pole_k: usize,
    seed: u64,
    elapsed_secs: u64,
    pieces_generated: usize,
    unique_cache_keys: usize,
    pairs_checked: u64,
    girth5_pairs: u64,
    witnesses_found: Vec<String>,
    last_updated_unix: u64,
}

impl Checkpoint {
    fn new(target_order: usize, pole_k: usize, seed: u64) -> Self {
        Self {
            version: 1,
            target_order,
            pole_k,
            seed,
            elapsed_secs: 0,
            pieces_generated: 0,
            unique_cache_keys: 0,
            pairs_checked: 0,
            girth5_pairs: 0,
            witnesses_found: Vec::new(),
            last_updated_unix: unix_now(),
        }
    }

    fn save(&self, path: &Path) -> Result<(), String> {
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| format!("create_dir_all: {e}"))?;
            }
        }
        let mut s = String::new();
        s.push_str(&format!("# {DISCLAIMER}\n"));
        s.push_str(&format!("version={}\n", self.version));
        s.push_str(&format!("target_order={}\n", self.target_order));
        s.push_str(&format!("pole_k={}\n", self.pole_k));
        s.push_str(&format!("seed={}\n", self.seed));
        s.push_str(&format!("elapsed_secs={}\n", self.elapsed_secs));
        s.push_str(&format!("pieces_generated={}\n", self.pieces_generated));
        s.push_str(&format!("unique_cache_keys={}\n", self.unique_cache_keys));
        s.push_str(&format!("pairs_checked={}\n", self.pairs_checked));
        s.push_str(&format!("girth5_pairs={}\n", self.girth5_pairs));
        s.push_str(&format!("last_updated_unix={}\n", unix_now()));
        for w in &self.witnesses_found {
            s.push_str(&format!("witness={w}\n"));
        }
        let tmp = path.with_extension("tmp");
        fs::write(&tmp, &s).map_err(|e| format!("write tmp checkpoint: {e}"))?;
        fs::rename(&tmp, path).map_err(|e| format!("rename checkpoint: {e}"))?;
        Ok(())
    }

    fn load(path: &Path) -> Result<Self, String> {
        let text = fs::read_to_string(path).map_err(|e| format!("read checkpoint: {e}"))?;
        let mut cp = Checkpoint::new(40, 4, 1);
        for line in text.lines() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let Some((k, v)) = line.split_once('=') else {
                return Err(format!("invalid checkpoint line: {line}"));
            };
            match k {
                "version" => cp.version = v.parse().map_err(|e| format!("{k}: {e}"))?,
                "target_order" => cp.target_order = v.parse().map_err(|e| format!("{k}: {e}"))?,
                "pole_k" => cp.pole_k = v.parse().map_err(|e| format!("{k}: {e}"))?,
                "seed" => cp.seed = v.parse().map_err(|e| format!("{k}: {e}"))?,
                "elapsed_secs" => cp.elapsed_secs = v.parse().map_err(|e| format!("{k}: {e}"))?,
                "pieces_generated" => {
                    cp.pieces_generated = v.parse().map_err(|e| format!("{k}: {e}"))?
                }
                "unique_cache_keys" => {
                    cp.unique_cache_keys = v.parse().map_err(|e| format!("{k}: {e}"))?
                }
                "pairs_checked" => cp.pairs_checked = v.parse().map_err(|e| format!("{k}: {e}"))?,
                "girth5_pairs" => cp.girth5_pairs = v.parse().map_err(|e| format!("{k}: {e}"))?,
                "last_updated_unix" => {
                    cp.last_updated_unix = v.parse().map_err(|e| format!("{k}: {e}"))?
                }
                "witness" => cp.witnesses_found.push(v.to_string()),
                _ => {}
            }
        }
        Ok(cp)
    }
}

fn unix_now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0)
}

// ---------------------------------------------------------------------------
// Piece catalog generation (4-poles and 5-poles with internal girth >= 5)
// ---------------------------------------------------------------------------

/// Generates a girth>=5 cubic graph of even order `n` via degree-preserving 2-switches.
/// Returns `None` if not found within `max_iters`.
fn random_girth5_cubic(n: usize, seed: u64, max_iters: usize) -> Option<BitGraph> {
    if n < 10 || n % 2 != 0 || n > 128 {
        return None;
    }
    let mut g = findagraph::builders::regular_circulant::<u128>(n, 3)?;
    let mut rng = Rng::new(seed);
    let mut edges = g.edge_list();
    let m = edges.len();
    let mut cur_pen = g.total_triangles() * 4 + g.total_c4();
    if cur_pen == 0 && g.is_connected() && is_bridgeless(&g) {
        return Some(g);
    }
    for _ in 0..max_iters {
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
        if !g.two_switch(u, v, x, y) {
            continue;
        }
        if !g.is_connected() {
            g.two_switch(u, y, x, v);
            continue;
        }
        let pen = g.total_triangles() * 4 + g.total_c4();
        if pen <= cur_pen || rng.next_f64() < 0.15 {
            edges[i] = (u, y);
            edges[j] = (x, v);
            cur_pen = pen;
            if cur_pen == 0 && is_bridgeless(&g) {
                return Some(g);
            }
        } else {
            g.two_switch(u, y, x, v);
        }
    }
    None
}

fn known_base_snarks() -> Vec<(String, BitGraph)> {
    let mut base = Vec::new();
    base.push(("Petersen".to_string(), petersen()));
    let (b1, b2) = blanusa_snarks();
    base.push(("Blanusa1".to_string(), b1.clone()));
    if b2 != b1 {
        base.push(("Blanusa2".to_string(), b2.clone()));
    }
    let j5 = flower_snark(5);
    base.push(("FlowerJ5".to_string(), j5.clone()));
    base.push(("FlowerJ7".to_string(), flower_snark(7)));
    base.push(("FlowerJ9".to_string(), flower_snark(9)));
    for (name, g) in loupekine_snarks() {
        base.push((name, g));
    }
    // Dot products: order 26 (B1.P) and 28 (J5.P)
    let pet = petersen();
    let e_b1 = b1.edge_list();
    if let Some(&e1) = e_b1.first() {
        if let Some(&e2) = e_b1
            .iter()
            .find(|&&e| e.0 != e1.0 && e.0 != e1.1 && e.1 != e1.0 && e.1 != e1.1)
        {
            if let Ok(dp) = dot_product(&b1, e1, e2, &pet, 0, 1) {
                if verify_graph(&dp).is_snark {
                    base.push(("B1xPet".to_string(), dp));
                }
            }
        }
    }
    let e_j5 = j5.edge_list();
    if let Some(&e1) = e_j5.first() {
        if let Some(&e2) = e_j5
            .iter()
            .find(|&&e| e.0 != e1.0 && e.0 != e1.1 && e.1 != e1.0 && e.1 != e1.1)
        {
            if let Ok(dp) = dot_product(&j5, e1, e2, &pet, 0, 1) {
                if verify_graph(&dp).is_snark {
                    base.push(("J5xPet".to_string(), dp));
                }
            }
        }
    }
    base.push(("W34".to_string(), w34()));
    base
}

/// Also include non-snark girth>=5 cubic graphs (Heawood + small random girth-5 cubic graphs)
/// because non-snark pieces (like K3,3 - P3 in W34!) can be essential building blocks.
fn extra_girth5_sources() -> Vec<(String, BitGraph)> {
    let mut out = vec![("Heawood".to_string(), heawood())];
    for &n in &[12usize, 14, 16, 18, 20, 22, 24] {
        if let Some(g) = random_girth5_cubic(n, 1000 + n as u64 * 97, 20_000) {
            out.push((format!("G5_{n}"), g));
        }
    }
    out
}

/// Generates 4-poles and 5-poles with internal girth >= 5 from known snarks
/// and girth>=5 cubic graphs, with separate per-cut-type quotas so all orders populate.
fn generate_pieces(
    target_k: Option<usize>,
    max_order: usize,
    max_per_source: usize,
) -> Vec<Piece> {
    let mut pieces = Vec::new();
    let mut seen = HashMap::<(usize, usize, Vec<u8>, Vec<(usize, usize)>), usize>::new();

    let push_if_new = |p: Piece,
                       pieces: &mut Vec<Piece>,
                       seen: &mut HashMap<(usize, usize, Vec<u8>, Vec<(usize, usize)>), usize>| {
        if let Some(k) = target_k {
            if p.k() != k {
                return;
            }
        }
        if p.num_vertices > max_order || !p.parity_ok() {
            return;
        }
        if let Some(gv) = p.internal_girth() {
            if gv < 5 {
                return;
            }
        }
        let key = (p.num_vertices, p.k(), p.flat_dists(), p.internal_edges.clone());
        if !seen.contains_key(&key) {
            seen.insert(key, pieces.len());
            pieces.push(p);
        }
    };

    // Elementary acyclic 5-poles that can appear inside girth>=5 snarks (e.g. W34 uses K3,3 - P3, C5).
    if target_k.is_none() || target_k == Some(5) {
        if let Ok(p) = make_piece_remove_vertices(&k33(), &[0, 3, 1], "k33-p3", "k33") {
            push_if_new(p, &mut pieces, &mut seen);
        }
        let c5_edges: Vec<(usize, usize)> = (0..5).map(|i| (i, (i + 1) % 5)).collect();
        let c5_legs: Vec<LegEnd> = (0..5).map(LegEnd::Vertex).collect();
        let c5_dists = Piece::compute_leg_dists(5, &c5_edges, &c5_legs);
        push_if_new(
            Piece {
                name: "C5".to_string(),
                source: "cycle".to_string(),
                num_vertices: 5,
                internal_edges: c5_edges,
                legs: c5_legs,
                leg_origin: (0..5).collect(),
                leg_dists: c5_dists,
            },
            &mut pieces,
            &mut seen,
        );
    }

    let mut sources = known_base_snarks();
    sources.extend(extra_girth5_sources());
    let quota_adj = (max_per_source / 2).max(4);
    let quota_2e = (max_per_source / 2).max(4);

    for (sname, g) in sources {
        let edges = g.edge_list();

        // 4-poles: separate quotas for adj pair, 2 non-adj edges, and cyclic 4-cuts.
        if target_k.is_none() || target_k == Some(4) {
            let mut added_adj = 0usize;
            for &(u, v) in &edges {
                if added_adj >= quota_adj {
                    break;
                }
                if let Ok(p) = make_piece_remove_vertices(
                    &g,
                    &[u, v],
                    &format!("{sname}-e{u}_{v}"),
                    &sname,
                ) {
                    if p.k() == 4 {
                        let before = pieces.len();
                        push_if_new(p, &mut pieces, &mut seen);
                        if pieces.len() > before {
                            added_adj += 1;
                        }
                    }
                }
            }
            let mut added_2e = 0usize;
            for i in 0..edges.len() {
                if added_2e >= quota_2e {
                    break;
                }
                let e1 = edges[i];
                for j in (i + 1)..edges.len() {
                    if added_2e >= quota_2e {
                        break;
                    }
                    let e2 = edges[j];
                    if e1.0 == e2.0 || e1.0 == e2.1 || e1.1 == e2.0 || e1.1 == e2.1 {
                        continue;
                    }
                    if let Ok(p) = make_piece_remove_edges(
                        &g,
                        &[e1, e2],
                        &format!("{sname}-2e_{i}_{j}"),
                        &sname,
                    ) {
                        if p.k() == 4 {
                            let before = pieces.len();
                            push_if_new(p, &mut pieces, &mut seen);
                            if pieces.len() > before {
                                added_2e += 1;
                            }
                        }
                    }
                }
            }
            // Cyclic 4-edge-cuts for known snarks of order >= 18 (fast skip for random sources).
            if g.n() >= 18 && g.n() <= 34 && !sname.starts_with("G5_") {
                let all = if g.n() == 128 {
                    u128::MAX
                } else {
                    (1u128 << g.n()) - 1
                };
                for (ci, (mask, _)) in find_cyclic_4_cuts(&g, 6).into_iter().enumerate() {
                    let pa = make_piece_from_cut(&g, mask, &format!("{sname}-c4_{ci}a"), &sname);
                    let pb =
                        make_piece_from_cut(&g, all & !mask, &format!("{sname}-c4_{ci}b"), &sname);
                    push_if_new(pa, &mut pieces, &mut seen);
                    push_if_new(pb, &mut pieces, &mut seen);
                }
            }
        }

        // 5-poles: remove a 3-vertex path u-v-w
        if target_k.is_none() || target_k == Some(5) {
            let mut added5 = 0usize;
            for v in 0..g.n() {
                if added5 >= max_per_source {
                    break;
                }
                let nbrs: Vec<usize> = (0..g.n()).filter(|&u| g.has_edge(v, u)).collect();
                for i in 0..nbrs.len() {
                    for j in (i + 1)..nbrs.len() {
                        if added5 >= max_per_source {
                            break;
                        }
                        let (u, w) = (nbrs[i], nbrs[j]);
                        if let Ok(p) = make_piece_remove_vertices(
                            &g,
                            &[u, v, w],
                            &format!("{sname}-p3_{u}_{v}_{w}"),
                            &sname,
                        ) {
                            if p.k() == 5 {
                                let before = pieces.len();
                                push_if_new(p, &mut pieces, &mut seen);
                                if pieces.len() > before {
                                    added5 += 1;
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    pieces
}

// ---------------------------------------------------------------------------
// Subcommands
// ---------------------------------------------------------------------------

fn print_help() {
    println!(
        "snark_glue - multipole piece generator, verifier, and order-40 #57 search\n\
         \n\
         {DISCLAIMER}\n\
         \n\
         USAGE:\n\
           snark_glue <SUBCOMMAND> [OPTIONS]\n\
         \n\
         SUBCOMMANDS:\n\
           pieces      Generate 4-poles and 5-poles with girth >= 5 from known snarks\n\
           w34-check   Run W34 rediscovery sanity checks (and order-42 / order-38 guards)\n\
           verify      Verify a graph6 string or file against all witness checks\n\
           search      Search for order-40 #57 witnesses\n\
           self-test   Run standalone checks on graph verification, distances, cache keys, checkpoints\n\
           help        Print this help message\n\
         \n\
         COMMON OPTIONS:\n\
           --help                            Show help\n\
           --out-dir <PATH>                  Output directory (default: {DEFAULT_OUT_DIR})\n\
         \n\
         PIECES OPTIONS:\n\
           --k <4|5>                         Restrict to 4-poles or 5-poles\n\
           --max-order <N>                   Max piece vertex count (default: 34)\n\
           --max-per-source <M>              Max pieces kept per source snark (default: 24)\n\
         \n\
         VERIFY OPTIONS:\n\
           --graph6 <G6>                     Verify a single graph6 string\n\
           --file <PATH>                     Verify graph6 strings (one per line)\n\
         \n\
         SEARCH OPTIONS:\n\
           --order <N>                       Target closed graph order (default: 40)\n\
           --k <4|5>                         Multipole leg count (default: 4)\n\
           --time-limit-secs <S>             Wall-clock time limit in seconds (default: 300)\n\
           --dp-limit <N>                    Skip pieces whose relation needs a larger table (default: 150000)\n\
           --checkpoint <PATH>               Checkpoint file path (default: <out-dir>/checkpoint.txt)\n\
           --checkpoint-interval-secs <S>    Max seconds between checkpoints (default: 600, capped at 600)\n\
           --threads <T>                     Worker thread budget (default: {DEFAULT_THREADS}, max: {MAX_SEARCH_THREADS})\n\
           --seed <U64>                      PRNG seed (default: 20261229)\n\
           --resume                          Resume from existing checkpoint\n\
         \n\
         WITNESS GATES:\n\
           order 40, simple, cubic, connected, bridgeless, girth >= 5,\n\
           no edge cut of size <= 3 with cycles on both sides (cyclically 4-edge-connected),\n\
           not 3-edge-colorable (chi' = 4), #57 count = 0. Also evaluate #99 and #98.\n\
           Any hit at order 38 contradicts arXiv 2605.09475 / 2603.17789 and is treated as a bug first!"
    );
}

fn cmd_pieces(args: &[String]) -> Result<(), String> {
    let mut target_k: Option<usize> = None;
    let mut max_order = 34usize;
    let mut max_per_source = 24usize;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--k" => {
                i += 1;
                let k: usize = args
                    .get(i)
                    .ok_or("missing value for --k")?
                    .parse()
                    .map_err(|e| format!("bad --k: {e}"))?;
                if k != 4 && k != 5 {
                    return Err("--k must be 4 or 5".into());
                }
                target_k = Some(k);
            }
            "--max-order" => {
                i += 1;
                max_order = args
                    .get(i)
                    .ok_or("missing value for --max-order")?
                    .parse()
                    .map_err(|e| format!("bad --max-order: {e}"))?;
            }
            "--max-per-source" => {
                i += 1;
                max_per_source = args
                    .get(i)
                    .ok_or("missing value for --max-per-source")?
                    .parse()
                    .map_err(|e| format!("bad --max-per-source: {e}"))?;
            }
            other => return Err(format!("unknown option for pieces: {other}")),
        }
        i += 1;
    }

    println!("{DISCLAIMER}");
    let pieces = generate_pieces(target_k, max_order, max_per_source);
    let mut by_key: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    for p in &pieces {
        *by_key.entry((p.k(), p.num_vertices)).or_default() += 1;
    }
    println!("Generated {} girth>=5 multipole pieces:", pieces.len());
    for ((k, n), cnt) in by_key {
        println!("  {k}-pole, order {n:>2}: {cnt}");
    }
    Ok(())
}

fn cmd_w34_check() -> Result<(), String> {
    println!("{DISCLAIMER}");
    let w = w34();
    let t0 = Instant::now();
    let mut rep = verify_graph(&w);
    eprintln!("[w34-check] structural verify: {:.2}s", t0.elapsed().as_secs_f64());
    let t1 = Instant::now();
    let mp_w = Multipole::from_graph(&w)?;
    let c57 = close_multipole(&mp_w, &FourCover)?;
    eprintln!("[w34-check] W34 #57={c57}: {:.2}s", t1.elapsed().as_secs_f64());
    let t2 = Instant::now();
    let c99 = close_multipole(&mp_w, &FanRaspaud)?;
    eprintln!("[w34-check] W34 #99={c99}: {:.2}s", t2.elapsed().as_secs_f64());
    let t3 = Instant::now();
    let c98 = close_multipole(&mp_w, &BergeFulkerson)?;
    eprintln!("[w34-check] W34 #98={c98}: {:.2}s", t3.elapsed().as_secs_f64());
    rep.count_57 = Some(c57.to_string());
    rep.count_99 = Some(c99.to_string());
    rep.count_98 = Some(c98.to_string());
    println!("--- W34 (canonical graph6) ---");
    print!("{}", rep.format_text());
    if rep.order != 34 || rep.edges != 51 || !rep.passes_structural_gates() {
        return Err("W34 failed structural gates!".into());
    }
    if rep.count_57.as_deref() != Some("0")
        || rep.count_99.as_deref() != Some("545760")
        || rep.count_98.as_deref() != Some("5322240")
    {
        return Err(format!(
            "W34 exact counts mismatch: #57={:?}, #99={:?}, #98={:?}",
            rep.count_57, rep.count_99, rep.count_98
        ));
    }

    let w_built = build_w34_from_pieces()?;
    let mut rep_built = verify_graph(&w_built);
    fill_exact_counts(&w_built, &mut rep_built, false);
    println!("--- W34 (rebuilt from pieces) ---");
    print!("{}", rep_built.format_text());
    if rep_built.order != 34
        || rep_built.edges != 51
        || !rep_built.passes_structural_gates()
        || rep_built.count_57.as_deref() != Some("0")
        || rep_built.count_99.as_deref() != Some("545760")
    {
        return Err("rebuilt W34 failed gates!".into());
    }

    let g42 = build_order42_from_pieces()?;
    let mut rep42 = verify_graph(&g42);
    fill_exact_counts(&g42, &mut rep42, false);
    println!("--- Order-42 variant (1 Heawood - P3) ---");
    print!("{}", rep42.format_text());
    if rep42.order != 42
        || rep42.edges != 63
        || !rep42.passes_structural_gates()
        || rep42.count_57.as_deref() != Some("0")
        || rep42.count_99.as_deref() != Some("16770432")
    {
        return Err(format!(
            "order-42 graph failed its checks: #57={:?}, #99={:?}",
            rep42.count_57, rep42.count_99
        ));
    }

    println!("--- W34 4-cut rediscovery via exact #57 multipole relations ---");
    verify_w34_cut_incompatibility(&w)?;
    println!("W34 rediscovery sanity check PASSED.");
    Ok(())
}

fn cmd_verify(args: &[String]) -> Result<(), String> {
    let mut g6_opt: Option<String> = None;
    let mut file_opt: Option<PathBuf> = None;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--graph6" => {
                i += 1;
                g6_opt = Some(args.get(i).ok_or("missing value for --graph6")?.clone());
            }
            "--file" => {
                i += 1;
                file_opt = Some(PathBuf::from(args.get(i).ok_or("missing value for --file")?));
            }
            other => return Err(format!("unknown option for verify: {other}")),
        }
        i += 1;
    }

    let mut inputs = Vec::new();
    if let Some(g6) = g6_opt {
        inputs.push(g6);
    }
    if let Some(path) = file_opt {
        let text = fs::read_to_string(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
        for line in text.lines() {
            let line = line.trim();
            if !line.is_empty() && !line.starts_with('#') {
                inputs.push(line.to_string());
            }
        }
    }
    if inputs.is_empty() {
        return Err("verify requires --graph6 <G6> or --file <PATH>".into());
    }

    for (idx, g6) in inputs.iter().enumerate() {
        let g: BitGraph = decode_graph6(g6)?;
        let mut rep = verify_graph(&g);
        fill_exact_counts(&g, &mut rep, true);
        if inputs.len() > 1 {
            println!("=== graph #{idx} ===");
        }
        print!("{}", rep.format_text());
        if rep.order == 38 && rep.count_57.as_deref() == Some("0") {
            println!(
                "WARNING: order-38 #57=0 contradicts published report \
                 (arXiv 2605.09475 citing arXiv 2603.17789). Treat as a BUG first!"
            );
        }
    }
    Ok(())
}

/// Mutates a cubic graph via a burst of random degree-preserving 2-switches,
/// keeping it connected, bridgeless, and girth >= 5.
fn mutate_girth5_cubic(base: &BitGraph, rng: &mut Rng, steps: usize) -> Option<BitGraph> {
    let mut g = base.clone();
    let mut edges = g.edge_list();
    let m = edges.len();
    if m < 2 {
        return None;
    }
    let mut cur_pen = g.total_triangles() * 4 + g.total_c4();
    let mut last_good = if cur_pen == 0 && g.is_connected() && is_bridgeless(&g) {
        Some(g.clone())
    } else {
        None
    };
    for _ in 0..steps {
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
        if !g.two_switch(u, v, x, y) {
            continue;
        }
        if !g.is_connected() {
            g.two_switch(u, y, x, v);
            continue;
        }
        let pen = g.total_triangles() * 4 + g.total_c4();
        if pen <= cur_pen || rng.next_f64() < 0.2 {
            edges[i] = (u, y);
            edges[j] = (x, v);
            cur_pen = pen;
            if cur_pen == 0 && is_bridgeless(&g) {
                last_good = Some(g.clone());
            }
        } else {
            g.two_switch(u, y, x, v);
        }
    }
    last_good
}

/// Composes two 4-poles `a` and `b` along 2 legs (`a[i0]<->b[j0]`, `a[i1]<->b[j1]`)
/// yielding a new 4-pole of order `a.n + b.n`. Returns `None` if parallel edges/loops occur
/// or internal girth drops below 5.
fn compose_two_4poles(
    a: &Piece,
    b: &Piece,
    a_pair: (usize, usize),
    b_pair: (usize, usize),
    name: String,
) -> Option<Piece> {
    if a.k() != 4 || b.k() != 4 || a.has_straight_edge() || b.has_straight_edge() {
        return None;
    }
    let total_n = a.num_vertices + b.num_vertices;
    if total_n > 128 {
        return None;
    }
    let mut g = BitGraph::empty(total_n);
    for &(u, v) in &a.internal_edges {
        if !g.add_edge(u, v) {
            return None;
        }
    }
    let off = a.num_vertices;
    for &(u, v) in &b.internal_edges {
        if !g.add_edge(off + u, off + v) {
            return None;
        }
    }
    let LegEnd::Vertex(ua0) = a.legs[a_pair.0] else { return None };
    let LegEnd::Vertex(ua1) = a.legs[a_pair.1] else { return None };
    let LegEnd::Vertex(ub0) = b.legs[b_pair.0] else { return None };
    let LegEnd::Vertex(ub1) = b.legs[b_pair.1] else { return None };
    if !g.add_edge(ua0, off + ub0) || !g.add_edge(ua1, off + ub1) {
        return None;
    }
    if let Some(gv) = g.girth() {
        if gv < 5 {
            return None;
        }
    }
    let mut legs = Vec::with_capacity(4);
    let mut leg_origin = Vec::with_capacity(4);
    for i in 0..4 {
        if i != a_pair.0 && i != a_pair.1 {
            if let LegEnd::Vertex(v) = a.legs[i] {
                legs.push(LegEnd::Vertex(v));
                leg_origin.push(a.leg_origin[i]);
            }
        }
    }
    for j in 0..4 {
        if j != b_pair.0 && j != b_pair.1 {
            if let LegEnd::Vertex(v) = b.legs[j] {
                legs.push(LegEnd::Vertex(off + v));
                leg_origin.push(b.leg_origin[j]);
            }
        }
    }
    let internal_edges = g.edge_list();
    let leg_dists = Piece::compute_leg_dists(total_n, &internal_edges, &legs);
    Some(Piece {
        name,
        source: "compose".to_string(),
        num_vertices: total_n,
        internal_edges,
        legs,
        leg_origin,
        leg_dists,
    })
}

/// Checks W34-style 3-pole rings (`1 + 3*8 + b0 + b1 + b2`) using `Petersen - adj pair`
/// and various 5-pole bridge graphs. Useful for both order-38 sanity checks and order-40 search.
fn run_ring3_family(
    target_order: usize,
    out_dir: &Path,
    cp: &mut Checkpoint,
    min_overlap_note: &mut String,
) -> Result<(u64, usize), String> {
    let pet = petersen();
    let p_piece = make_piece_remove_vertices(&pet, &[0, 1], "pet-adj", "petersen")?;
    let k_piece = make_piece_remove_vertices(&k33(), &[0, 3, 1], "k33-p3", "k33")?;
    let c5_edges: Vec<(usize, usize)> = (0..5).map(|i| (i, (i + 1) % 5)).collect();
    let c5_legs: Vec<LegEnd> = (0..5).map(LegEnd::Vertex).collect();
    let c5_dists = Piece::compute_leg_dists(5, &c5_edges, &c5_legs);
    let c5_base = Piece {
        name: "C5".to_string(),
        source: "cycle".to_string(),
        num_vertices: 5,
        internal_edges: c5_edges,
        legs: c5_legs,
        leg_origin: vec![0, 0, 1, 2, 2],
        leg_dists: c5_dists,
    };
    let pet_p3 = make_piece_remove_vertices(&pet, &[0, 1, 2], "pet-p3", "petersen")?;
    let mut bridges: Vec<Piece> = vec![k_piece, c5_base.clone(), pet_p3];
    // Add extra C5 leg partitions: (0,1)|(2,3)|4, (0,2)|(1,3)|4, (0,2)|(1,4)|3
    for (idx, origins) in [
        [0usize, 0, 1, 1, 2],
        [0, 1, 0, 1, 2],
        [0, 1, 0, 2, 1],
    ]
    .iter()
    .enumerate()
    {
        let mut pc = c5_base.clone();
        pc.name = format!("C5-p{idx}");
        pc.leg_origin = origins.to_vec();
        bridges.push(pc);
    }
    // Add a few 9-vertex 5-poles from girth>=5 12-vertex cubic graphs minus P3.
    for s in 0..4u64 {
        if let Some(g12) = random_girth5_cubic(12, 7700 + s * 31, 15_000) {
            if let Ok(p9) = make_piece_remove_vertices(&g12, &[0, 1, 2], &format!("g12_{s}-p3"), "g12") {
                if p9.k() == 5 {
                    bridges.push(p9);
                }
            }
        }
    }

    // Also check if `run_ring3_family` produces a candidate quickly with timing!
    let mut checked = 0u64;
    let mut found = 0usize;
    let mut seen_g6 = BTreeSet::new();
    for b0 in &bridges {
        for b1 in &bridges {
            for b2 in &bridges {
                let ord = 1 + 3 * p_piece.num_vertices + b0.num_vertices + b1.num_vertices + b2.num_vertices;
                if ord != target_order {
                    continue;
                }
                let Ok(g) = assemble_ring_3(&p_piece, &[b0, b1, b2]) else {
                    continue;
                };
                checked += 1;
                let g6 = encode_graph6(&g);
                if !seen_g6.insert(g6) {
                    continue;
                }
                let rep = verify_graph(&g);
                if !rep.passes_structural_gates() {
                    continue;
                }
                let tag = format!("ring3({},{},{})", b0.name, b1.name, b2.name);
                if check_and_record_witness(&g, target_order, out_dir, &tag, cp)? {
                    found += 1;
                }
            }
        }
    }
    *min_overlap_note = format!("ring3_checked={checked}, ring3_unique={}, ring3_found={found}", seen_g6.len());
    Ok((checked, found))
}

/// The smallest overlap found and the pair that has it, or `none` if no pair was compared.
fn overlap_text(overlap: usize, tag: &str) -> String {
    if overlap == usize::MAX {
        "none (no pair compared)".to_string()
    } else {
        format!("{overlap} ({tag})")
    }
}

fn cmd_search(args: &[String]) -> Result<(), String> {
    let mut target_order = 40usize;
    let mut pole_k: Option<usize> = None; // None => both 4 and 5
    let mut time_limit_secs = 300u64;
    let mut out_dir = PathBuf::from(DEFAULT_OUT_DIR);
    let mut checkpoint_path: Option<PathBuf> = None;
    let mut checkpoint_interval_secs = 60u64;
    let mut threads = DEFAULT_THREADS;
    let mut seed = 2026_1229u64;
    let mut resume = false;
    let mut dp_limit = CACHE_DP_LIMIT;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--order" => {
                i += 1;
                target_order = args
                    .get(i)
                    .ok_or("missing value for --order")?
                    .parse()
                    .map_err(|e| format!("bad --order: {e}"))?;
            }
            "--k" => {
                i += 1;
                let val = args.get(i).ok_or("missing value for --k")?;
                if val == "all" {
                    pole_k = None;
                } else {
                    let k: usize = val.parse().map_err(|e| format!("bad --k: {e}"))?;
                    if k != 4 && k != 5 {
                        return Err("--k must be 4, 5, or all".into());
                    }
                    pole_k = Some(k);
                }
            }
            "--time-limit-secs" => {
                i += 1;
                time_limit_secs = args
                    .get(i)
                    .ok_or("missing value for --time-limit-secs")?
                    .parse()
                    .map_err(|e| format!("bad --time-limit-secs: {e}"))?;
            }
            "--out-dir" => {
                i += 1;
                out_dir = PathBuf::from(args.get(i).ok_or("missing value for --out-dir")?);
            }
            "--checkpoint" => {
                i += 1;
                checkpoint_path =
                    Some(PathBuf::from(args.get(i).ok_or("missing value for --checkpoint")?));
            }
            "--checkpoint-interval-secs" => {
                i += 1;
                checkpoint_interval_secs = args
                    .get(i)
                    .ok_or("missing value for --checkpoint-interval-secs")?
                    .parse::<u64>()
                    .map_err(|e| format!("bad --checkpoint-interval-secs: {e}"))?
                    .min(MAX_CHECKPOINT_INTERVAL_SECS)
                    .max(1);
            }
            "--threads" => {
                i += 1;
                threads = args
                    .get(i)
                    .ok_or("missing value for --threads")?
                    .parse::<usize>()
                    .map_err(|e| format!("bad --threads: {e}"))?
                    .min(MAX_SEARCH_THREADS)
                    .max(1);
            }
            "--seed" => {
                i += 1;
                seed = args
                    .get(i)
                    .ok_or("missing value for --seed")?
                    .parse()
                    .map_err(|e| format!("bad --seed: {e}"))?;
            }
            "--dp-limit" => {
                i += 1;
                dp_limit = args
                    .get(i)
                    .ok_or("missing value for --dp-limit")?
                    .parse()
                    .map_err(|e| format!("bad --dp-limit: {e}"))?;
            }
            "--resume" => resume = true,
            other => return Err(format!("unknown option for search: {other}")),
        }
        i += 1;
    }

    fs::create_dir_all(&out_dir).map_err(|e| format!("create_dir_all: {e}"))?;
    let cp_path = checkpoint_path.unwrap_or_else(|| out_dir.join("checkpoint.txt"));
    println!("{DISCLAIMER}");
    println!(
        "search config: order={target_order}, k={}, time_limit={time_limit_secs}s, \
         checkpoint={}, checkpoint_interval={checkpoint_interval_secs}s, threads={threads}, \
         seed={seed}, resume={resume}",
        match pole_k {
            None => "4+5".to_string(),
            Some(k) => k.to_string(),
        },
        cp_path.display()
    );

    if target_order == 38 {
        println!(
            "WARNING: target order 38 contradicts published report \
             (arXiv 2605.09475 citing arXiv 2603.17789); treat any hit as a bug first!"
        );
    }

    let mut cp = if resume && cp_path.exists() {
        Checkpoint::load(&cp_path)?
    } else {
        Checkpoint::new(target_order, pole_k.unwrap_or(0), seed)
    };
    let start = Instant::now();

    // Quick Phase 0: W34-style 3-pole ring family for target_order (and order-38 sanity check if target==40).
    let mut ring_note = String::new();
    let (ring_checked, _ring_found) =
        run_ring3_family(target_order, &out_dir, &mut cp, &mut ring_note)?;
    println!("[phase 0] {ring_note}");
    if target_order == 40 {
        let mut guard_note = String::new();
        let mut dummy_cp = Checkpoint::new(38, 0, seed);
        let (_, g38_found) = run_ring3_family(38, &out_dir, &mut dummy_cp, &mut guard_note)?;
        println!("[sanity n=38] {guard_note}");
        if g38_found > 0 {
            return Err("ABORT: order-38 #57=0 hit in ring3 sanity check; treat as a BUG first!".into());
        }
    }

    // Phase 1: Base piece library + composed 4-poles (16v, 18v, 20v, 22v, 24v, 26v).
    println!("[phase 1] building girth>=5 multipole cache...");
    let mut raw_pieces = generate_pieces(pole_k, target_order.saturating_sub(4), 32);
    // Add extra small-relation composed 4-poles from Petersen-adj and base 8v/10v/12v pieces.
    if pole_k.is_none() || pole_k == Some(4) {
        let pet = petersen();
        let p_adj = make_piece_remove_vertices(&pet, &[0, 1], "pet-adj", "petersen")?;
        let mut seeds_small = vec![p_adj.clone()];
        for &n in &[10usize, 12, 14] {
            if let Some(g) = random_girth5_cubic(n, 4200 + n as u64 * 17, 15_000) {
                if let Ok(pc) = make_piece_remove_vertices(&g, &[0, 1], &format!("g{n}-adj"), "seed") {
                    if pc.k() == 4 {
                        seeds_small.push(pc);
                    }
                }
            }
        }
        // Compose (p_adj, 8v) with small 4-poles -> 16v, 18v, 20v, 22v; and 24v chain.
        let mut mid16 = Vec::new();
        for (si, sb) in seeds_small.iter().enumerate() {
            for a0 in 0..4 {
                for a1 in (a0 + 1)..4 {
                    for b0 in 0..4 {
                        for b1 in 0..4 {
                            if b0 == b1 {
                                continue;
                            }
                            if let Some(c) = compose_two_4poles(
                                &p_adj,
                                sb,
                                (a0, a1),
                                (b0, b1),
                                format!("p8+s{si}_{a0}{a1}_{b0}{b1}"),
                            ) {
                                if c.num_vertices == 16 && mid16.len() < 24 {
                                    mid16.push(c.clone());
                                }
                                raw_pieces.push(c);
                                break;
                            }
                        }
                    }
                }
            }
        }
        for (mi, m16) in mid16.iter().take(6).enumerate() {
            for b0 in 0..4 {
                for b1 in (b0 + 1)..4 {
                    if let Some(c24) = compose_two_4poles(
                        m16,
                        &p_adj,
                        (0, 1),
                        (b0, b1),
                        format!("p16_{mi}+p8_{b0}{b1}"),
                    ) {
                        raw_pieces.push(c24);
                    }
                }
            }
        }
    }

    let raw_count = raw_pieces.len();
    // Note: in `phase 1`, skip raw pieces that already exceed DP limit cleanly; also cap
    // `random` `2e` 4-poles at <= 20v (and known snark pieces <= 24v, except explicit W34-26v).
    let mut cache_input = Vec::new();
    for p in raw_pieces {
        if p.k() == 4 && p.num_vertices <= 22 {
            cache_input.push(p);
        } else if p.k() == 4 && p.num_vertices <= 26 && p.name.starts_with("W34") {
            cache_input.push(p);
        } else if p.k() == 5 && p.num_vertices <= MAX_FIVE_POLE_ORDER {
            cache_input.push(p);
        }
    }
    // Always include W34's exact 26v 4-pole (|R|=168) in the cache!
    if pole_k.is_none() || pole_k == Some(4) {
        let w = w34();
        let all = (1u128 << w.n()) - 1;
        for (ci, (mask, _)) in find_cyclic_4_cuts(&w, 3).into_iter().enumerate() {
            let ca = mask.count_ones() as usize;
            let side = if ca == 26 { mask } else { all & !mask };
            let p26 = make_piece_from_cut(&w, side, &format!("W34-26v_c{ci}"), "W34");
            if p26.k() == 4 && p26.num_vertices == 26 {
                cache_input.push(p26);
                break;
            }
        }
    }
    let (mut cache, unique_keys, kept_keys) = build_piece_cache(cache_input, dp_limit)?;
    cp.pieces_generated = raw_count;
    cp.unique_cache_keys = unique_keys;
    cp.pairs_checked += ring_checked;

    // Sort cache by (k, order, |R| ascending) and log bucket summary + smallest |R| per order.
    cache.sort_by_key(|c| (c.key.num_legs, c.key.order, c.rel.len()));
    let mut bucket_summary: BTreeMap<(usize, usize), (usize, usize)> = BTreeMap::new();
    for c in &cache {
        let entry = bucket_summary
            .entry((c.key.num_legs, c.key.order))
            .or_insert((0, usize::MAX));
        entry.0 += 1;
        entry.1 = entry.1.min(c.rel.len());
    }
    println!(
        "[phase 1] cache ready: raw={raw_count}, unique_keys={unique_keys}, after_dominance_prune={kept_keys} ({:.2}s)",
        start.elapsed().as_secs_f64()
    );
    for ((k, ord), (cnt, min_r)) in &bucket_summary {
        println!("  {k}-pole order {ord:>2}: {cnt:>3} kept, min |R|={min_r}");
    }

    // Track best (smallest) relation overlaps across static and stochastic phases.
    let mut min_overlap_4 = usize::MAX;
    let mut min_overlap_5 = usize::MAX;
    let mut best_tag_4 = String::new();
    let mut best_tag_5 = String::new();
    let mut pairs_checked = cp.pairs_checked;
    let mut girth5_pairs = cp.girth5_pairs;

    // Group indices by (k, order).
    let mut by_ko: BTreeMap<(usize, usize), Vec<usize>> = BTreeMap::new();
    for (idx, c) in cache.iter().enumerate() {
        by_ko.entry((c.key.num_legs, c.key.order)).or_default().push(idx);
    }

    let perms4 = all_permutations(4);
    let perms5 = all_permutations(5);
    let mut time_up = false;

    println!("[phase 2] static cross-product pairing for order {target_order}...");
    for k in [4usize, 5usize] {
        if pole_k.is_some() && pole_k != Some(k) {
            continue;
        }
        let perms = if k == 4 { &perms4 } else { &perms5 };
        let orders: Vec<usize> = by_ko
            .keys()
            .filter(|&&(kk, _)| kk == k)
            .map(|&(_, o)| o)
            .collect();
        for &na in &orders {
            if na > target_order {
                continue;
            }
            let nb = target_order - na;
            if nb < na {
                continue;
            }
            let (Some(la), Some(lb)) = (by_ko.get(&(k, na)), by_ko.get(&(k, nb))) else {
                continue;
            };
            for (pos_a, &ia) in la.iter().enumerate() {
                if start.elapsed().as_secs() >= time_limit_secs {
                    time_up = true;
                    break;
                }
                let start_b = if na == nb { pos_a } else { 0 };
                let pa = &cache[ia];
                for &ib in &lb[start_b..] {
                    let pb = &cache[ib];
                    for perm in perms {
                        pairs_checked += 1;
                        if !leg_distances_allow_girth5(&pa.piece, &pb.piece, perm) {
                            continue;
                        }
                        girth5_pairs += 1;
                        let cur_best = if k == 4 { min_overlap_4 } else { min_overlap_5 };
                        let stop_at = if cur_best == usize::MAX {
                            0
                        } else {
                            cur_best
                        };
                        let ov = relations_overlap_fast(&pa.rel, &pb.bits, perm, &FourCover, stop_at);
                        if ov < cur_best {
                            let tag = format!("{}+{}", pa.piece.name, pb.piece.name);
                            if k == 4 {
                                min_overlap_4 = ov;
                                best_tag_4 = tag.clone();
                            } else {
                                min_overlap_5 = ov;
                                best_tag_5 = tag.clone();
                            }
                            if ov == 0 {
                                if let Some(g) = glue_pieces(&pa.piece, &pb.piece, perm) {
                                    check_and_record_witness(&g, target_order, &out_dir, &tag, &mut cp)?;
                                }
                            }
                        }
                    }
                }
            }
            if time_up {
                break;
            }
        }
    }

    println!(
        "[phase 2] done ({:.2}s): pairs={pairs_checked}, girth5_pairs={girth5_pairs}, \
         min_ov4={}, min_ov5={}, witnesses={}",
        start.elapsed().as_secs_f64(),
        overlap_text(min_overlap_4, &best_tag_4),
        overlap_text(min_overlap_5, &best_tag_5),
        cp.witnesses_found.len()
    );

    cp.pairs_checked = pairs_checked;
    cp.girth5_pairs = girth5_pairs;
    cp.elapsed_secs = start.elapsed().as_secs();
    cp.save(&cp_path)?;

    // Phase 3: parallel stochastic exploration (up to `threads` <= 4) generating fresh girth>=5
    // 4-poles (orders 10..20) and 5-poles (orders 15..19) and testing against the shared partner cache.
    if !time_up && start.elapsed().as_secs() < time_limit_secs {
        println!(
            "[phase 3] stochastic parallel exploration with {threads} thread(s) until {time_limit_secs}s..."
        );
        let base_graphs: Vec<(String, BitGraph)> = {
            let mut v = Vec::new();
            for &n in &[12usize, 14, 16, 18, 20, 22] {
                if let Some(g) = random_girth5_cubic(n, 9100 + n as u64 * 41, 20_000) {
                    v.push((format!("g{n}"), g));
                }
            }
            v.push(("Petersen".into(), petersen()));
            let (b1, b2) = blanusa_snarks();
            v.push(("B1".into(), b1));
            v.push(("B2".into(), b2));
            v.push(("J5".into(), flower_snark(5)));
            v
        };

        struct SharedStats {
            pairs_checked: u64,
            girth5_pairs: u64,
            pieces_generated: usize,
            new_unique_keys: usize,
            min_ov4: usize,
            min_ov5: usize,
            best_tag4: String,
            best_tag5: String,
            seen_keys: HashMap<PieceCacheKey, usize>,
            tight_additions: Vec<CachedPiece>,
            witness_count: usize,
            cp: Checkpoint,
        }

        let mut init_seen = HashMap::new();
        for (idx, c) in cache.iter().enumerate() {
            init_seen.insert(c.key.clone(), idx);
        }
        let shared = Arc::new(Mutex::new(SharedStats {
            pairs_checked,
            girth5_pairs,
            pieces_generated: raw_count,
            new_unique_keys: 0,
            min_ov4: min_overlap_4,
            min_ov5: min_overlap_5,
            best_tag4: best_tag_4.clone(),
            best_tag5: best_tag_5.clone(),
            seen_keys: init_seen,
            tight_additions: Vec::new(),
            witness_count: cp.witnesses_found.len(),
            cp: cp.clone(),
        }));
        let cache_arc = Arc::new(cache);
        let by_ko_arc = Arc::new(by_ko);
        let base_arc = Arc::new(base_graphs);
        let stop_flag = Arc::new(AtomicBool::new(false));
        let perms4_arc = Arc::new(perms4);
        let perms5_arc = Arc::new(perms5);
        let cp_path_arc = Arc::new(cp_path.clone());
        let out_dir_arc = Arc::new(out_dir.clone());

        thread::scope(|scope| {
            let mut handles = Vec::new();
            for tid in 0..threads {
                let shared = Arc::clone(&shared);
                let cache_ref = Arc::clone(&cache_arc);
                let by_ko_ref = Arc::clone(&by_ko_arc);
                let base_ref = Arc::clone(&base_arc);
                let stop_ref = Arc::clone(&stop_flag);
                let p4_ref = Arc::clone(&perms4_arc);
                let p5_ref = Arc::clone(&perms5_arc);
                let out_ref = Arc::clone(&out_dir_arc);

                handles.push(scope.spawn(move || {
                    let mut rng = Rng::new(seed ^ ((tid as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)));
                    let mut local_pairs = 0u64;
                    let mut local_g5 = 0u64;
                    let mut local_pieces = 0usize;
                    let mut local_new_keys = 0usize;
                    let mut local_min4 = usize::MAX;
                    let mut local_min5 = usize::MAX;
                    let mut local_tag4 = String::new();
                    let mut local_tag5 = String::new();
                    // Keep a small per-thread pool of tight 4-poles (especially 14v, 16v, 18v, 20v)
                    // to also mutate/cross-test against base partners.
                    let mut cur_graphs: Vec<(String, BitGraph)> = base_ref.to_vec();
                    let mut iter = 0u64;

                    while !stop_ref.load(Ordering::Relaxed) {
                        iter += 1;
                        // Weighted choice of graph size: prefer 16v (gives 14v 4-pole to pair with W34-26v!)
                        // and 18v..22v (gives 16v..22v 4-poles and 15v..19v 5-poles).
                        let gi = match rng.next_usize(10) {
                            0..=3 => cur_graphs.iter().position(|(nm, g)| g.n() == 16 && !nm.is_empty()).unwrap_or(0),
                            _ => rng.next_usize(cur_graphs.len()),
                        };
                        let (base_name, base_g) = cur_graphs[gi].clone();
                        let steps = 40 + rng.next_usize(120);
                        let Some(g) = mutate_girth5_cubic(&base_g, &mut rng, steps) else {
                            continue;
                        };
                        // Occasionally refresh the walking state to explore broadly.
                        if iter % 8 == 0 && g.n() <= 24 {
                            cur_graphs[gi] = (base_name.clone(), g.clone());
                        }
                        let edges = g.edge_list();
                        if edges.is_empty() {
                            continue;
                        }
                        // Pick 4-pole via removing a random adjacent pair (if allowed and partner exists).
                        let mut cands: Vec<Piece> = Vec::new();
                        if pole_k.is_none() || pole_k == Some(4) {
                            let e = edges[rng.next_usize(edges.len())];
                            let p_order = g.n().saturating_sub(2);
                            if by_ko_ref.contains_key(&(4, target_order.saturating_sub(p_order))) {
                                if let Ok(p) = make_piece_remove_vertices(
                                    &g,
                                    &[e.0, e.1],
                                    &format!("mut_{base_name}_t{tid}_{iter}"),
                                    &base_name,
                                ) {
                                    if p.k() == 4 {
                                        cands.push(p);
                                    }
                                }
                            }
                            // Also 2 non-adjacent edges -> order g.n() 4-pole!
                            if by_ko_ref.contains_key(&(4, target_order.saturating_sub(g.n()))) && edges.len() >= 4 {
                                let e1 = edges[rng.next_usize(edges.len())];
                                if let Some(&e2) = edges.iter().find(|&&ex| {
                                    ex.0 != e1.0 && ex.0 != e1.1 && ex.1 != e1.0 && ex.1 != e1.1
                                }) {
                                    if let Ok(p) = make_piece_remove_edges(
                                        &g,
                                        &[e1, e2],
                                        &format!("mut2e_{base_name}_t{tid}_{iter}"),
                                        &base_name,
                                    ) {
                                        if p.k() == 4 {
                                            cands.push(p);
                                        }
                                    }
                                }
                            }
                        }
                        if pole_k.is_none() || pole_k == Some(5) {
                            let p_order = g.n().saturating_sub(3);
                            if by_ko_ref.contains_key(&(5, target_order.saturating_sub(p_order))) {
                                let v = rng.next_usize(g.n());
                                let nbrs: Vec<usize> = (0..g.n()).filter(|&u| g.has_edge(v, u)).collect();
                                if nbrs.len() >= 2 {
                                    let u = nbrs[0];
                                    let w = nbrs[1];
                                    if let Ok(p) = make_piece_remove_vertices(
                                        &g,
                                        &[u, v, w],
                                        &format!("mutp3_{base_name}_t{tid}_{iter}"),
                                        &base_name,
                                    ) {
                                        if p.k() == 5 {
                                            cands.push(p);
                                        }
                                    }
                                }
                            }
                        }

                        for p in cands {
                            if stop_ref.load(Ordering::Relaxed) {
                                break;
                            }
                            local_pieces += 1;
                            let Ok(cp_piece) = build_cached_piece(p, dp_limit) else {
                                continue;
                            };
                            let k = cp_piece.key.num_legs;
                            let partner_ord = match target_order.checked_sub(cp_piece.key.order) {
                                Some(po) => po,
                                None => continue,
                            };
                            let Some(partners) = by_ko_ref.get(&(k, partner_ord)) else {
                                continue;
                            };
                            let is_new = {
                                let mut st = shared.lock().unwrap();
                                if !st.seen_keys.contains_key(&cp_piece.key) {
                                    st.seen_keys.insert(cp_piece.key.clone(), usize::MAX);
                                    if cp_piece.rel.len() <= 400 && st.tight_additions.len() < 512 {
                                        st.tight_additions.push(cp_piece.clone());
                                    }
                                    true
                                } else {
                                    false
                                }
                            };
                            if !is_new {
                                continue;
                            }
                            local_new_keys += 1;
                            let perms = if k == 4 { &*p4_ref } else { &*p5_ref };
                            for &pid in partners {
                                let pb = &cache_ref[pid];
                                for perm in perms {
                                    local_pairs += 1;
                                    if !leg_distances_allow_girth5(&cp_piece.piece, &pb.piece, perm) {
                                        continue;
                                    }
                                    local_g5 += 1;
                                    let cur_best = if k == 4 { local_min4 } else { local_min5 };
                                    let stop_at = if cur_best == usize::MAX { 0 } else { cur_best };
                                    let ov = relations_overlap_fast(
                                        &cp_piece.rel,
                                        &pb.bits,
                                        perm,
                                        &FourCover,
                                        stop_at,
                                    );
                                    if ov < cur_best {
                                        let tag = format!("{}+{}", cp_piece.piece.name, pb.piece.name);
                                        if k == 4 {
                                            local_min4 = ov;
                                            local_tag4 = tag.clone();
                                        } else {
                                            local_min5 = ov;
                                            local_tag5 = tag.clone();
                                        }
                                        if ov == 0 {
                                            if let Some(gg) = glue_pieces(&cp_piece.piece, &pb.piece, perm) {
                                                let mut st = shared.lock().unwrap();
                                                if let Ok(true) = check_and_record_witness(
                                                    &gg,
                                                    target_order,
                                                    &out_ref,
                                                    &tag,
                                                    &mut st.cp,
                                                ) {
                                                    st.witness_count = st.cp.witnesses_found.len();
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }

                        // Periodically flush thread-local counters.
                        if iter % 32 == 0 {
                            let mut st = shared.lock().unwrap();
                            st.pairs_checked += local_pairs;
                            st.girth5_pairs += local_g5;
                            st.pieces_generated += local_pieces;
                            st.new_unique_keys += local_new_keys;
                            local_pairs = 0;
                            local_g5 = 0;
                            local_pieces = 0;
                            local_new_keys = 0;
                            if local_min4 < st.min_ov4 {
                                st.min_ov4 = local_min4;
                                st.best_tag4 = local_tag4.clone();
                            }
                            if local_min5 < st.min_ov5 {
                                st.min_ov5 = local_min5;
                                st.best_tag5 = local_tag5.clone();
                            }
                        }
                    }

                    let mut st = shared.lock().unwrap();
                    st.pairs_checked += local_pairs;
                    st.girth5_pairs += local_g5;
                    st.pieces_generated += local_pieces;
                    st.new_unique_keys += local_new_keys;
                    if local_min4 < st.min_ov4 {
                        st.min_ov4 = local_min4;
                        st.best_tag4 = local_tag4;
                    }
                    if local_min5 < st.min_ov5 {
                        st.min_ov5 = local_min5;
                        st.best_tag5 = local_tag5;
                    }
                }));
            }

            // Monitor loop: checkpoint every `checkpoint_interval_secs` until time limit.
            let mut last_cp = Instant::now();
            while start.elapsed().as_secs() < time_limit_secs {
                let rem = time_limit_secs.saturating_sub(start.elapsed().as_secs());
                thread::sleep(std::time::Duration::from_secs(rem.min(5)));
                if last_cp.elapsed().as_secs() >= checkpoint_interval_secs {
                    let mut st = shared.lock().unwrap();
                    st.cp.elapsed_secs = start.elapsed().as_secs();
                    st.cp.pieces_generated = st.pieces_generated;
                    st.cp.unique_cache_keys = unique_keys + st.new_unique_keys;
                    st.cp.pairs_checked = st.pairs_checked;
                    st.cp.girth5_pairs = st.girth5_pairs;
                    let _ = st.cp.save(&cp_path_arc);
                    println!(
                        "[checkpoint {:>4}s] pieces={}, unique_keys={}, pairs={}, g5_pairs={}, \
                         min_ov4={}, min_ov5={}, tight_new={}, witnesses={}",
                        st.cp.elapsed_secs,
                        st.cp.pieces_generated,
                        st.cp.unique_cache_keys,
                        st.cp.pairs_checked,
                        st.cp.girth5_pairs,
                        overlap_text(st.min_ov4, &st.best_tag4),
                        overlap_text(st.min_ov5, &st.best_tag5),
                        st.tight_additions.len(),
                        st.witness_count,
                    );
                    last_cp = Instant::now();
                }
            }
            stop_flag.store(true, Ordering::Relaxed);
            for h in handles {
                let _ = h.join();
            }
        });

        let st = shared.lock().unwrap();
        cp = st.cp.clone();
        cp.pieces_generated = st.pieces_generated;
        cp.unique_cache_keys = unique_keys + st.new_unique_keys;
        cp.pairs_checked = st.pairs_checked;
        cp.girth5_pairs = st.girth5_pairs;
        min_overlap_4 = st.min_ov4;
        min_overlap_5 = st.min_ov5;
        best_tag_4 = st.best_tag4.clone();
        best_tag_5 = st.best_tag5.clone();
        time_up = true;
    }

    cp.elapsed_secs = start.elapsed().as_secs();
    cp.save(&cp_path)?;

    let summary = format!(
        "{DISCLAIMER}\n\
         Search {}\n\
         order={target_order}, k={}, threads={threads}, seed={seed}, elapsed={}s\n\
         pieces_generated={}, unique_cache_keys={}, static_kept_after_prune={kept_keys}\n\
         pairs_checked={}, girth5_pairs={}\n\
         min_overlap_4={}\n\
         min_overlap_5={}\n\
         witnesses_found={}\n\
         checkpoint={}\n",
        if time_up { "TIME_LIMIT" } else { "COMPLETED" },
        match pole_k {
            None => "4+5".to_string(),
            Some(k) => k.to_string(),
        },
        cp.elapsed_secs,
        cp.pieces_generated,
        cp.unique_cache_keys,
        cp.pairs_checked,
        cp.girth5_pairs,
        overlap_text(min_overlap_4, &best_tag_4),
        overlap_text(min_overlap_5, &best_tag_5),
        cp.witnesses_found.len(),
        cp_path.display()
    );
    let summary_path = out_dir.join("summary.txt");
    fs::write(&summary_path, &summary).map_err(|e| format!("write summary: {e}"))?;
    print!("{summary}");
    Ok(())
}

fn cmd_self_test() -> Result<(), String> {
    println!("{DISCLAIMER}");
    let t0 = Instant::now();

    // 1. Known snarks and non-snarks.
    let pet = petersen();
    let pet_rep = verify_graph(&pet);
    assert!(pet_rep.is_snark, "Petersen must pass snark checks");
    assert_eq!(pet_rep.girth, Some(5));

    let j5 = flower_snark(5);
    let j5_g6 = decode_graph6::<u128>(FLOWER_J5_G6)?;
    assert!(are_isomorphic(&j5, &j5_g6), "J5 construction must be isomorphic to g6");
    let j5_rep = verify_graph(&j5);
    assert!(j5_rep.is_snark, "Flower J5 must pass snark checks");
    assert_eq!(j5_rep.girth, Some(5));

    let j7 = flower_snark(7);
    let j7_rep = verify_graph(&j7);
    assert_eq!(j7_rep.order, 28);
    assert!(j7_rep.is_snark, "Flower J7 must pass snark checks");
    assert_eq!(j7_rep.girth, Some(6));

    let (b1, b2) = blanusa_snarks();
    assert!(verify_graph(&b1).is_snark, "Blanusa 1 must pass snark checks");
    assert!(verify_graph(&b2).is_snark, "Blanusa 2 must pass snark checks");
    assert_ne!(b1, b2, "Blanusa 1 and 2 must be distinct");

    let loups = loupekine_snarks();
    assert!(!loups.is_empty(), "should construct at least one Loupekine snark");
    for (name, g) in &loups {
        assert_eq!(g.n(), 22, "{name} order should be 22");
        assert!(verify_graph(g).is_snark, "{name} must pass snark checks");
    }

    let tz = tietze();
    let tz_rep = verify_graph(&tz);
    assert_eq!(tz_rep.order, 12);
    assert_eq!(tz_rep.girth, Some(3));
    assert!(!tz_rep.girth_ge_5, "Tietze has a triangle so must fail girth>=5");
    assert_eq!(tz_rep.chi_prime, 4);

    let k = k33();
    let k_rep = verify_graph(&k);
    assert_eq!(k_rep.girth, Some(4));
    assert_eq!(k_rep.chi_prime, 3);
    assert!(!k_rep.is_snark);

    let hw = heawood();
    let hw_rep = verify_graph(&hw);
    assert_eq!(hw_rep.order, 14);
    assert_eq!(hw_rep.girth, Some(6));
    assert_eq!(hw_rep.chi_prime, 3);

    // 2. W34 and order-42 constructions.
    let w = w34();
    let w_rep = verify_graph(&w);
    assert_eq!(w_rep.order, 34);
    assert_eq!(w_rep.edges, 51);
    assert!(w_rep.passes_structural_gates(), "W34 must pass all structural checks");

    let w_built = build_w34_from_pieces()?;
    let w_built_rep = verify_graph(&w_built);
    assert_eq!(w_built_rep.order, 34);
    assert_eq!(w_built_rep.edges, 51);
    assert!(
        w_built_rep.passes_structural_gates(),
        "rebuilt W34 must pass all structural checks"
    );
    assert!(
        are_isomorphic(&w, &w_built),
        "rebuilt W34 must be isomorphic to canonical W34"
    );

    let g42 = build_order42_from_pieces()?;
    let g42_rep = verify_graph(&g42);
    assert_eq!(g42_rep.order, 42);
    assert_eq!(g42_rep.edges, 63);
    assert!(
        g42_rep.passes_structural_gates(),
        "order-42 graph must pass all structural checks"
    );

    // 3. Cyclic 3-edge-cut detection: build a cubic graph by joining two (K4 - v) / (Petersen - v)
    //    across 3 edges.
    let pet_v = make_piece_remove_vertices(&pet, &[0], "pet-v", "pet")?;
    assert_eq!(pet_v.k(), 3);
    let glued_c3 = glue_pieces(&pet_v, &pet_v, &[0, 1, 2]).expect("glue two 3-poles");
    assert_eq!(glued_c3.n(), 18);
    assert!(is_cubic(&glued_c3));
    assert!(is_bridgeless(&glued_c3));
    assert_eq!(glued_c3.girth(), Some(5));
    let cut3 = find_cyclic_edge_cut_le_3(&glued_c3).expect("must detect cyclic 3-edge-cut");
    assert_eq!(cut3.len(), 3, "expected cut of size 3, got {:?}", cut3);
    assert!(!is_cyclically_4_edge_connected(&glued_c3));

    // 4. Cyclic 2-edge-cut detection: join two (Petersen - edge) across 2 edges.
    let pet_e = make_piece_remove_edges(&pet, &[(0, 1)], "pet-e", "pet")?;
    assert_eq!(pet_e.k(), 2);
    let glued_c2 = glue_pieces(&pet_e, &pet_e, &[0, 1]).expect("glue two 2-poles");
    assert_eq!(glued_c2.n(), 20);
    assert!(is_cubic(&glued_c2));
    assert!(is_bridgeless(&glued_c2));
    let cut2 = find_cyclic_edge_cut_le_3(&glued_c2).expect("must detect cyclic 2-edge-cut");
    assert_eq!(cut2.len(), 2, "expected cut of size 2, got {:?}", cut2);

    // 5. Pairwise leg distance check & girth-5 filter.
    let p_adj = make_piece_remove_vertices(&pet, &[0, 1], "pet-adj", "pet")?;
    assert_eq!(p_adj.k(), 4);
    assert!(p_adj.parity_ok());
    let flat = p_adj.flat_dists();
    assert_eq!(flat.len(), 6);
    assert!(flat.iter().all(|&d| d <= DIST_CAP));
    assert!(
        flat.iter().all(|&d| d >= 2),
        "Petersen has girth 5 so legs of (Petersen - adj pair) are pairwise at distance >= 2: {flat:?}"
    );
    // Deleting two vertices at distance 2 (0 and 2, sharing neighbor 1) gives a leg pair at distance 0.
    let nbr0: Vec<usize> = (0..10).filter(|&v| pet.has_edge(0, v)).collect();
    let p_d2 = make_piece_remove_vertices(&pet, &[nbr0[0], nbr0[1]], "pet-d2", "pet")?;
    assert!(
        p_d2.flat_dists().iter().any(|&d| d == 0),
        "two legs share vertex 0 -> dist 0"
    );
    // Gluing p_d2 (a 6-pole) to itself with identity matching puts dist-0 legs opposite dist-0 legs -> parallel edge!
    assert!(!leg_distances_allow_girth5(&p_d2, &p_d2, &[0, 1, 2, 3, 4, 5]));

    // 6. Canonical relation & cache key helpers.
    let rel_a = vec![pack_tuple(&[0, 1, 2, 3], 10), pack_tuple(&[3, 2, 1, 0], 10)];
    let rel_b = vec![pack_tuple(&[0, 1, 2, 3], 10)];
    let (ka, _) = canonicalize_piece_key(8, 4, &p_adj.leg_dists, &rel_a, 10);
    let (kb, _) = canonicalize_piece_key(8, 4, &p_adj.leg_dists, &rel_b, 10);
    assert_eq!(ka.order, 8);
    assert_eq!(ka.num_legs, 4);
    assert_eq!(ka.leg_dists.len(), 6);
    assert!(sorted_is_subset(&rel_b, &rel_a));
    assert!(!sorted_is_subset(&rel_a, &rel_b));
    let raw_ka = PieceCacheKey {
        order: 8,
        num_legs: 4,
        leg_dists: p_adj.flat_dists(),
        canon_relation: rel_a.clone(),
    };
    let raw_kb = PieceCacheKey {
        order: 8,
        num_legs: 4,
        leg_dists: p_adj.flat_dists(),
        canon_relation: rel_b.clone(),
    };
    assert!(dominates_aligned(&raw_kb, &raw_ka));
    assert!(!dominates_aligned(&raw_ka, &raw_kb));
    // Verify relation incompatibility helper.
    assert!(!relations_incompatible(&rel_a, &rel_b, &[0, 1, 2, 3], 4, 10));
    let rel_c = vec![pack_tuple(&[4, 5, 6, 7], 10)];
    assert!(relations_incompatible(&rel_a, &rel_c, &[0, 1, 2, 3], 4, 10));
    let _ = (ka, kb);

    // 7. Checkpoint round-trip in scratch dir.
    let tmp_cp = PathBuf::from("target/swarm/search/selftest_checkpoint.txt");
    let mut cp = Checkpoint::new(40, 4, 12345);
    cp.pieces_generated = 42;
    cp.unique_cache_keys = 17;
    cp.pairs_checked = 999;
    cp.girth5_pairs = 123;
    cp.witnesses_found.push(PETERSEN_G6.to_string());
    cp.save(&tmp_cp)?;
    let cp2 = Checkpoint::load(&tmp_cp)?;
    assert_eq!(cp2.target_order, 40);
    assert_eq!(cp2.seed, 12345);
    assert_eq!(cp2.pairs_checked, 999);
    assert_eq!(cp2.witnesses_found, vec![PETERSEN_G6.to_string()]);
    let _ = fs::remove_file(&tmp_cp);

    // 8. Piece generation & multipole relation cache smoke test.
    let pcs = generate_pieces(Some(4), 16, 6);
    assert!(!pcs.is_empty(), "piece generator should emit pieces");
    for p in &pcs {
        assert_eq!(p.k(), 4);
        assert!(p.parity_ok());
        if let Some(gv) = p.internal_girth() {
            assert!(gv >= 5);
        }
    }
    let (cached, unique_k, kept_k) = build_piece_cache(pcs.clone(), CACHE_DP_LIMIT)?;
    assert!(unique_k > 0 && kept_k > 0 && kept_k <= unique_k);
    assert_eq!(cached.len(), kept_k);

    // 9. Exact W34 rediscovery check on Petersen - adj pair & W34 4-cut.
    let mp_pet = Multipole::from_graph(&pet)?;
    assert!(close_multipole(&mp_pet, &FourCover)?.is_zero());
    let mp_p_adj = piece_to_multipole(&p_adj)?;
    let r_p_adj = multipole::relation(&mp_p_adj, &FourCover, true)?;
    assert_eq!(r_p_adj.len(), 412);
    assert_eq!(r_p_adj.total_count().unwrap().to_string(), "876");

    println!(
        "self-test PASSED in {:.2} ms ({} base 4-poles -> {} unique -> {} after dominance prune, \
         all structural/cut/distance/cache/checkpoint/multipole checks OK)",
        t0.elapsed().as_secs_f64() * 1e3,
        pcs.len(),
        unique_k,
        kept_k
    );
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || args.iter().any(|a| a == "--help" || a == "-h") {
        print_help();
        return;
    }
    let res = match args[0].as_str() {
        "help" => {
            print_help();
            Ok(())
        }
        "pieces" => cmd_pieces(&args[1..]),
        "w34-check" => cmd_w34_check(),
        "verify" => cmd_verify(&args[1..]),
        "search" => cmd_search(&args[1..]),
        "self-test" => cmd_self_test(),
        other => Err(format!("unknown subcommand '{other}'. Run with --help.")),
    };
    if let Err(e) = res {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}
