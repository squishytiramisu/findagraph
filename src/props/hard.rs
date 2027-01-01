//! NP-hard, matching/covering, coloring, domination, minor, and forbidden-subgraph
//! graph properties on `BitGraph` in pure Rust `std`.

use crate::graph::bits::Bits;
use crate::cat::functor::complement;
use crate::graph::Graph;
use crate::props::invariants::{
    domination_number, feedback_vertex_set_size, max_matching_size, min_vertex_cover_size,
};
use crate::props::structural::is_chordal;
use crate::props::edge_coloring::{chromatic_index, is_bridgeless};
use crate::props::topology::{is_k_vertex_connected, is_planar};
use crate::props::cliques::{chromatic_number, clique_number, has_clique_of_size, independence_number, num_noncritical_edges};

pub const HARD_PROPERTIES: &[&str] = &[
    // Numeric (19)
    "clique_number",
    "independence_number",
    "chromatic_number",
    "chromatic_index",
    "max_matching_size",
    "min_vertex_cover_size",
    "min_edge_cover_size",
    "domination_number",
    "feedback_vertex_set_size",
    "vertex_connectivity",
    "edge_connectivity",
    "complement_clique_number",
    "complement_independence_number",
    "complement_chromatic_number",
    "nordhaus_gaddum_sum",
    "nordhaus_gaddum_prod",
    "matching_deficiency",
    "independence_ratio",
    "num_noncritical_edges",
    // Boolean (16)
    "is_class_1",
    "is_class_2",
    "is_snark",
    "has_perfect_matching",
    "is_outerplanar",
    "is_series_parallel",
    "is_k5_subgraph_free",
    "is_k33_subgraph_free",
    "is_diamond_free",
    "is_bull_free",
    "is_paw_free",
    "is_c5_free",
    "is_p4_free",
    "is_gem_free",
    "is_co_bipartite",
    "is_perfect_small",
];

/// Exact vertex connectivity `κ(G)` (using `is_k_vertex_connected` up to `δ(G)`).
fn vertex_connectivity<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    if n <= 1 || !g.is_connected() {
        return 0;
    }
    let min_deg = g.degrees().into_iter().min().unwrap_or(0);
    if min_deg == n - 1 {
        return n - 1;
    }
    let mut k = 0usize;
    for cand in 1..=min_deg {
        if is_k_vertex_connected(g, cand) {
            k = cand;
        } else {
            break;
        }
    }
    k
}

/// Exact edge connectivity `λ(G)` via Edmonds–Karp max-flow with bitset BFS and early cutoff.
fn edge_connectivity<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    if n <= 1 || !g.is_connected() {
        return 0;
    }
    let mut best = (0..n).map(|u| g.degree(u)).min().unwrap_or(0);
    let mut orig_adj = vec![B::ZERO; n];
    for u in 0..n {
        orig_adj[u] = g.row(u);
    }
    let mut cap = vec![0i32; n * n];
    let mut res_adj = vec![B::ZERO; n];
    let mut parent = vec![usize::MAX; n];
    let mut queue = Vec::with_capacity(n);

    for t in 1..n {
        cap.fill(0);
        for u in 0..n {
            let mut mask = orig_adj[u];
            res_adj[u] = mask;
            let row = u * n;
            while mask != B::ZERO {
                let v = mask.trailing_zeros() as usize;
                cap[row + v] = 1;
                mask.clear_lowest();
            }
        }
        let flow = st_edge_max_flow_fast(n, 0, t, best, &mut cap, &mut res_adj, &mut parent, &mut queue);
        if flow < best {
            best = flow;
            if best == 1 {
                break;
            }
        }
    }
    best
}

#[allow(clippy::too_many_arguments)]
fn st_edge_max_flow_fast<B: Bits>(
    n: usize,
    s: usize,
    t: usize,
    limit: usize,
    cap: &mut [i32],
    res_adj: &mut [B],
    parent: &mut [usize],
    queue: &mut Vec<usize>,
) -> usize {
    let mut flow = 0usize;
    let s_bit = B::bit(s);

    while flow < limit {
        queue.clear();
        queue.push(s);
        parent[s] = s;
        let mut visited = s_bit;
        let mut head = 0usize;
        let mut found = false;

        while head < queue.len() {
            let u = queue[head];
            head += 1;
            let mut mask = res_adj[u] & !visited;
            while mask != B::ZERO {
                let v = mask.trailing_zeros() as usize;
                mask.clear_lowest();
                parent[v] = u;
                visited |= B::bit(v);
                if v == t {
                    found = true;
                    break;
                }
                queue.push(v);
            }
            if found {
                break;
            }
        }

        if !found {
            break;
        }

        let mut v = t;
        while v != s {
            let u = parent[v];
            let uv = u * n + v;
            let vu = v * n + u;
            cap[uv] -= 1;
            if cap[uv] == 0 {
                res_adj[u] &= !B::bit(v);
            }
            if cap[vu] == 0 {
                res_adj[v] |= B::bit(u);
            }
            cap[vu] += 1;
            v = u;
        }
        flow += 1;
    }

    flow
}

/// Exact outerplanarity check: `G` is outerplanar iff `G + K_1` (apex connected to all) is planar.
fn is_outerplanar<B: Bits>(g: &Graph<B>) -> Option<bool> {
    let n = g.n();
    if n <= 3 {
        return Some(true);
    }
    if n < B::CAPACITY {
        Some(is_planar(&with_apex::<B, B>(g)))
    } else if n < B::Wider::CAPACITY {
        Some(is_planar(&with_apex::<B, B::Wider>(g)))
    } else {
        None
    }
}

/// `G + K_1`: a copy of `g` with an extra vertex adjacent to all others.
fn with_apex<B: Bits, W: Bits>(g: &Graph<B>) -> Graph<W> {
    let n = g.n();
    let mut apex = Graph::empty(n + 1);
    for (u, v) in g.edge_list() {
        apex.add_edge(u, v);
    }
    for u in 0..n {
        apex.add_edge(u, n);
    }
    apex
}

/// Exact series-parallel (`K_4`-minor-free) check via O(n) work-stack degree-0/1 removal
/// and degree-2 suppression.
fn is_series_parallel<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n <= 3 {
        return true;
    }
    let mut adj = vec![B::ZERO; n];
    let mut rem = B::first(n);
    let mut stack = Vec::with_capacity(n);
    for u in 0..n {
        let r = g.row(u);
        adj[u] = r;
        if r.count_ones() <= 2 {
            stack.push(u);
        }
    }

    while let Some(u) = stack.pop() {
        let u_bit = B::bit(u);
        if (rem & u_bit) == B::ZERO {
            continue;
        }
        let nbrs = adj[u];
        let d = nbrs.count_ones();
        if d > 2 {
            continue;
        }
        rem &= !u_bit;
        adj[u] = B::ZERO;
        if d == 1 {
            let v = nbrs.trailing_zeros() as usize;
            adj[v] &= !u_bit;
            if adj[v].count_ones() <= 2 {
                stack.push(v);
            }
        } else if d == 2 {
            let a = nbrs.trailing_zeros() as usize;
            let b = (nbrs & !B::bit(a)).trailing_zeros() as usize;
            adj[a] = (adj[a] & !u_bit) | B::bit(b);
            adj[b] = (adj[b] & !u_bit) | B::bit(a);
            if adj[a].count_ones() <= 2 {
                stack.push(a);
            }
            if adj[b].count_ones() <= 2 {
                stack.push(b);
            }
        }
    }

    rem == B::ZERO
}

/// Exact check for whether `G` contains `K_{3,3}` as a (not necessarily induced) subgraph.
fn has_k33_subgraph<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n < 6 {
        return false;
    }
    let degs = g.degrees();
    let cand: Vec<usize> = (0..n).filter(|&u| degs[u] >= 3).collect();
    if cand.len() < 6 {
        return false;
    }
    for i in 0..cand.len() {
        let a = cand[i];
        let ra = g.row(a);
        for j in (i + 1)..cand.len() {
            let b = cand[j];
            let rab = ra & g.row(b);
            if rab.count_ones() < 3 {
                continue;
            }
            for k in (j + 1)..cand.len() {
                let c = cand[k];
                let mut common = rab & g.row(c);
                // Exclude {a, b, c} themselves from the opposite part.
                common &= !(B::bit(a) | B::bit(b) | B::bit(c));
                if common.count_ones() >= 3 {
                    return true;
                }
            }
        }
    }
    false
}

/// Induced diamond (`K_4 - e`): 4 vertices with 5 edges.
fn has_induced_diamond<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n < 4 {
        return false;
    }
    // Two triangles sharing an edge (u, v) whose opposite vertices a, b are non-adjacent.
    for u in 0..n {
        let ru = g.row(u);
        if ru.count_ones() < 3 {
            continue;
        }
        for v in (u + 1)..n {
            if !g.has_edge(u, v) {
                continue;
            }
            let common = ru & g.row(v);
            if common.count_ones() < 2 {
                continue;
            }
            let mut m1 = common;
            while m1 != B::ZERO {
                let a = m1.trailing_zeros() as usize;
                let mut m2 = m1.without_lowest();
                while m2 != B::ZERO {
                    let b = m2.trailing_zeros() as usize;
                    if !g.has_edge(a, b) {
                        return true;
                    }
                    m2.clear_lowest();
                }
                m1.clear_lowest();
            }
        }
    }
    false
}

/// Induced paw: triangle (a, b, c) plus a leaf d adjacent only to c.
fn has_induced_paw<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n < 4 {
        return false;
    }
    for c in 0..n {
        let rc = g.row(c);
        if rc.count_ones() < 3 {
            continue;
        }
        let mut ma = rc;
        while ma != B::ZERO {
            let a = ma.trailing_zeros() as usize;
            let mut mb = ma.without_lowest();
            while mb != B::ZERO {
                let b = mb.trailing_zeros() as usize;
                if g.has_edge(a, b) {
                    // Find d adjacent to c but neither a nor b.
                    let leaves = rc & !g.row(a) & !g.row(b) & !(B::bit(a) | B::bit(b));
                    if leaves != B::ZERO {
                        return true;
                    }
                }
                mb.clear_lowest();
            }
            ma.clear_lowest();
        }
    }
    false
}

/// Induced `P_4`: path `a - b - c - d` with no chords.
fn has_induced_p4<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n < 4 {
        return false;
    }
    for b in 0..n {
        for c in (b + 1)..n {
            if !g.has_edge(b, c) {
                continue;
            }
            let rb = g.row(b);
            let rc = g.row(c);
            let only_b = rb & !rc & !B::bit(c);
            let only_c = rc & !rb & !B::bit(b);
            if only_b == B::ZERO || only_c == B::ZERO {
                continue;
            }
            let mut ma = only_b;
            while ma != B::ZERO {
                let a = ma.trailing_zeros() as usize;
                if (only_c & !g.row(a)) != B::ZERO {
                    return true;
                }
                ma.clear_lowest();
            }
        }
    }
    false
}

/// Induced bull: triangle (a, b, c) with leaf x attached only to a and leaf y attached only to b.
fn has_induced_bull<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n < 5 {
        return false;
    }
    for a in 0..n {
        let ra = g.row(a);
        if ra.count_ones() < 3 {
            continue;
        }
        for b in (a + 1)..n {
            if !g.has_edge(a, b) {
                continue;
            }
            let rb = g.row(b);
            if rb.count_ones() < 3 {
                continue;
            }
            let mut mc = ra & rb;
            while mc != B::ZERO {
                let c = mc.trailing_zeros() as usize;
                let rc = g.row(c);
                let tri = B::bit(a) | B::bit(b) | B::bit(c);
                let only_a = ra & !rb & !rc & !tri;
                let only_b = rb & !ra & !rc & !tri;
                if only_a != B::ZERO && only_b != B::ZERO {
                    let mut mx = only_a;
                    while mx != B::ZERO {
                        let x = mx.trailing_zeros() as usize;
                        if (only_b & !g.row(x)) != B::ZERO {
                            return true;
                        }
                        mx.clear_lowest();
                    }
                }
                mc.clear_lowest();
            }
        }
    }
    false
}

/// Induced gem: universal vertex v adjacent to an induced `P_4` inside `N(v)`.
fn has_induced_gem<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n < 5 {
        return false;
    }
    for v in 0..n {
        let rv = g.row(v);
        if rv.count_ones() < 4 {
            continue;
        }
        let mut mb = rv;
        while mb != B::ZERO {
            let b = mb.trailing_zeros() as usize;
            let mut mc = mb.without_lowest();
            while mc != B::ZERO {
                let c = mc.trailing_zeros() as usize;
                if g.has_edge(b, c) {
                    let rb = g.row(b) & rv;
                    let rc = g.row(c) & rv;
                    let only_b = rb & !rc & !B::bit(c);
                    let only_c = rc & !rb & !B::bit(b);
                    if only_b != B::ZERO && only_c != B::ZERO {
                        let mut ma = only_b;
                        while ma != B::ZERO {
                            let a = ma.trailing_zeros() as usize;
                            if (only_c & !g.row(a)) != B::ZERO {
                                return true;
                            }
                            ma.clear_lowest();
                        }
                    }
                }
                mc.clear_lowest();
            }
            mb.clear_lowest();
        }
    }
    false
}

/// Exact check for an induced cycle of length `len` (`len >= 5`) via backtracking.
fn has_induced_cycle<B: Bits>(g: &Graph<B>, len: usize) -> bool {
    let n = g.n();
    if n < len {
        return false;
    }
    let mut adj = vec![B::ZERO; n];
    for u in 0..n {
        adj[u] = g.row(u);
    }
    let all = B::first(n);
    let mut path = vec![0usize; n];
    for start in 0..=(n - len) {
        let allowed = all & B::at_least(start);
        path[0] = start;
        let start_bit = B::bit(start);
        let mut nbrs = adj[start] & allowed & !start_bit;
        while nbrs != B::ZERO {
            let v = nbrs.trailing_zeros() as usize;
            path[1] = v;
            if induced_cycle_bt(&adj, len, start, &mut path, 2, allowed, start_bit, start_bit | B::bit(v)) {
                return true;
            }
            nbrs.clear_lowest();
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn induced_cycle_bt<B: Bits>(
    adj: &[B],
    target_len: usize,
    start: usize,
    path: &mut [usize],
    depth: usize,
    allowed: B,
    forbidden_adj: B,
    used: B,
) -> bool {
    let cur = path[depth - 1];
    if depth == target_len {
        return adj[cur].has(start);
    }

    // For all steps except the final vertex, candidate must not be adjacent to any earlier
    // vertex except `cur` itself. For the final vertex, it MUST be adjacent to `start` and
    // no other earlier vertex except `cur`.
    let prev = path[depth - 2];
    let forb = forbidden_adj | (adj[prev] & !B::bit(cur));

    let mut next_mask = adj[cur] & allowed & !used;
    if depth + 1 < target_len {
        next_mask &= !forb;
    } else {
        // Last vertex must close the cycle with `start`, and have no chord to `path[1..depth-1]`.
        next_mask &= adj[start];
        for &u in &path[1..depth - 1] {
            next_mask &= !adj[u];
        }
    }

    while next_mask != B::ZERO {
        let v = next_mask.trailing_zeros() as usize;
        path[depth] = v;
        if induced_cycle_bt(adj, target_len, start, path, depth + 1, allowed, forb, used | B::bit(v)) {
            return true;
        }
        next_mask.clear_lowest();
    }
    false
}

/// Exact perfection check by the strong perfect graph theorem: no odd hole in `G` or its complement.
/// Bipartite and chordal graphs and their complements are perfect, and are recognized first
/// because the search for holes takes exponential time in the worst case.
fn is_perfect<B: Bits>(g: &Graph<B>) -> bool {
    if g.is_bipartite() || is_chordal(g) {
        return true;
    }
    let comp = complement(g);
    if comp.is_bipartite() || is_chordal(&comp) {
        return true;
    }
    !has_odd_hole(g) && !has_odd_hole(&comp)
}

/// Whether `g` has an induced cycle of odd length at least 5. Grows induced paths from the lowest
/// vertex of the cycle, with an explicit stack because a path can be as long as the graph.
fn has_odd_hole<B: Bits>(g: &Graph<B>) -> bool {
    struct Step<B> {
        /// Vertices still to try after this one, none adjacent to an earlier path vertex
        /// except possibly the start.
        next: B,
        /// Vertices that may not appear later: before the start, on the path, or adjacent to an
        /// inner path vertex other than the last.
        blocked: B,
    }

    let n = g.n();
    for start in 0..n {
        let start_nbrs = g.row(start);
        let before = !B::at_least(start) | B::bit(start);
        let mut firsts = start_nbrs & !before;
        while firsts != B::ZERO {
            let first = firsts.trailing_zeros() as usize;
            firsts.clear_lowest();
            // Each cycle is met in both directions, so its last vertex can be required to come
            // after `first`.
            let closing = firsts;
            let blocked = before | B::bit(first);
            let mut path = vec![first];
            let mut steps = vec![Step { next: g.row(first) & !blocked & !start_nbrs, blocked }];
            while let Some(step) = steps.last_mut() {
                if step.next == B::ZERO {
                    steps.pop();
                    path.pop();
                    continue;
                }
                let v = step.next.trailing_zeros() as usize;
                step.next.clear_lowest();
                let last = *path.last().expect("a path vertex per step");
                let blocked = step.blocked | g.row(last) | B::bit(v);
                let candidates = g.row(v) & !blocked;
                path.push(v);
                // start + path + the closing vertex is odd when the path is.
                if path.len() % 2 == 1 && candidates & closing != B::ZERO {
                    return true;
                }
                steps.push(Step { next: candidates & !start_nbrs, blocked });
            }
        }
    }
    false
}

/// Evaluate a numeric property from `HARD_PROPERTIES`.
pub fn eval_hard_num<B: Bits>(g: &Graph<B>, name: &str) -> Option<f64> {
    let n = g.n();
    match name {
        "clique_number" => Some(clique_number(g) as f64),
        "independence_number" => Some(independence_number(g) as f64),
        "chromatic_number" => Some(chromatic_number(g) as f64),
        "chromatic_index" => Some(chromatic_index(g) as f64),
        "max_matching_size" => Some(max_matching_size(g) as f64),
        "min_vertex_cover_size" => Some(min_vertex_cover_size(g) as f64),
        "min_edge_cover_size" => {
            if n == 0 {
                Some(0.0)
            } else if g.degrees().into_iter().any(|d| d == 0) {
                None
            } else {
                // Gallai's identity: ρ(G) = n - ν(G) for graphs without isolated vertices.
                Some((n - max_matching_size(g)) as f64)
            }
        }
        "domination_number" => Some(domination_number(g) as f64),
        "feedback_vertex_set_size" => Some(feedback_vertex_set_size(g) as f64),
        "vertex_connectivity" => Some(vertex_connectivity(g) as f64),
        "edge_connectivity" => Some(edge_connectivity(g) as f64),
        "complement_clique_number" => Some(independence_number(g) as f64),
        "complement_independence_number" => Some(clique_number(g) as f64),
        "complement_chromatic_number" => Some(chromatic_number(&complement(g)) as f64),
        "nordhaus_gaddum_sum" => {
            Some((chromatic_number(g) + chromatic_number(&complement(g))) as f64)
        }
        "nordhaus_gaddum_prod" => {
            Some((chromatic_number(g) * chromatic_number(&complement(g))) as f64)
        }
        "matching_deficiency" => Some((n - 2 * max_matching_size(g)) as f64),
        "num_noncritical_edges" => Some(num_noncritical_edges(g) as f64),
        "independence_ratio" => {
            if n == 0 {
                Some(0.0)
            } else {
                Some(independence_number(g) as f64 / n as f64)
            }
        }
        _ => None,
    }
}

/// Evaluate a boolean property from `HARD_PROPERTIES`.
pub fn eval_hard_bool<B: Bits>(g: &Graph<B>, name: &str) -> Option<bool> {
    let n = g.n();
    match name {
        "is_class_1" => {
            let max_deg = g.degrees().into_iter().max().unwrap_or(0);
            Some(chromatic_index(g) == max_deg)
        }
        "is_class_2" => {
            let max_deg = g.degrees().into_iter().max().unwrap_or(0);
            Some(max_deg > 0 && chromatic_index(g) == max_deg + 1)
        }
        "is_snark" => {
            let cubic = n >= 4 && g.degrees().into_iter().all(|d| d == 3);
            Some(cubic && is_bridgeless(g) && chromatic_index(g) == 4)
        }
        "has_perfect_matching" => Some(n.is_multiple_of(2) && max_matching_size(g) * 2 == n),
        "is_outerplanar" => is_outerplanar(g),
        "is_series_parallel" => Some(is_series_parallel(g)),
        "is_k5_subgraph_free" => Some(!has_clique_of_size(g, 5)),
        "is_k33_subgraph_free" => Some(!has_k33_subgraph(g)),
        "is_diamond_free" => Some(!has_induced_diamond(g)),
        "is_bull_free" => Some(!has_induced_bull(g)),
        "is_paw_free" => Some(!has_induced_paw(g)),
        "is_c5_free" => Some(!has_induced_cycle(g, 5)),
        "is_p4_free" => Some(!has_induced_p4(g)),
        "is_gem_free" => Some(!has_induced_gem(g)),
        "is_co_bipartite" => Some(complement(g).is_bipartite()),
        "is_perfect_small" => Some(is_perfect(g)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::BitGraph;
    use std::collections::HashSet;

    fn k4() -> BitGraph {
        let mut g = BitGraph::empty(4);
        for u in 0..4 {
            for v in (u + 1)..4 {
                g.add_edge(u, v);
            }
        }
        g
    }

    fn c5() -> BitGraph {
        let mut g = BitGraph::empty(5);
        for u in 0..5 {
            g.add_edge(u, (u + 1) % 5);
        }
        g
    }

    fn p4() -> BitGraph {
        let mut g = BitGraph::empty(4);
        g.add_edge(0, 1);
        g.add_edge(1, 2);
        g.add_edge(2, 3);
        g
    }

    fn petersen() -> BitGraph {
        let mut g = BitGraph::empty(10);
        for i in 0..5 {
            g.add_edge(i, (i + 1) % 5);
            g.add_edge(i, i + 5);
            g.add_edge(i + 5, ((i + 2) % 5) + 5);
        }
        g
    }

    #[test]
    fn hard_properties_count_and_unique() {
        assert!(
            HARD_PROPERTIES.len() >= 30,
            "expected >= 30 properties, got {}",
            HARD_PROPERTIES.len()
        );
        let set: HashSet<&str> = HARD_PROPERTIES.iter().copied().collect();
        assert_eq!(set.len(), HARD_PROPERTIES.len(), "duplicate property names found");
    }

    #[test]
    fn edge_list_n128_no_panic() {
        let mut g = BitGraph::empty(128);
        g.add_edge(0, 127);
        g.add_edge(126, 127);
        let edges = g.edge_list();
        assert_eq!(edges.len(), 2);
    }

    #[test]
    fn all_properties_evaluate_on_standard_graphs() {
        let graphs = [
            ("K_4", k4()),
            ("C_5", c5()),
            ("P_4", p4()),
            ("Petersen", petersen()),
        ];

        for (label, g) in &graphs {
            for &prop in HARD_PROPERTIES {
                let is_num = eval_hard_num(g, prop).is_some();
                let is_bool = eval_hard_bool(g, prop).is_some();
                assert!(
                    is_num || is_bool,
                    "property '{prop}' returned None on {label}"
                );
            }
        }
    }

    #[test]
    fn critical_edges_are_those_whose_removal_enlarges_the_independence_number() {
        let mut rng = crate::graph::builders::Rng::new(3);
        for round in 0..60 {
            let n = 1 + round % 9;
            let most = n * (n - 1) / 2;
            let mut g: BitGraph = crate::graph::builders::random_graph_with_edges(n, rng.next_usize(most + 1), &mut rng);
            let alpha = independence_number(&g);
            let mut noncritical = 0;
            for (u, v) in g.edge_list() {
                g.remove_edge(u, v);
                noncritical += usize::from(independence_number(&g) == alpha);
                g.add_edge(u, v);
            }
            assert_eq!(num_noncritical_edges(&g), noncritical, "{:?}", g.edge_list());
        }
        // Complete graphs and odd cycles are the smallest α-critical graphs.
        assert_eq!((num_noncritical_edges(&k4()), num_noncritical_edges(&c5())), (0, 0));
        assert_eq!(num_noncritical_edges(&p4()), 1);
    }

    #[test]
    fn spot_checks_exact_values() {
        let gk4 = k4();
        let gc5 = c5();
        let gp4 = p4();
        let gp = petersen();

        // Outerplanar & series-parallel
        assert_eq!(eval_hard_bool(&gc5, "is_outerplanar"), Some(true));
        assert_eq!(eval_hard_bool(&gk4, "is_outerplanar"), Some(false));
        assert_eq!(eval_hard_bool(&gc5, "is_series_parallel"), Some(true));
        assert_eq!(eval_hard_bool(&gk4, "is_series_parallel"), Some(false));

        // Snark & perfect matching
        assert_eq!(eval_hard_bool(&gp, "is_snark"), Some(true));
        assert_eq!(eval_hard_bool(&gk4, "is_snark"), Some(false));
        assert_eq!(eval_hard_bool(&gk4, "has_perfect_matching"), Some(true));
        assert_eq!(eval_hard_bool(&gc5, "has_perfect_matching"), Some(false));

        // Coloring / class 1 vs class 2
        assert_eq!(eval_hard_bool(&gk4, "is_class_1"), Some(true));
        assert_eq!(eval_hard_bool(&gc5, "is_class_2"), Some(true));
        assert_eq!(eval_hard_num(&gk4, "clique_number"), Some(4.0));
        assert_eq!(eval_hard_num(&gk4, "chromatic_number"), Some(4.0));
        assert_eq!(eval_hard_num(&gk4, "complement_chromatic_number"), Some(1.0));
        assert_eq!(eval_hard_num(&gk4, "nordhaus_gaddum_sum"), Some(5.0));
        assert_eq!(eval_hard_num(&gk4, "nordhaus_gaddum_prod"), Some(4.0));

        // Forbidden induced subgraphs & perfection
        assert_eq!(eval_hard_bool(&gp4, "is_p4_free"), Some(false));
        assert_eq!(eval_hard_bool(&gk4, "is_p4_free"), Some(true));
        assert_eq!(eval_hard_bool(&gc5, "is_c5_free"), Some(false));
        assert_eq!(eval_hard_bool(&gk4, "is_c5_free"), Some(true));
        assert_eq!(eval_hard_bool(&gk4, "is_perfect_small"), Some(true));
        assert_eq!(eval_hard_bool(&gc5, "is_perfect_small"), Some(false));
        assert_eq!(eval_hard_bool(&gp, "is_perfect_small"), Some(false));
    }

    fn cycle(n: usize) -> BitGraph {
        let mut g = BitGraph::empty(n);
        for u in 0..n {
            g.add_edge(u, (u + 1) % n);
        }
        g
    }

    #[test]
    fn odd_holes_and_antiholes_of_any_length_are_not_perfect() {
        for n in 4..=15 {
            let perfect = n % 2 == 0;
            assert_eq!(is_perfect(&cycle(n)), perfect, "C{n}");
            assert_eq!(is_perfect(&complement(&cycle(n))), perfect, "complement of C{n}");
        }
    }

    /// Perfection from its definition: `χ = ω` in every induced subgraph.
    fn is_perfect_by_definition(g: &BitGraph) -> bool {
        (1u32..1 << g.n()).all(|set| {
            let kept: Vec<usize> = (0..g.n()).filter(|&u| set >> u & 1 == 1).collect();
            let mut sub = BitGraph::empty(kept.len());
            for (i, &u) in kept.iter().enumerate() {
                for (j, &v) in kept.iter().enumerate().skip(i + 1) {
                    if g.has_edge(u, v) {
                        sub.add_edge(i, j);
                    }
                }
            }
            chromatic_number(&sub) == clique_number(&sub)
        })
    }

    #[test]
    fn perfection_matches_its_definition() {
        let mut rng = crate::graph::builders::Rng::new(7);
        let mut perfect = 0;
        for i in 0..150 {
            let mut g = BitGraph::empty(9);
            for u in 0..9 {
                for v in (u + 1)..9 {
                    if rng.next_u64() % 10 < 2 + i % 7 {
                        g.add_edge(u, v);
                    }
                }
            }
            let expected = is_perfect_by_definition(&g);
            assert_eq!(is_perfect(&g), expected, "{}", crate::graph::graph6::encode_graph6(&g));
            perfect += usize::from(expected);
        }
        assert!((20..=130).contains(&perfect), "one-sided sample: {perfect} of 150 perfect");
    }
}
