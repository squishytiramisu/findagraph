//! NP-hard, matching/covering, coloring, domination, minor, and forbidden-subgraph
//! graph properties on `BitGraph` in pure Rust `std`.

use crate::graph::BitGraph;
use crate::invariants::{
    domination_number, feedback_vertex_set_size, max_matching_size, min_vertex_cover_size,
};
use crate::snark::{chromatic_index, is_bridgeless};
use crate::topology::{is_k_vertex_connected, is_planar};
use crate::witness::{chromatic_number, clique_number, has_clique_of_size, independence_number};

pub const HARD_PROPERTIES: &[&str] = &[
    // Numeric (18)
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

fn complement(g: &BitGraph) -> BitGraph {
    let n = g.n();
    let mut c = BitGraph::empty(n);
    for u in 0..n {
        for v in (u + 1)..n {
            if !g.has_edge(u, v) {
                c.add_edge(u, v);
            }
        }
    }
    c
}

/// Exact vertex connectivity `κ(G)` (using `is_k_vertex_connected` up to `δ(G)`).
fn vertex_connectivity(g: &BitGraph) -> usize {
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
fn edge_connectivity(g: &BitGraph) -> usize {
    let n = g.n();
    if n <= 1 || !g.is_connected() {
        return 0;
    }
    let mut best = (0..n).map(|u| g.degree(u)).min().unwrap_or(0);
    let mut orig_adj = [0u128; 128];
    for u in 0..n {
        orig_adj[u] = g.row(u);
    }
    let mut cap = vec![0i32; n * n];
    let mut res_adj = [0u128; 128];
    let mut parent = [usize::MAX; 128];
    let mut queue = Vec::with_capacity(n);

    for t in 1..n {
        cap.fill(0);
        for u in 0..n {
            let mut mask = orig_adj[u];
            res_adj[u] = mask;
            let row = u * n;
            while mask != 0 {
                let v = mask.trailing_zeros() as usize;
                cap[row + v] = 1;
                mask &= mask - 1;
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
fn st_edge_max_flow_fast(
    n: usize,
    s: usize,
    t: usize,
    limit: usize,
    cap: &mut [i32],
    res_adj: &mut [u128],
    parent: &mut [usize],
    queue: &mut Vec<usize>,
) -> usize {
    let mut flow = 0usize;
    let s_bit = 1u128 << s;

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
            while mask != 0 {
                let v = mask.trailing_zeros() as usize;
                mask &= mask - 1;
                parent[v] = u;
                visited |= 1u128 << v;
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
                res_adj[u] &= !(1u128 << v);
            }
            if cap[vu] == 0 {
                res_adj[v] |= 1u128 << u;
            }
            cap[vu] += 1;
            v = u;
        }
        flow += 1;
    }

    flow
}

/// Exact outerplanarity check: `G` is outerplanar iff `G + K_1` (apex connected to all) is planar.
fn is_outerplanar(g: &BitGraph) -> Option<bool> {
    let n = g.n();
    if n <= 3 {
        return Some(true);
    }
    if n >= 128 {
        return None;
    }
    let mut apex = BitGraph::empty(n + 1);
    for (u, v) in g.edge_list() {
        apex.add_edge(u, v);
    }
    for u in 0..n {
        apex.add_edge(u, n);
    }
    Some(is_planar(&apex))
}

/// Exact series-parallel (`K_4`-minor-free) check via O(n) work-stack degree-0/1 removal
/// and degree-2 suppression.
fn is_series_parallel(g: &BitGraph) -> bool {
    let n = g.n();
    if n <= 3 {
        return true;
    }
    let mut adj = [0u128; 128];
    let mut rem = if n == 128 { !0u128 } else { (1u128 << n) - 1 };
    let mut stack = [0usize; 128];
    let mut sp = 0usize;
    for u in 0..n {
        let r = g.row(u);
        adj[u] = r;
        if r.count_ones() <= 2 {
            stack[sp] = u;
            sp += 1;
        }
    }

    while sp > 0 {
        sp -= 1;
        let u = stack[sp];
        let u_bit = 1u128 << u;
        if (rem & u_bit) == 0 {
            continue;
        }
        let nbrs = adj[u];
        let d = nbrs.count_ones();
        if d > 2 {
            continue;
        }
        rem &= !u_bit;
        adj[u] = 0;
        if d == 1 {
            let v = nbrs.trailing_zeros() as usize;
            adj[v] &= !u_bit;
            if adj[v].count_ones() <= 2 {
                stack[sp] = v;
                sp += 1;
            }
        } else if d == 2 {
            let a = nbrs.trailing_zeros() as usize;
            let b = (nbrs & !(1u128 << a)).trailing_zeros() as usize;
            adj[a] = (adj[a] & !u_bit) | (1u128 << b);
            adj[b] = (adj[b] & !u_bit) | (1u128 << a);
            if adj[a].count_ones() <= 2 {
                stack[sp] = a;
                sp += 1;
            }
            if adj[b].count_ones() <= 2 {
                stack[sp] = b;
                sp += 1;
            }
        }
    }

    rem == 0
}

/// Exact check for whether `G` contains `K_{3,3}` as a (not necessarily induced) subgraph.
fn has_k33_subgraph(g: &BitGraph) -> bool {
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
                common &= !((1u128 << a) | (1u128 << b) | (1u128 << c));
                if common.count_ones() >= 3 {
                    return true;
                }
            }
        }
    }
    false
}

/// Induced diamond (`K_4 - e`): 4 vertices with 5 edges.
fn has_induced_diamond(g: &BitGraph) -> bool {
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
            while m1 != 0 {
                let a = m1.trailing_zeros() as usize;
                let mut m2 = m1 & (m1 - 1);
                while m2 != 0 {
                    let b = m2.trailing_zeros() as usize;
                    if !g.has_edge(a, b) {
                        return true;
                    }
                    m2 &= m2 - 1;
                }
                m1 &= m1 - 1;
            }
        }
    }
    false
}

/// Induced paw: triangle (a, b, c) plus a leaf d adjacent only to c.
fn has_induced_paw(g: &BitGraph) -> bool {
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
        while ma != 0 {
            let a = ma.trailing_zeros() as usize;
            let mut mb = ma & (ma - 1);
            while mb != 0 {
                let b = mb.trailing_zeros() as usize;
                if g.has_edge(a, b) {
                    // Find d adjacent to c but neither a nor b.
                    let leaves = rc & !g.row(a) & !g.row(b) & !((1u128 << a) | (1u128 << b));
                    if leaves != 0 {
                        return true;
                    }
                }
                mb &= mb - 1;
            }
            ma &= ma - 1;
        }
    }
    false
}

/// Induced `P_4`: path `a - b - c - d` with no chords.
fn has_induced_p4(g: &BitGraph) -> bool {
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
            let only_b = rb & !rc & !(1u128 << c);
            let only_c = rc & !rb & !(1u128 << b);
            if only_b == 0 || only_c == 0 {
                continue;
            }
            let mut ma = only_b;
            while ma != 0 {
                let a = ma.trailing_zeros() as usize;
                if (only_c & !g.row(a)) != 0 {
                    return true;
                }
                ma &= ma - 1;
            }
        }
    }
    false
}

/// Induced bull: triangle (a, b, c) with leaf x attached only to a and leaf y attached only to b.
fn has_induced_bull(g: &BitGraph) -> bool {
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
            while mc != 0 {
                let c = mc.trailing_zeros() as usize;
                let rc = g.row(c);
                let tri = (1u128 << a) | (1u128 << b) | (1u128 << c);
                let only_a = ra & !rb & !rc & !tri;
                let only_b = rb & !ra & !rc & !tri;
                if only_a != 0 && only_b != 0 {
                    let mut mx = only_a;
                    while mx != 0 {
                        let x = mx.trailing_zeros() as usize;
                        if (only_b & !g.row(x)) != 0 {
                            return true;
                        }
                        mx &= mx - 1;
                    }
                }
                mc &= mc - 1;
            }
        }
    }
    false
}

/// Induced gem: universal vertex v adjacent to an induced `P_4` inside `N(v)`.
fn has_induced_gem(g: &BitGraph) -> bool {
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
        while mb != 0 {
            let b = mb.trailing_zeros() as usize;
            let mut mc = mb & (mb - 1);
            while mc != 0 {
                let c = mc.trailing_zeros() as usize;
                if g.has_edge(b, c) {
                    let rb = g.row(b) & rv;
                    let rc = g.row(c) & rv;
                    let only_b = rb & !rc & !(1u128 << c);
                    let only_c = rc & !rb & !(1u128 << b);
                    if only_b != 0 && only_c != 0 {
                        let mut ma = only_b;
                        while ma != 0 {
                            let a = ma.trailing_zeros() as usize;
                            if (only_c & !g.row(a)) != 0 {
                                return true;
                            }
                            ma &= ma - 1;
                        }
                    }
                }
                mc &= mc - 1;
            }
            mb &= mb - 1;
        }
    }
    false
}

/// Exact check for an induced cycle of length `len` (`len >= 5`) via backtracking.
fn has_induced_cycle(g: &BitGraph, len: usize) -> bool {
    let n = g.n();
    if n < len {
        return false;
    }
    let mut adj = [0u128; 128];
    for u in 0..n {
        adj[u] = g.row(u);
    }
    let all = if n == 128 { !0u128 } else { (1u128 << n) - 1 };
    let mut path = [0usize; 128];
    for start in 0..=(n - len) {
        let allowed = all & (!0u128 << start);
        path[0] = start;
        let start_bit = 1u128 << start;
        let mut nbrs = adj[start] & allowed & !start_bit;
        while nbrs != 0 {
            let v = nbrs.trailing_zeros() as usize;
            path[1] = v;
            if induced_cycle_bt(&adj, len, start, &mut path, 2, allowed, start_bit, start_bit | (1u128 << v)) {
                return true;
            }
            nbrs &= nbrs - 1;
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn induced_cycle_bt(
    adj: &[u128],
    target_len: usize,
    start: usize,
    path: &mut [usize; 128],
    depth: usize,
    allowed: u128,
    forbidden_adj: u128,
    used: u128,
) -> bool {
    let cur = path[depth - 1];
    if depth == target_len {
        return (adj[cur] >> start) & 1 == 1;
    }

    // For all steps except the final vertex, candidate must not be adjacent to any earlier
    // vertex except `cur` itself. For the final vertex, it MUST be adjacent to `start` and
    // no other earlier vertex except `cur`.
    let prev = path[depth - 2];
    let forb = forbidden_adj | (adj[prev] & !(1u128 << cur));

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

    while next_mask != 0 {
        let v = next_mask.trailing_zeros() as usize;
        path[depth] = v;
        if induced_cycle_bt(adj, target_len, start, path, depth + 1, allowed, forb, used | (1u128 << v)) {
            return true;
        }
        next_mask &= next_mask - 1;
    }
    false
}

/// Evaluate a numeric property from `HARD_PROPERTIES`.
pub fn eval_hard_num(g: &BitGraph, name: &str) -> Option<f64> {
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
pub fn eval_hard_bool(g: &BitGraph, name: &str) -> Option<bool> {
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
        "has_perfect_matching" => Some(n % 2 == 0 && max_matching_size(g) * 2 == n),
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
        "is_perfect_small" => {
            let comp = complement(g);
            let bad = has_induced_cycle(g, 5)
                || has_induced_cycle(g, 7)
                || has_induced_cycle(&comp, 5)
                || has_induced_cycle(&comp, 7);
            Some(!bad)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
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
}
