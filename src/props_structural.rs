//! Structural, degree, distance, cycle, and graph-class property evaluators in pure Rust `std`.
//!
//! Exposes 51 unique named properties (26 numeric, 25 boolean) via:
//! - [`STRUCTURAL_PROPERTIES`]
//! - [`eval_structural_num`]
//! - [`eval_structural_bool`]

use crate::bits::Bits;
use crate::graph::Graph;
use crate::invariants::degeneracy;
use crate::snark::is_bridgeless;
use crate::topology::{is_hamiltonian, is_k_vertex_connected, is_planar};

/// Complete list of unique structural property names (26 numeric + 25 boolean = 51).
pub const STRUCTURAL_PROPERTIES: &[&str] = &[
    // Numeric properties (26)
    "order",
    "size",
    "density",
    "min_degree",
    "max_degree",
    "degree_span",
    "degree_sum",
    "degree_variance",
    "num_leaves",
    "num_isolated",
    "num_universal",
    "num_bridges",
    "num_articulation_points",
    "num_components",
    "largest_component",
    "radius",
    "diameter",
    "wiener_index",
    "avg_distance",
    "girth",
    "num_triangles",
    "num_c4",
    "num_claws",
    "num_k4",
    "num_p3_induced",
    "degeneracy",
    // Boolean class properties (25)
    "is_empty",
    "is_complete",
    "is_tree",
    "is_forest",
    "is_connected",
    "is_biconnected",
    "is_bridgeless",
    "is_eulerian",
    "is_semi_eulerian",
    "is_regular",
    "is_cubic",
    "is_quartic",
    "is_bipartite",
    "is_complete_bipartite",
    "is_triangle_free",
    "is_c4_free",
    "is_claw_free",
    "is_chordal",
    "is_split",
    "is_threshold",
    "is_cograph",
    "is_planar",
    "is_hamiltonian",
    "is_traceable",
    "is_self_complementary",
];

fn component_sizes<B: Bits>(g: &Graph<B>) -> Vec<usize> {
    let n = g.n();
    let mut unvisited = B::first(n);
    let mut sizes = Vec::new();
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
        sizes.push(visited.count_ones() as usize);
        unvisited &= !visited;
    }
    sizes
}

fn non_isolated_single_component<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    let mut active = B::ZERO;
    for u in 0..n {
        if g.row(u) != B::ZERO {
            active |= B::bit(u);
        }
    }
    if active == B::ZERO {
        return true;
    }
    let start = active.trailing_zeros() as usize;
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
        next &= active & !visited;
        visited |= next;
        frontier = next;
    }
    visited == active
}

/// Returns `(num_bridges, num_articulation_points)` via Tarjan's O(n + m) DFS.
fn bridges_and_articulations<B: Bits>(g: &Graph<B>) -> (usize, usize) {
    let n = g.n();
    if n <= 1 {
        return (0, 0);
    }
    let mut disc = vec![0usize; n];
    let mut low = vec![0usize; n];
    let mut is_ap = vec![false; n];
    let mut timer = 0usize;
    let mut bridges = 0usize;

    #[allow(clippy::too_many_arguments)]
    fn dfs<B: Bits>(
        g: &Graph<B>,
        u: usize,
        parent: usize,
        timer: &mut usize,
        disc: &mut [usize],
        low: &mut [usize],
        is_ap: &mut [bool],
        bridges: &mut usize,
    ) {
        *timer += 1;
        disc[u] = *timer;
        low[u] = *timer;
        let mut children = 0usize;
        let mut mask = g.row(u);
        while mask != B::ZERO {
            let v = mask.trailing_zeros() as usize;
            mask.clear_lowest();
            if disc[v] == 0 {
                children += 1;
                dfs(g, v, u, timer, disc, low, is_ap, bridges);
                if low[v] < low[u] {
                    low[u] = low[v];
                }
                if low[v] > disc[u] {
                    *bridges += 1;
                }
                if parent != usize::MAX && low[v] >= disc[u] {
                    is_ap[u] = true;
                }
            } else if v != parent && disc[v] < low[u] {
                low[u] = disc[v];
            }
        }
        if parent == usize::MAX && children >= 2 {
            is_ap[u] = true;
        }
    }

    for s in 0..n {
        if disc[s] == 0 {
            dfs(
                g,
                s,
                usize::MAX,
                &mut timer,
                &mut disc,
                &mut low,
                &mut is_ap,
                &mut bridges,
            );
        }
    }
    let ap_count = is_ap.into_iter().filter(|&b| b).count();
    (bridges, ap_count)
}

/// Returns `(radius, diameter, wiener_index, avg_distance)` for a connected graph,
/// or `None` if disconnected (for `n > 1`).
fn distance_stats<B: Bits>(g: &Graph<B>) -> Option<(usize, usize, usize, f64)> {
    let n = g.n();
    if n == 0 {
        return Some((0, 0, 0, 0.0));
    }
    if n == 1 {
        return Some((0, 0, 0, 0.0));
    }
    let mut radius = usize::MAX;
    let mut diameter = 0usize;
    let mut dist_sum = 0usize;
    let mut dist = vec![usize::MAX; n];
    let mut queue = Vec::with_capacity(n);

    for s in 0..n {
        dist.fill(usize::MAX);
        queue.clear();
        dist[s] = 0;
        queue.push(s);
        let mut head = 0usize;
        let mut ecc = 0usize;
        while head < queue.len() {
            let u = queue[head];
            head += 1;
            let du = dist[u];
            let mut mask = g.row(u);
            while mask != B::ZERO {
                let v = mask.trailing_zeros() as usize;
                if dist[v] == usize::MAX {
                    let nd = du + 1;
                    dist[v] = nd;
                    dist_sum += nd;
                    if nd > ecc {
                        ecc = nd;
                    }
                    queue.push(v);
                }
                mask.clear_lowest();
            }
        }
        if queue.len() < n {
            return None;
        }
        if ecc < radius {
            radius = ecc;
        }
        if ecc > diameter {
            diameter = ecc;
        }
    }

    let wiener = dist_sum / 2;
    let pairs = n * (n - 1) / 2;
    let avg = wiener as f64 / pairs as f64;
    Some((radius, diameter, wiener, avg))
}

fn count_claws<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    let mut adj = vec![B::ZERO; n];
    for u in 0..n {
        adj[u] = g.row(u);
    }
    let mut total = 0usize;
    for u in 0..n {
        let nu = adj[u];
        if nu.count_ones() < 3 {
            continue;
        }
        let mut ma = nu;
        while ma != B::ZERO {
            let a = ma.trailing_zeros() as usize;
            ma.clear_lowest();
            let non_a = ma & !adj[a];
            let mut mb = non_a;
            while mb != B::ZERO {
                let b = mb.trailing_zeros() as usize;
                mb.clear_lowest();
                total += (mb & !adj[b]).count_ones() as usize;
            }
        }
    }
    total
}

fn count_k4<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    let mut total = 0usize;
    for u in 0..n {
        let row_u = g.row(u);
        let mut mask_v = row_u & B::at_least(u + 1);
        while mask_v != B::ZERO {
            let v = mask_v.trailing_zeros() as usize;
            mask_v.clear_lowest();
            let mut common = row_u & g.row(v) & B::at_least(v + 1);
            while common != B::ZERO {
                let w = common.trailing_zeros() as usize;
                common.clear_lowest();
                total += (g.row(w) & common).count_ones() as usize;
            }
        }
    }
    total
}

fn count_p3_induced<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    let mut total = 0usize;
    for u in 0..n {
        let mut mask = g.row(u);
        while mask != B::ZERO {
            let a = mask.trailing_zeros() as usize;
            mask.clear_lowest();
            total += (mask & !g.row(a)).count_ones() as usize;
        }
    }
    total
}

fn is_complete_bipartite<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n < 2 {
        return false;
    }
    let mut color = vec![0u8; n];
    let mut stack = Vec::with_capacity(n);
    for start in 0..n {
        if color[start] != 0 {
            continue;
        }
        color[start] = 1;
        stack.push(start);
        while let Some(u) = stack.pop() {
            let nc = 3 - color[u];
            let mut mask = g.row(u);
            while mask != B::ZERO {
                let v = mask.trailing_zeros() as usize;
                if color[v] == 0 {
                    color[v] = nc;
                    stack.push(v);
                } else if color[v] != nc {
                    return false;
                }
                mask.clear_lowest();
            }
        }
    }
    let a = color.iter().filter(|&&c| c == 1).count();
    let b = n - a;
    a > 0 && b > 0 && g.m() == a * b
}

/// Exact chordality test using Maximum Cardinality Search (MCS) + PEO verification.
fn is_chordal<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n <= 3 {
        return true;
    }
    let mut weight = vec![0usize; n];
    let mut numbered = vec![false; n];
    let mut pos = vec![0usize; n];
    let mut order = Vec::with_capacity(n);

    for step in (0..n).rev() {
        let mut best_u = usize::MAX;
        let mut best_w = 0usize;
        for u in 0..n {
            if !numbered[u] && (best_u == usize::MAX || weight[u] > best_w) {
                best_u = u;
                best_w = weight[u];
            }
        }
        numbered[best_u] = true;
        pos[best_u] = step;
        order.push(best_u);
        let mut mask = g.row(best_u);
        while mask != B::ZERO {
            let v = mask.trailing_zeros() as usize;
            if !numbered[v] {
                weight[v] += 1;
            }
            mask.clear_lowest();
        }
    }

    // Verify PEO: in `order` (reversed MCS numbering), `later` neighbors of `u` must form a clique.
    for u in 0..n {
        let pu = pos[u];
        let mut later = B::ZERO;
        let mut mask = g.row(u);
        while mask != B::ZERO {
            let v = mask.trailing_zeros() as usize;
            if pos[v] > pu {
                later |= B::bit(v);
            }
            mask.clear_lowest();
        }
        let mut check = later;
        while check != B::ZERO {
            let v = check.trailing_zeros() as usize;
            let rest = later & !B::bit(v);
            if (g.row(v) & rest) != rest {
                return false;
            }
            check.clear_lowest();
        }
    }
    true
}

/// Exact split graph test via Hammer–Simeone degree-sequence characterization.
fn is_split<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n <= 3 {
        return true;
    }
    let mut degs = g.degrees();
    degs.sort_unstable_by(|a, b| b.cmp(a));
    let mut m = 0usize;
    for (i, &d) in degs.iter().enumerate() {
        if d >= i {
            m = i + 1;
        } else {
            break;
        }
    }
    let lhs: usize = degs[..m].iter().sum();
    let rhs: usize = m * (m - 1) + degs[m..].iter().sum::<usize>();
    lhs == rhs
}

/// Exact threshold graph test via repeated peeling of isolated or universal vertices.
fn is_threshold<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    let mut rem = B::first(n);
    while rem != B::ZERO {
        let cnt = rem.count_ones() as usize;
        let mut found = None;
        let mut scan = rem;
        while scan != B::ZERO {
            let u = scan.trailing_zeros() as usize;
            let d = (g.row(u) & rem).count_ones() as usize;
            if d == 0 || d + 1 == cnt {
                found = Some(u);
                break;
            }
            scan.clear_lowest();
        }
        match found {
            Some(u) => rem &= !B::bit(u),
            None => return false,
        }
    }
    true
}

/// Exact cograph test: `g` is a cograph iff it contains no induced `P_4`.
fn is_cograph<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n < 4 {
        return true;
    }
    for b in 0..n {
        let nb = g.row(b);
        let mut mask = nb & B::at_least(b + 1);
        while mask != B::ZERO {
            let c = mask.trailing_zeros() as usize;
            mask.clear_lowest();
            let nc = g.row(c);
            let only_b = nb & !nc & !B::bit(c);
            let only_c = nc & !nb & !B::bit(b);
            let mut ma = only_b;
            while ma != B::ZERO {
                let a = ma.trailing_zeros() as usize;
                ma.clear_lowest();
                if (only_c & !g.row(a)) != B::ZERO {
                    return false;
                }
            }
        }
    }
    true
}

fn is_traceable<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n <= 1 {
        return true;
    }
    if n == 2 {
        return g.m() == 1;
    }
    if !g.is_connected() {
        return false;
    }
    if is_hamiltonian(g).is_some() {
        return true;
    }
    let all = B::first(n);
    fn dfs<B: Bits>(g: &Graph<B>, u: usize, visited: B, all: B) -> bool {
        if visited == all {
            return true;
        }
        let mut mask = g.row(u) & !visited;
        while mask != B::ZERO {
            let v = mask.trailing_zeros() as usize;
            mask.clear_lowest();
            if dfs(g, v, visited | B::bit(v), all) {
                return true;
            }
        }
        false
    }
    for s in 0..n {
        if dfs(g, s, B::bit(s), all) {
            return true;
        }
    }
    false
}

fn is_self_complementary<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n <= 1 {
        return true;
    }
    if n % 4 != 0 && n % 4 != 1 {
        return false;
    }
    let max_m = n * (n - 1) / 2;
    if g.m() * 2 != max_m {
        return false;
    }
    let deg_g = g.degrees();
    let mut sg = deg_g.clone();
    sg.sort_unstable();
    let deg_c: Vec<usize> = deg_g.iter().map(|&d| (n - 1) - d).collect();
    let mut sc = deg_c.clone();
    sc.sort_unstable();
    if sg != sc {
        return false;
    }

    let all = B::first(n);
    let comp: Vec<B> = (0..n).map(|u| all & !g.row(u) & !B::bit(u)).collect();
    let mut map = vec![usize::MAX; n];
    let mut used = vec![false; n];

    fn bt<B: Bits>(
        u: usize,
        n: usize,
        g: &Graph<B>,
        comp: &[B],
        deg_g: &[usize],
        deg_c: &[usize],
        map: &mut [usize],
        used: &mut [bool],
    ) -> bool {
        if u == n {
            return true;
        }
        for v in 0..n {
            if used[v] || deg_g[u] != deg_c[v] {
                continue;
            }
            let mut ok = true;
            for prev in 0..u {
                let adj_g = g.has_edge(u, prev);
                let adj_c = comp[v].has(map[prev]);
                if adj_g != adj_c {
                    ok = false;
                    break;
                }
            }
            if ok {
                map[u] = v;
                used[v] = true;
                if bt(u + 1, n, g, comp, deg_g, deg_c, map, used) {
                    return true;
                }
                used[v] = false;
                map[u] = usize::MAX;
            }
        }
        false
    }

    bt(0, n, g, &comp, &deg_g, &deg_c, &mut map, &mut used)
}

/// Evaluate a numeric structural property by name on `g`.
/// Returns `None` for unknown property names or undefined metrics (e.g. diameter of a disconnected graph).
pub fn eval_structural_num<B: Bits>(g: &Graph<B>, name: &str) -> Option<f64> {
    let n = g.n();
    let m = g.m();
    match name {
        "order" => Some(n as f64),
        "size" => Some(m as f64),
        "density" => {
            if n <= 1 {
                Some(0.0)
            } else {
                Some((2 * m) as f64 / (n * (n - 1)) as f64)
            }
        }
        "min_degree" => Some((0..n).map(|u| g.degree(u)).min().unwrap_or(0) as f64),
        "max_degree" => Some((0..n).map(|u| g.degree(u)).max().unwrap_or(0) as f64),
        "degree_span" => {
            if n == 0 {
                Some(0.0)
            } else {
                let mut mn = usize::MAX;
                let mut mx = 0usize;
                for u in 0..n {
                    let d = g.degree(u);
                    if d < mn {
                        mn = d;
                    }
                    if d > mx {
                        mx = d;
                    }
                }
                Some((mx - mn) as f64)
            }
        }
        "degree_sum" => Some((2 * m) as f64),
        "degree_variance" => {
            if n == 0 {
                Some(0.0)
            } else {
                let mean = (2 * m) as f64 / n as f64;
                let mut sum_sq = 0.0_f64;
                for u in 0..n {
                    let diff = g.degree(u) as f64 - mean;
                    sum_sq += diff * diff;
                }
                Some(sum_sq / n as f64)
            }
        }
        "num_leaves" => Some((0..n).filter(|&u| g.degree(u) == 1).count() as f64),
        "num_isolated" => Some((0..n).filter(|&u| g.degree(u) == 0).count() as f64),
        "num_universal" => {
            if n == 0 {
                Some(0.0)
            } else {
                Some((0..n).filter(|&u| g.degree(u) + 1 == n).count() as f64)
            }
        }
        "num_bridges" => Some(bridges_and_articulations(g).0 as f64),
        "num_articulation_points" => Some(bridges_and_articulations(g).1 as f64),
        "num_components" => Some(component_sizes(g).len() as f64),
        "largest_component" => Some(component_sizes(g).into_iter().max().unwrap_or(0) as f64),
        "radius" => distance_stats(g).map(|(r, _, _, _)| r as f64),
        "diameter" => distance_stats(g).map(|(_, d, _, _)| d as f64),
        "wiener_index" => distance_stats(g).map(|(_, _, w, _)| w as f64),
        "avg_distance" => distance_stats(g).map(|(_, _, _, a)| a),
        "girth" => Some(g.girth().map_or(f64::INFINITY, |gv| gv as f64)),
        "num_triangles" => Some(g.total_triangles() as f64),
        "num_c4" => Some(g.total_c4() as f64),
        "num_claws" => Some(count_claws(g) as f64),
        "num_k4" => Some(count_k4(g) as f64),
        "num_p3_induced" => Some(count_p3_induced(g) as f64),
        "degeneracy" => Some(degeneracy(g) as f64),
        _ => None,
    }
}

/// Evaluate a boolean structural class property by name on `g`.
/// Returns `None` for unknown property names.
pub fn eval_structural_bool<B: Bits>(g: &Graph<B>, name: &str) -> Option<bool> {
    let n = g.n();
    let m = g.m();
    match name {
        "is_empty" => Some(m == 0),
        "is_complete" => Some(m == n * n.saturating_sub(1) / 2),
        "is_tree" => Some(n >= 1 && g.is_connected() && m + 1 == n),
        "is_forest" => Some(m + component_sizes(g).len() == n),
        "is_connected" => Some(g.is_connected()),
        "is_biconnected" => Some(is_k_vertex_connected(g, 2)),
        "is_bridgeless" => Some(is_bridgeless(g)),
        "is_eulerian" => {
            let even = g.degrees().into_iter().all(|d| d % 2 == 0);
            Some(even && non_isolated_single_component(g))
        }
        "is_semi_eulerian" => {
            let odd = g.degrees().into_iter().filter(|&d| d % 2 == 1).count();
            Some(odd == 2 && non_isolated_single_component(g))
        }
        "is_regular" => {
            if n == 0 {
                Some(true)
            } else {
                let d0 = g.degree(0);
                Some((1..n).all(|u| g.degree(u) == d0))
            }
        }
        "is_cubic" => Some(n > 0 && (0..n).all(|u| g.degree(u) == 3)),
        "is_quartic" => Some(n > 0 && (0..n).all(|u| g.degree(u) == 4)),
        "is_bipartite" => Some(g.is_bipartite()),
        "is_complete_bipartite" => Some(is_complete_bipartite(g)),
        "is_triangle_free" => Some(g.total_triangles() == 0),
        "is_c4_free" => Some(g.total_c4() == 0),
        "is_claw_free" => Some(count_claws(g) == 0),
        "is_chordal" => Some(is_chordal(g)),
        "is_split" => Some(is_split(g)),
        "is_threshold" => Some(is_threshold(g)),
        "is_cograph" => Some(is_cograph(g)),
        "is_planar" => Some(is_planar(g)),
        "is_hamiltonian" => Some(is_hamiltonian(g).is_some()),
        "is_traceable" => Some(is_traceable(g)),
        "is_self_complementary" => Some(is_self_complementary(g)),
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
            g.add_edge(5 + i, 5 + (i + 2) % 5);
            g.add_edge(i, 5 + i);
        }
        g
    }

    #[test]
    fn registry_count_and_uniqueness() {
        assert!(
            STRUCTURAL_PROPERTIES.len() >= 42,
            "expected >= 42 properties, got {}",
            STRUCTURAL_PROPERTIES.len()
        );
        let uniq: HashSet<&str> = STRUCTURAL_PROPERTIES.iter().copied().collect();
        assert_eq!(uniq.len(), STRUCTURAL_PROPERTIES.len(), "duplicate property names");
    }

    #[test]
    fn every_property_evaluates_on_standard_graphs() {
        for (label, g) in [
            ("K4", k4()),
            ("C5", c5()),
            ("P4", p4()),
            ("Petersen", petersen()),
        ] {
            for &prop in STRUCTURAL_PROPERTIES {
                let num = eval_structural_num(&g, prop);
                let b = eval_structural_bool(&g, prop);
                assert!(
                    num.is_some() ^ b.is_some(),
                    "{label}: property '{prop}' returned num={num:?}, bool={b:?}"
                );
            }
        }
        assert!(eval_structural_num(&k4(), "nonexistent").is_none());
        assert!(eval_structural_bool(&k4(), "nonexistent").is_none());
    }

    #[test]
    fn exact_spot_checks() {
        let k = k4();
        let c = c5();
        let p = p4();
        let pet = petersen();

        // K4
        assert_eq!(eval_structural_num(&k, "num_k4"), Some(1.0));
        assert_eq!(eval_structural_num(&k, "num_triangles"), Some(4.0));
        assert_eq!(eval_structural_bool(&k, "is_chordal"), Some(true));
        assert_eq!(eval_structural_bool(&k, "is_split"), Some(true));
        assert_eq!(eval_structural_bool(&k, "is_threshold"), Some(true));
        assert_eq!(eval_structural_bool(&k, "is_cograph"), Some(true));
        assert_eq!(eval_structural_bool(&k, "is_complete_bipartite"), Some(false));
        assert_eq!(eval_structural_num(&k, "wiener_index"), Some(6.0));
        assert_eq!(eval_structural_bool(&k, "is_eulerian"), Some(false));

        // C5
        assert_eq!(eval_structural_num(&c, "wiener_index"), Some(15.0));
        assert_eq!(eval_structural_bool(&c, "is_self_complementary"), Some(true));
        assert_eq!(eval_structural_bool(&c, "is_chordal"), Some(false));
        assert_eq!(eval_structural_bool(&c, "is_eulerian"), Some(true));
        assert_eq!(eval_structural_bool(&c, "is_bipartite"), Some(false));
        assert_eq!(eval_structural_bool(&c, "is_traceable"), Some(true));

        // P4
        assert_eq!(eval_structural_num(&p, "wiener_index"), Some(10.0));
        assert_eq!(eval_structural_num(&p, "num_bridges"), Some(3.0));
        assert_eq!(eval_structural_num(&p, "num_articulation_points"), Some(2.0));
        assert_eq!(eval_structural_bool(&p, "is_tree"), Some(true));
        assert_eq!(eval_structural_bool(&p, "is_chordal"), Some(true));
        assert_eq!(eval_structural_bool(&p, "is_cograph"), Some(false));
        assert_eq!(eval_structural_bool(&p, "is_self_complementary"), Some(true));
        assert_eq!(eval_structural_bool(&p, "is_semi_eulerian"), Some(true));
        assert_eq!(eval_structural_bool(&p, "is_traceable"), Some(true));
        assert_eq!(eval_structural_bool(&p, "is_hamiltonian"), Some(false));
        assert_eq!(eval_structural_num(&p, "girth"), Some(f64::INFINITY));

        // Petersen
        assert_eq!(eval_structural_bool(&pet, "is_cubic"), Some(true));
        assert_eq!(eval_structural_bool(&pet, "is_planar"), Some(false));
        assert_eq!(eval_structural_bool(&pet, "is_biconnected"), Some(true));
        assert_eq!(eval_structural_bool(&pet, "is_bridgeless"), Some(true));
        assert_eq!(eval_structural_bool(&pet, "is_hamiltonian"), Some(false));
        assert_eq!(eval_structural_bool(&pet, "is_traceable"), Some(true));
        assert_eq!(eval_structural_num(&pet, "num_claws"), Some(10.0));
        assert_eq!(eval_structural_num(&pet, "girth"), Some(5.0));
        assert_eq!(eval_structural_num(&pet, "diameter"), Some(2.0));

        // K_{2,3} complete bipartite check
        let mut k23 = BitGraph::empty(5);
        for a in 0..2 {
            for b in 2..5 {
                k23.add_edge(a, b);
            }
        }
        assert_eq!(eval_structural_bool(&k23, "is_complete_bipartite"), Some(true));
        assert_eq!(eval_structural_bool(&k23, "is_bipartite"), Some(true));
    }
}
