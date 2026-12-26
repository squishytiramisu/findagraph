use crate::builders::{regular_circulant, Rng};
use crate::bits::Bits;
use crate::graph::Graph;

/// Exact O(n + m) check using iterative Tarjan bridge-finding DFS:
/// returns `true` iff `g` is connected and removing any single edge leaves `g` connected.
pub fn is_bridgeless<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n <= 1 {
        return true;
    }
    if g.m() < n {
        return false;
    }

    let mut disc = vec![0u16; n];
    let mut low = vec![0u16; n];
    let mut parent = vec![u16::MAX; n];
    let mut iter_mask = vec![B::ZERO; n];
    let mut stack = vec![0u16; n];
    let mut timer = 1u16;
    let mut top = 0usize;

    disc[0] = timer;
    low[0] = timer;
    timer += 1;
    iter_mask[0] = g.row(0);
    stack[top] = 0;
    top += 1;

    while top > 0 {
        let u = stack[top - 1] as usize;
        let mask = iter_mask[u];
        if mask != B::ZERO {
            let v = mask.trailing_zeros() as usize;
            iter_mask[u] = mask.without_lowest();
            if v == parent[u] as usize {
                continue;
            }
            if disc[v] == 0 {
                parent[v] = u as u16;
                disc[v] = timer;
                low[v] = timer;
                timer += 1;
                iter_mask[v] = g.row(v);
                stack[top] = v as u16;
                top += 1;
            } else if disc[v] < low[u] {
                low[u] = disc[v];
            }
        } else {
            top -= 1;
            if top > 0 {
                let p = parent[u] as usize;
                if low[u] > disc[p] {
                    return false;
                }
                if low[u] < low[p] {
                    low[p] = low[u];
                }
            }
        }
    }

    (timer as usize - 1) == n
}

/// Returns a proper `k`-edge-coloring (one color in `0..k` per edge in `g.edge_list()` order)
/// if one exists, using MRV (most-constrained-edge) backtracking with bitmask tracking.
pub fn is_k_edge_colorable<B: Bits>(g: &Graph<B>, k: usize) -> Option<Vec<usize>> {
    let edges = g.edge_list();
    if edges.is_empty() {
        return Some(Vec::new());
    }
    if k == 0 {
        return None;
    }

    let n = g.n();
    let mut max_deg = 0usize;
    let mut max_v = 0usize;
    for u in 0..n {
        let d = g.degree(u);
        if d > max_deg {
            max_deg = d;
            max_v = u;
        }
    }
    if max_deg > k {
        return None;
    }

    let all_colors: B = B::first(k);
    let mut colors = vec![usize::MAX; edges.len()];
    let mut used = vec![B::ZERO; n];
    let mut unassigned = Vec::with_capacity(edges.len());

    // Symmetry breaking: fix colors of edges incident to a maximum-degree vertex to 0..deg.
    let mut next_c = 0usize;
    for (idx, &(u, v)) in edges.iter().enumerate() {
        if u == max_v || v == max_v {
            let bit = B::bit(next_c);
            colors[idx] = next_c;
            used[u] |= bit;
            used[v] |= bit;
            next_c += 1;
        } else {
            unassigned.push(idx);
        }
    }

    if edge_color_bt(&edges, &mut colors, &mut used, &mut unassigned, all_colors) {
        Some(colors)
    } else {
        None
    }
}

/// Exhaustive search for colors of the `unassigned` edges. Keeps its own stack, because a recursion
/// as deep as the edge count does not fit the call stack that browsers give to WebAssembly.
fn edge_color_bt<B: Bits>(
    edges: &[(usize, usize)],
    colors: &mut [usize],
    used: &mut [B],
    unassigned: &mut [usize],
    all_colors: B,
) -> bool {
    /// One colored edge, moved from `pos` to the end of the unassigned edges.
    struct Level<B> {
        pos: usize,
        untried: B,
    }
    let mut stack: Vec<Level<B>> = Vec::new();

    loop {
        let rem = unassigned.len() - stack.len();
        if rem == 0 {
            return true;
        }

        // MRV: pick the unassigned edge with the fewest available colors.
        let mut best_pos = 0usize;
        let mut best_avail = B::ZERO;
        let mut best_count = u32::MAX;
        for (pos, &idx) in unassigned[..rem].iter().enumerate() {
            let (u, v) = edges[idx];
            let avail = all_colors & !(used[u] | used[v]);
            let cnt = avail.count_ones();
            if cnt < best_count {
                best_count = cnt;
                best_pos = pos;
                best_avail = avail;
                if cnt <= 1 {
                    break;
                }
            }
        }
        if best_count > 0 {
            unassigned.swap(best_pos, rem - 1);
            stack.push(Level {
                pos: best_pos,
                untried: best_avail,
            });
        }

        // Give the latest edge its next color, backing up while there is none.
        loop {
            let last = unassigned.len() - stack.len();
            let Some(level) = stack.last_mut() else {
                return false;
            };
            let edge = unassigned[last];
            let (u, v) = edges[edge];
            if colors[edge] != usize::MAX {
                let bit = B::bit(colors[edge]);
                used[u] ^= bit;
                used[v] ^= bit;
                colors[edge] = usize::MAX;
            }
            if level.untried == B::ZERO {
                unassigned.swap(level.pos, last);
                stack.pop();
                continue;
            }
            let c = level.untried.trailing_zeros() as usize;
            level.untried.clear_lowest();
            colors[edge] = c;
            used[u] |= B::bit(c);
            used[v] |= B::bit(c);
            break;
        }
    }
}

/// Fast boolean 3-edge-colorability test for graphs with `Δ <= 3`, using byte-sized indices when
/// the graph is small enough.
fn is_3_edge_colorable_bool<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    let m = g.m();
    if m == 0 {
        return true;
    }
    if m > 192 || n > 128 {
        return is_k_edge_colorable(g, 3).is_some();
    }
    let mut max_deg = 0usize;
    let mut max_v = 0usize;
    for u in 0..n {
        let d = g.degree(u);
        if d > 3 {
            return false;
        }
        if d > max_deg {
            max_deg = d;
            max_v = u;
        }
    }

    let mut edges = [(0u8, 0u8); 192];
    let mut unassigned = [0u8; 192];
    let mut rem = 0usize;
    let mut used = vec![0u8; n];
    let mut next_c = 0u8;
    for u in 0..n {
        if u + 1 >= n {
            continue;
        }
        let mut mask = g.row(u) & B::at_least(u + 1);
        while mask != B::ZERO {
            let v = mask.trailing_zeros() as usize;
            if u == max_v || v == max_v {
                let bit = 1u8 << next_c;
                used[u] |= bit;
                used[v] |= bit;
                next_c += 1;
            } else {
                edges[rem] = (u as u8, v as u8);
                unassigned[rem] = rem as u8;
                rem += 1;
            }
            mask.clear_lowest();
        }
    }

    fn bt3(edges: &[(u8, u8); 192], used: &mut [u8], un: &mut [u8]) -> bool {
        let rem = un.len();
        if rem == 0 {
            return true;
        }
        let mut best_pos = 0usize;
        let mut best_avail = 0u8;
        let mut best_count = u32::MAX;
        for (pos, &idx) in un.iter().enumerate() {
            let (u, v) = edges[idx as usize];
            let avail = 0b111u8 & !(used[u as usize] | used[v as usize]);
            let cnt = avail.count_ones();
            if cnt == 0 {
                return false;
            }
            if cnt < best_count {
                best_count = cnt;
                best_pos = pos;
                best_avail = avail;
                if cnt == 1 {
                    break;
                }
            }
        }
        let last = rem - 1;
        un.swap(best_pos, last);
        let (u, v) = edges[un[last] as usize];
        let mut mask = best_avail;
        while mask != 0 {
            let c = mask.trailing_zeros() as u8;
            let bit = 1u8 << c;
            used[u as usize] |= bit;
            used[v as usize] |= bit;
            if bt3(edges, used, &mut un[..last]) {
                return true;
            }
            used[u as usize] ^= bit;
            used[v as usize] ^= bit;
            mask &= mask - 1;
        }
        un.swap(best_pos, last);
        false
    }

    bt3(&edges, &mut used, &mut unassigned[..rem])
}

/// Returns the chromatic index `χ'(g)` (`Δ` or `Δ + 1` per Vizing's theorem).
pub fn chromatic_index<B: Bits>(g: &Graph<B>) -> usize {
    let max_deg = (0..g.n()).map(|u| g.degree(u)).max().unwrap_or(0);
    if max_deg == 0 {
        return 0;
    }
    let colorable = if max_deg == 3 {
        is_3_edge_colorable_bool(g)
    } else {
        is_k_edge_colorable(g, max_deg).is_some()
    };
    if colorable {
        max_deg
    } else {
        max_deg + 1
    }
}

fn short_cycle_penalty<B: Bits>(g: &Graph<B>) -> usize {
    g.total_triangles() * 3 + g.total_c4()
}

/// Searches connected cubic (3-regular) bridgeless graphs via degree-preserving
/// `two_switch` mutations for a snark (`χ' == 4`).
pub fn find_snark<B: Bits>(n: usize, max_iters: usize, seed: u64) -> Option<Graph<B>> {
    if n < 4 || n > B::CAPACITY || n % 2 != 0 {
        return None;
    }

    let base = regular_circulant(n, 3)?;
    let mut rng = Rng::new(seed);
    let restart_interval = (max_iters / 8).max(500);

    let base_edges = base.edge_list();
    let base_score = short_cycle_penalty(&base);
    let mut g = base.clone();
    let mut edges = base_edges.clone();
    let mut cur_score = base_score;
    let m = edges.len();

    if is_bridgeless(&g) && !is_3_edge_colorable_bool(&g) {
        return Some(g);
    }

    for iter in 0..max_iters {
        if iter > 0 && iter % restart_interval == 0 {
            g = base.clone();
            edges.copy_from_slice(&base_edges);
            cur_score = base_score;
        }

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

        let new_score = short_cycle_penalty(&g);
        if new_score <= cur_score || rng.next_f64() < 0.25 {
            edges[i] = (u, y);
            edges[j] = (x, v);
            cur_score = new_score;

            if is_bridgeless(&g) && !is_3_edge_colorable_bool(&g) {
                return Some(g);
            }
        } else {
            g.two_switch(u, y, x, v);
        }
    }

    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::BitGraph;

    #[test]
    fn k4_is_bridgeless_and_3_edge_colorable() {
        let mut g = BitGraph::empty(4);
        for u in 0..4 {
            for v in (u + 1)..4 {
                g.add_edge(u, v);
            }
        }
        assert!(is_bridgeless(&g));
        assert!(is_k_edge_colorable(&g, 3).is_some());
        assert_eq!(chromatic_index(&g), 3);
    }

    #[test]
    fn c5_is_bridgeless_and_chi_prime_3() {
        let mut g = BitGraph::empty(5);
        for u in 0..5 {
            g.add_edge(u, (u + 1) % 5);
        }
        assert!(is_bridgeless(&g));
        assert!(is_k_edge_colorable(&g, 2).is_none());
        assert_eq!(chromatic_index(&g), 3);
    }

    #[test]
    fn barbell_with_bridge_is_not_bridgeless() {
        let mut g = BitGraph::empty(6);
        // Triangle 1: 0-1-2
        g.add_edge(0, 1);
        g.add_edge(1, 2);
        g.add_edge(2, 0);
        // Triangle 2: 3-4-5
        g.add_edge(3, 4);
        g.add_edge(4, 5);
        g.add_edge(5, 3);
        // Bridge: 2-3
        g.add_edge(2, 3);
        assert!(g.is_connected());
        assert!(!is_bridgeless(&g));
    }

    #[test]
    fn benchmark_b7_find_snark_n10() {
        let g = find_snark::<u128>(10, 50_000, 42).expect("should find Petersen snark for n=10");
        assert_eq!(g.n(), 10);
        assert!(g.is_connected());
        assert!(g.degrees().into_iter().all(|d| d == 3));
        assert!(is_bridgeless(&g));
        assert_eq!(chromatic_index(&g), 4);
        assert_eq!(g.girth(), Some(5));
    }
}
