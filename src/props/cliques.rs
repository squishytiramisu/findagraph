use crate::graph::bits::Bits;
use crate::graph::Graph;

/// Returns `true` if `g` contains a clique of size `k`.
///
/// Uses bitset branch-and-bound with candidate-size pruning and exits
/// immediately upon finding a clique of size `k`.
pub fn has_clique_of_size<B: Bits>(g: &Graph<B>, k: usize) -> bool {
    let n = g.n();
    if k == 0 {
        return true;
    }
    if k > n {
        return false;
    }
    if k == 1 {
        return n >= 1;
    }
    if k == 2 {
        return g.m() > 0;
    }
    if k == 3 {
        for u in 0..n {
            let mut nbrs = g.row(u) & B::at_least(u + 1);
            while nbrs != B::ZERO {
                let v = nbrs.trailing_zeros() as usize;
                if (g.row(u) & g.row(v)) != B::ZERO {
                    return true;
                }
                nbrs.clear_lowest();
            }
        }
        return false;
    }
    search_clique_of_size(g, B::first(n), k)
}

fn search_clique_of_size<B: Bits>(g: &Graph<B>, mut cand: B, needed: usize) -> bool {
    if needed == 0 {
        return true;
    }
    while (cand.count_ones() as usize) >= needed {
        let v = cand.trailing_zeros() as usize;
        cand &= !B::bit(v);
        if needed == 1 {
            return true;
        }
        let next = cand & g.row(v);
        if (next.count_ones() as usize) >= needed - 1 && search_clique_of_size(g, next, needed - 1)
        {
            return true;
        }
    }
    false
}

/// Returns the exact clique number ω(g) (size of the largest clique).
pub fn clique_number<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    if n == 0 {
        return 0;
    }
    if g.m() == 0 {
        return 1;
    }
    let mut best = 2usize;
    let all = B::first(n);
    max_clique_bnb(g, all, 0, &mut best);
    best
}

fn max_clique_bnb<B: Bits>(g: &Graph<B>, mut cand: B, size: usize, best: &mut usize) {
    if cand == B::ZERO {
        if size > *best {
            *best = size;
        }
        return;
    }
    while size + (cand.count_ones() as usize) > *best {
        let v = cand.trailing_zeros() as usize;
        cand &= !B::bit(v);
        let next = cand & g.row(v);
        if next == B::ZERO {
            if size + 1 > *best {
                *best = size + 1;
            }
        } else if size + 1 + (next.count_ones() as usize) > *best {
            max_clique_bnb(g, next, size + 1, best);
        }
    }
}

/// Returns the exact independence number α(g) via `clique_number` of the complement graph.
pub fn independence_number<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    if n == 0 {
        return 0;
    }
    let mut comp: Graph<B> = Graph::empty(n);
    for u in 0..n {
        for v in (u + 1)..n {
            if !g.has_edge(u, v) {
                comp.add_edge(u, v);
            }
        }
    }
    clique_number(&comp)
}

/// Returns a valid proper `k`-coloring of `g` if one exists, using DSATUR backtracking
/// with bitset saturation tracking and color symmetry breaking.
pub fn is_k_colorable<B: Bits>(g: &Graph<B>, k: usize) -> Option<Vec<usize>> {
    let n = g.n();
    if n == 0 {
        return Some(Vec::new());
    }
    if k == 0 {
        return None;
    }
    if k == 1 {
        return if g.m() == 0 { Some(vec![0; n]) } else { None };
    }
    if k >= n {
        return Some((0..n).collect());
    }

    let degrees = g.degrees();
    let mut colors = vec![usize::MAX; n];
    let mut sat_mask = vec![B::ZERO; n];
    let all = B::first(n);

    if dsatur_backtrack(g, k, &degrees, all, &mut colors, &mut sat_mask) {
        Some(colors)
    } else {
        None
    }
}

/// Exhaustive DSATUR search. Keeps its own stack, because a recursion as deep as the vertex count
/// does not fit the call stack that browsers give to WebAssembly.
fn dsatur_backtrack<B: Bits>(
    g: &Graph<B>,
    k: usize,
    degrees: &[usize],
    mut uncolored: B,
    colors: &mut [usize],
    sat_mask: &mut [B],
) -> bool {
    /// One colored vertex.
    struct Level<B> {
        u: usize,
        next_color: usize,
        colors_used_before: usize,
        /// Neighbors whose saturation grew with the current color of `u`.
        changed: B,
    }
    let mut stack: Vec<Level<B>> = Vec::new();
    let mut num_used = 0;

    loop {
        if uncolored == B::ZERO {
            return true;
        }

        // Choose uncolored vertex with maximum saturation degree, breaking ties by degree.
        let mut best_u = 0usize;
        let mut best_sat = 0u32;
        let mut best_deg = 0usize;
        let mut first = true;
        let mut rem = uncolored;
        while rem != B::ZERO {
            let u = rem.trailing_zeros() as usize;
            let sat = sat_mask[u].count_ones();
            let deg = degrees[u];
            if first || sat > best_sat || (sat == best_sat && deg > best_deg) {
                first = false;
                best_u = u;
                best_sat = sat;
                best_deg = deg;
            }
            rem.clear_lowest();
        }

        // Immediate dead-end if saturation already covers all k colors.
        if (best_sat as usize) < k {
            uncolored &= !B::bit(best_u);
            stack.push(Level {
                u: best_u,
                next_color: 0,
                colors_used_before: num_used,
                changed: B::ZERO,
            });
        }

        // Give the latest vertex its next possible color, backing up while there is none.
        loop {
            let Some(level) = stack.last_mut() else {
                return false;
            };
            let u = level.u;
            if colors[u] != usize::MAX {
                let bit = B::bit(colors[u]);
                while level.changed != B::ZERO {
                    let v = level.changed.trailing_zeros() as usize;
                    sat_mask[v] &= !bit;
                    level.changed.clear_lowest();
                }
            }
            let max_c = level.colors_used_before.min(k - 1);
            let Some(c) = (level.next_color..=max_c).find(|&c| !sat_mask[u].has(c)) else {
                colors[u] = usize::MAX;
                uncolored |= B::bit(u);
                stack.pop();
                continue;
            };
            level.next_color = c + 1;
            colors[u] = c;
            let mut nbrs = g.row(u) & uncolored;
            while nbrs != B::ZERO {
                let v = nbrs.trailing_zeros() as usize;
                if !sat_mask[v].has(c) {
                    sat_mask[v] |= B::bit(c);
                    level.changed |= B::bit(v);
                }
                nbrs.clear_lowest();
            }
            num_used = level.colors_used_before.max(c + 1);
            break;
        }
    }
}

/// Returns the exact chromatic number χ(g): the smallest `k` for which `is_k_colorable(g, k)` returns `Some`.
pub fn chromatic_number<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    if n == 0 {
        return 0;
    }
    if g.m() == 0 {
        return 1;
    }
    let lower = clique_number(g).max(2);
    for k in lower..=n {
        if is_k_colorable(g, k).is_some() {
            return k;
        }
    }
    n
}

/// Edges whose removal leaves the independence number unchanged. A graph without any is α-critical.
///
/// Removing `uv` helps only an independent set that contains `u` and `v` and has one vertex more
/// than the largest one before, so the rest of it avoids the neighbors of both.
pub fn num_noncritical_edges<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    let complement = crate::cat::functor::complement(g);
    let alpha = clique_number(&complement);
    let critical = |u: usize, v: usize| {
        let rest = B::first(n) & !(g.row(u) | g.row(v));
        search_clique_of_size(&complement, rest, alpha - 1)
    };
    g.edge_list().into_iter().filter(|&(u, v)| !critical(u, v)).count()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::BitGraph;

    fn cycle(n: usize) -> BitGraph {
        let mut g = BitGraph::empty(n);
        for i in 0..n {
            g.add_edge(i, (i + 1) % n);
        }
        g
    }

    fn complete(n: usize) -> BitGraph {
        let mut g = BitGraph::empty(n);
        for u in 0..n {
            for v in (u + 1)..n {
                g.add_edge(u, v);
            }
        }
        g
    }

    fn assert_valid_coloring(g: &BitGraph, k: usize, coloring: &[usize]) {
        assert_eq!(coloring.len(), g.n());
        for &c in coloring {
            assert!(c < k, "color {c} out of range 0..{k}");
        }
        for (u, v) in g.edge_list() {
            assert_ne!(
                coloring[u], coloring[v],
                "adjacent vertices ({u}, {v}) share color {}",
                coloring[u]
            );
        }
    }

    #[test]
    fn sanity_empty_k4_c5() {
        let empty = BitGraph::empty(0);
        assert!(has_clique_of_size(&empty, 0));
        assert!(!has_clique_of_size(&empty, 1));
        assert_eq!(clique_number(&empty), 0);
        assert_eq!(independence_number(&empty), 0);
        assert_eq!(chromatic_number(&empty), 0);

        let edgeless = BitGraph::empty(5);
        assert_eq!(clique_number(&edgeless), 1);
        assert_eq!(independence_number(&edgeless), 5);
        assert_eq!(chromatic_number(&edgeless), 1);

        let k4 = complete(4);
        assert!(has_clique_of_size(&k4, 4));
        assert!(!has_clique_of_size(&k4, 5));
        assert_eq!(clique_number(&k4), 4);
        assert_eq!(independence_number(&k4), 1);
        assert!(is_k_colorable(&k4, 3).is_none());
        let col4 = is_k_colorable(&k4, 4).expect("K4 is 4-colorable");
        assert_valid_coloring(&k4, 4, &col4);
        assert_eq!(chromatic_number(&k4), 4);

        let c5 = cycle(5);
        assert!(has_clique_of_size(&c5, 2));
        assert!(!has_clique_of_size(&c5, 3));
        assert_eq!(clique_number(&c5), 2);
        assert_eq!(independence_number(&c5), 2);
        assert!(is_k_colorable(&c5, 2).is_none());
        let col3 = is_k_colorable(&c5, 3).expect("C5 is 3-colorable");
        assert_valid_coloring(&c5, 3, &col3);
        assert_eq!(chromatic_number(&c5), 3);
    }
}
