use std::collections::HashMap;

use crate::graph::builders::Rng;
use crate::graph::bits::Bits;
use crate::graph::{BitGraph, Graph};
use crate::props::spectral::adjacency_spectrum;

/// Run 1-WL color refinement jointly on `a` and `b`.
/// Returns `Some((colors_a, colors_b))` with canonical shared color IDs if the
/// color histograms match at every refinement step, or `None` if they diverge.
fn wl_color_refinement<B: Bits>(a: &Graph<B>, b: &Graph<B>) -> Option<(Vec<usize>, Vec<usize>)> {
    let n = a.n();
    let mut colors_a = a.degrees();
    let mut colors_b = b.degrees();

    let total_deg = 2 * a.m() + 2 * b.m();
    let mut nbr_pool: Vec<usize> = Vec::with_capacity(total_deg);
    // (cur_color, pool_offset, deg, is_b, vertex)
    let mut sigs: Vec<(usize, usize, usize, bool, usize)> = Vec::with_capacity(2 * n);
    let mut next_a = vec![0usize; n];
    let mut next_b = vec![0usize; n];
    let mut prev_num_colors = 0usize;

    loop {
        nbr_pool.clear();
        sigs.clear();

        let mut push_graph = |g: &Graph<B>, cur: &[usize], is_b: bool| {
            for u in 0..n {
                let start = nbr_pool.len();
                let mut mask = g.row(u);
                while mask != B::ZERO {
                    let v = mask.trailing_zeros() as usize;
                    nbr_pool.push(cur[v]);
                    mask.clear_lowest();
                }
                let len = nbr_pool.len() - start;
                nbr_pool[start..start + len].sort_unstable();
                sigs.push((cur[u], start, len, is_b, u));
            }
        };

        push_graph(a, &colors_a, false);
        push_graph(b, &colors_b, true);

        sigs.sort_unstable_by(|x, y| {
            x.0.cmp(&y.0)
                .then_with(|| nbr_pool[x.1..x.1 + x.2].cmp(&nbr_pool[y.1..y.1 + y.2]))
        });

        let mut cur_id = 0usize;
        let mut ca = 0usize;
        let mut cb = 0usize;
        let mut first = sigs[0];
        if first.3 {
            next_b[first.4] = 0;
            cb = 1;
        } else {
            next_a[first.4] = 0;
            ca = 1;
        }

        for &entry in &sigs[1..] {
            let same = entry.0 == first.0
                && entry.2 == first.2
                && nbr_pool[entry.1..entry.1 + entry.2]
                    == nbr_pool[first.1..first.1 + first.2];
            if !same {
                if ca != cb {
                    return None;
                }
                cur_id += 1;
                ca = 0;
                cb = 0;
                first = entry;
            }
            if entry.3 {
                next_b[entry.4] = cur_id;
                cb += 1;
            } else {
                next_a[entry.4] = cur_id;
                ca += 1;
            }
        }
        if ca != cb {
            return None;
        }

        let num_colors = cur_id + 1;
        std::mem::swap(&mut colors_a, &mut next_a);
        std::mem::swap(&mut colors_b, &mut next_b);

        if num_colors == prev_num_colors || num_colors == n {
            return Some((colors_a, colors_b));
        }
        prev_num_colors = num_colors;
    }
}

/// Exact graph isomorphism test between `a` and `b` using degree check,
/// 1-WL color refinement partitioning, and backtracking with adjacency-consistency checks.
pub fn are_isomorphic<B: Bits>(a: &Graph<B>, b: &Graph<B>) -> bool {
    let n = a.n();
    if n != b.n() || a.m() != b.m() {
        return false;
    }
    if n <= 2 {
        return true;
    }

    let mut deg_a = a.degrees();
    let mut deg_b = b.degrees();
    deg_a.sort_unstable();
    deg_b.sort_unstable();
    if deg_a != deg_b {
        return false;
    }

    let (colors_a, colors_b) = match wl_color_refinement(a, b) {
        Some(pair) => pair,
        None => return false,
    };

    let num_colors = colors_a.iter().copied().max().map_or(0, |m| m + 1);
    let mut class_a = vec![Vec::new(); num_colors];
    let mut class_b = vec![Vec::new(); num_colors];
    for u in 0..n {
        class_a[colors_a[u]].push(u);
        class_b[colors_b[u]].push(u);
    }

    for c in 0..num_colors {
        if class_a[c].len() != class_b[c].len() {
            return false;
        }
    }

    // Order vertices of `a` by increasing color class size so singletons are matched first.
    let mut color_order: Vec<usize> = (0..num_colors).collect();
    color_order.sort_by_key(|&c| class_a[c].len());
    let mut order = Vec::with_capacity(n);
    for c in color_order {
        order.extend_from_slice(&class_a[c]);
    }

    let mut map_a_to_b = vec![usize::MAX; n];

    fn backtrack<B: Bits>(
        idx: usize,
        a: &Graph<B>,
        b: &Graph<B>,
        order: &[usize],
        colors_a: &[usize],
        class_b: &[Vec<usize>],
        map_a_to_b: &mut [usize],
        mapped_a: B,
        mapped_b: B,
    ) -> bool {
        if idx == order.len() {
            return true;
        }
        let u = order[idx];
        let c = colors_a[u];

        // Compute the exact required neighbor mask in `b` among already-mapped vertices.
        let mut m = a.row(u) & mapped_a;
        let mut req_b = B::ZERO;
        while m != B::ZERO {
            let prev_u = m.trailing_zeros() as usize;
            req_b |= B::bit(map_a_to_b[prev_u]);
            m.clear_lowest();
        }

        let next_mapped_a = mapped_a | B::bit(u);
        for &v in &class_b[c] {
            let v_bit = B::bit(v);
            if (mapped_b & v_bit) != B::ZERO {
                continue;
            }
            if (b.row(v) & mapped_b) != req_b {
                continue;
            }
            map_a_to_b[u] = v;
            if backtrack(
                idx + 1,
                a,
                b,
                order,
                colors_a,
                class_b,
                map_a_to_b,
                next_mapped_a,
                mapped_b | v_bit,
            ) {
                return true;
            }
            map_a_to_b[u] = usize::MAX;
        }
        false
    }

    backtrack(0, a, b, &order, &colors_a, &class_b, &mut map_a_to_b, B::ZERO, B::ZERO)
}

fn spectrum_key(spec: &[f64]) -> Vec<i64> {
    spec.iter().map(|&x| (x * 1e4).round() as i64).collect()
}

fn graph_from_edge_mask(n: usize, mask: u64) -> BitGraph {
    let mut g = BitGraph::empty(n);
    let mut bit = 0u32;
    for u in 0..n {
        for v in (u + 1)..n {
            if (mask >> bit) & 1 == 1 {
                g.add_edge(u, v);
            }
            bit += 1;
        }
    }
    g
}

fn random_connected_graph(n: usize, rng: &mut Rng) -> BitGraph {
    let mut g = BitGraph::empty(n);
    if n <= 1 {
        return g;
    }

    // Build a random permutation to create a random spanning tree.
    let mut perm_buf = [0usize; 128];
    for i in 0..n {
        perm_buf[i] = i;
    }
    let perm = &mut perm_buf[..n];
    for i in (1..n).rev() {
        let j = rng.next_usize(i + 1);
        perm.swap(i, j);
    }
    for i in 1..n {
        let parent_idx = rng.next_usize(i);
        g.add_edge(perm[i], perm[parent_idx]);
    }

    let max_edges = n * (n - 1) / 2;
    let remaining_edges = max_edges - (n - 1);
    if remaining_edges > 0 {
        let target_extra = rng.next_usize(remaining_edges + 1);
        let mut non_edges = Vec::with_capacity(remaining_edges);
        for u in 0..n {
            for v in (u + 1)..n {
                if !g.has_edge(u, v) {
                    non_edges.push((u, v));
                }
            }
        }
        for i in 0..target_extra {
            let j = i + rng.next_usize(non_edges.len() - i);
            non_edges.swap(i, j);
            let (u, v) = non_edges[i];
            g.add_edge(u, v);
        }
    }

    g
}

fn spectra_match(a: &[f64], b: &[f64], tol: f64) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| (x - y).abs() <= tol)
}

/// Search for a pair of non-isomorphic cospectral connected `n`-vertex graphs.
/// For `n <= 5`, exhaustively checks connected labeled graphs (up to `max_candidates`).
/// For larger `n`, samples connected graphs and buckets by rounded sorted adjacency spectrum.
pub fn find_cospectral_pair(
    n: usize,
    max_candidates: usize,
    seed: u64,
) -> Option<(BitGraph, BitGraph)> {
    if n == 0 || max_candidates == 0 {
        return None;
    }

    const TOL: f64 = 1e-6;
    let mut buckets: HashMap<Vec<i64>, Vec<(BitGraph, Vec<f64>)>> = HashMap::new();

    let mut check_candidate = |g: BitGraph| -> Option<(BitGraph, BitGraph)> {
        let spec = adjacency_spectrum(&g);
        let key = spectrum_key(&spec);
        let entry = buckets.entry(key).or_default();
        let mut seen_iso = false;
        for (existing, existing_spec) in entry.iter() {
            if spectra_match(existing_spec, &spec, TOL) {
                if !are_isomorphic(existing, &g) {
                    return Some((existing.clone(), g));
                }
                seen_iso = true;
            }
        }
        if !seen_iso {
            entry.push((g, spec));
        }
        None
    };

    if n <= 5 {
        let num_pairs = n * (n - 1) / 2;
        let total = 1u64 << num_pairs;
        let mut checked = 0usize;
        for mask in 0..total {
            if checked >= max_candidates {
                break;
            }
            let g = graph_from_edge_mask(n, mask);
            if !g.is_connected() {
                continue;
            }
            checked += 1;
            if let Some(pair) = check_candidate(g) {
                return Some(pair);
            }
        }
        return None;
    }

    let mut rng = Rng::new(seed);
    for _ in 0..max_candidates {
        let g = random_connected_graph(n, &mut rng);
        if let Some(pair) = check_candidate(g) {
            return Some(pair);
        }
    }

    None
}

/// Try `n = 1..=max_n` and return the first non-isomorphic cospectral connected pair `(n, a, b)`.
pub fn smallest_cospectral_connected_pair(
    max_n: usize,
    max_candidates: usize,
    seed: u64,
) -> Option<(usize, BitGraph, BitGraph)> {
    for n in 1..=max_n {
        if let Some((a, b)) = find_cospectral_pair(n, max_candidates, seed.wrapping_add(n as u64)) {
            return Some((n, a, b));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::props::spectral::are_cospectral;

    #[test]
    fn isomorphism_c5_relabeled_and_c6_vs_two_k3() {
        // Two differently labeled C_5 graphs.
        let mut c5_a = BitGraph::empty(5);
        for i in 0..5 {
            c5_a.add_edge(i, (i + 1) % 5);
        }
        let perm = [2, 0, 4, 1, 3];
        let mut c5_b = BitGraph::empty(5);
        for i in 0..5 {
            c5_b.add_edge(perm[i], perm[(i + 1) % 5]);
        }
        assert!(are_isomorphic(&c5_a, &c5_b));

        // C_6 vs two disjoint K_3 graphs (both 2-regular on 6 vertices).
        let mut c6 = BitGraph::empty(6);
        for i in 0..6 {
            c6.add_edge(i, (i + 1) % 6);
        }
        let mut two_k3 = BitGraph::empty(6);
        two_k3.add_edge(0, 1);
        two_k3.add_edge(1, 2);
        two_k3.add_edge(2, 0);
        two_k3.add_edge(3, 4);
        two_k3.add_edge(4, 5);
        two_k3.add_edge(5, 3);
        assert!(!are_isomorphic(&c6, &two_k3));
    }

    #[test]
    fn the_smallest_cospectral_connected_pair_has_six_vertices() {
        let (n, a, b) = smallest_cospectral_connected_pair(6, 20_000, 42)
            .expect("should find a connected cospectral non-isomorphic pair on n <= 6");
        assert_eq!(n, 6);
        assert!(a.is_connected());
        assert!(b.is_connected());
        assert!(are_cospectral(&a, &b, 1e-6));
        assert!(!are_isomorphic(&a, &b));
    }
}
