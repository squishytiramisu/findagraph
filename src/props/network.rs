//! Network statistics: clustering, assortativity, efficiency, betweenness and degree entropy.

use crate::graph::bits::Bits;
use crate::graph::Graph;

/// Names of the properties in this module.
pub const NETWORK_PROPERTIES: &[&str] = &[
    "transitivity",
    "avg_clustering",
    "assortativity",
    "global_efficiency",
    "central_point_dominance",
    "degree_entropy",
];

/// Neighbors of every vertex as one flat array. A search from every vertex reads each row `n`
/// times, and walking a list costs its length where walking a wide row costs the whole width.
pub(crate) struct NeighborLists {
    starts: Vec<usize>,
    /// `u16` holds every vertex number, since no row type is wider than 16,384 bits.
    nbrs: Vec<u16>,
}

impl NeighborLists {
    pub fn new<B: Bits>(g: &Graph<B>) -> Self {
        let n = g.n();
        let mut starts = Vec::with_capacity(n + 1);
        let mut nbrs = Vec::with_capacity(2 * g.m());
        starts.push(0);
        for row in g.rows() {
            nbrs.extend((0..n).filter(|&v| row.has(v)).map(|v| v as u16));
            starts.push(nbrs.len());
        }
        NeighborLists { starts, nbrs }
    }

    #[inline]
    pub fn of(&self, u: usize) -> impl Iterator<Item = usize> + '_ {
        self.nbrs[self.starts[u]..self.starts[u + 1]].iter().map(|&v| v as usize)
    }
}

/// Twice the number of triangles at each vertex.
fn doubled_triangles<B: Bits>(g: &Graph<B>) -> Vec<usize> {
    let mut out = vec![0usize; g.n()];
    for u in 0..g.n() {
        let mut mask = g.row(u) & B::first(u);
        while mask != B::ZERO {
            let v = mask.trailing_zeros() as usize;
            mask.clear_lowest();
            let common = g.common_neighbors(u, v);
            out[u] += common;
            out[v] += common;
        }
    }
    out
}

/// Fraction of the paths of length two whose ends are adjacent, 0 without such paths.
fn transitivity<B: Bits>(g: &Graph<B>) -> f64 {
    // Both counts are doubled: each path is counted once per direction. They can pass 2^32, which
    // is where `usize` ends in WebAssembly.
    let paths: u64 = g.degrees().into_iter().map(|d| (d * d.saturating_sub(1)) as u64).sum();
    if paths == 0 {
        return 0.0;
    }
    doubled_triangles(g).into_iter().map(|t| t as u64).sum::<u64>() as f64 / paths as f64
}

/// Mean over all vertices of the fraction of neighbor pairs that are adjacent, which counts as 0
/// below degree 2.
fn avg_clustering<B: Bits>(g: &Graph<B>) -> f64 {
    if g.n() == 0 {
        return 0.0;
    }
    let sum = doubled_triangles(g)
        .into_iter()
        .zip(g.degrees())
        .filter(|&(_, d)| d >= 2)
        .fold(0.0, |sum, (t, d)| sum + t as f64 / (d * (d - 1)) as f64);
    sum / g.n() as f64
}

/// Newman's degree assortativity: the correlation between the degrees at both ends of an edge.
/// Undefined if all those degrees are equal.
///
/// With both directions of each edge, the sums over the `2m` ends are `Σ d^2` for the degree,
/// `Σ d^3` for its square and `Σ_u d_u Σ_{v ~ u} d_v` for the product, all of them integers.
fn assortativity<B: Bits>(g: &Graph<B>) -> Option<f64> {
    let degs = g.degrees();
    let ends = 2 * g.m() as i128;
    let mut sum = 0i128;
    let mut squares = 0i128;
    let mut products = 0i128;
    for (u, &d) in degs.iter().enumerate() {
        let mut around = 0usize;
        let mut mask = g.row(u);
        while mask != B::ZERO {
            around += degs[mask.trailing_zeros() as usize];
            mask.clear_lowest();
        }
        let d = d as i128;
        sum += d * d;
        squares += d * d * d;
        products += d * around as i128;
    }
    let variance = ends * squares - sum * sum;
    (variance != 0).then(|| (ends * products - sum * sum) as f64 / variance as f64)
}

/// Mean of `1 / distance` over all pairs of vertices, unreachable ones giving 0.
fn global_efficiency<B: Bits>(g: &Graph<B>) -> f64 {
    let n = g.n();
    if n < 2 {
        return 0.0;
    }
    let nbrs = NeighborLists::new(g);
    // Ordered pairs at each distance: exact, so rounding does not grow with the pair count.
    let mut pairs_at = vec![0usize; n];
    let mut dist = vec![usize::MAX; n];
    let mut queue: Vec<usize> = Vec::with_capacity(n);
    for s in 0..n {
        dist[s] = 0;
        queue.push(s);
        let mut head = 0;
        // Once every vertex is found the rest of the queue has nothing to add.
        while head < queue.len() && queue.len() < n {
            let u = queue[head];
            head += 1;
            for v in nbrs.of(u) {
                if dist[v] == usize::MAX {
                    dist[v] = dist[u] + 1;
                    pairs_at[dist[v]] += 1;
                    queue.push(v);
                }
            }
        }
        for u in queue.drain(..) {
            dist[u] = usize::MAX;
        }
    }
    let sum = (1..n).fold(0.0, |sum, d| sum + pairs_at[d] as f64 / d as f64);
    sum / (n * (n - 1)) as f64
}

/// A number of shortest paths, `mantissa * 2^(512 * scale)`. There can be `3^(n / 3)` of them,
/// which overflows an `f64` from about 1,900 vertices on.
#[derive(Clone, Copy)]
struct PathCount {
    /// At least 1 and below `2^512`, except for a count of 0.
    mantissa: f64,
    scale: i32,
}

impl PathCount {
    const ZERO: Self = PathCount { mantissa: 0.0, scale: 0 };
    const ONE: Self = PathCount { mantissa: 1.0, scale: 0 };
    /// `2^512`
    const UNIT: f64 = f64::from_bits((1023 + 512) << 52);

    #[inline]
    fn add(&mut self, other: Self) {
        if self.scale == other.scale {
            self.mantissa += other.mantissa;
        } else {
            let (big, small) = if self.scale > other.scale { (*self, other) } else { (other, *self) };
            self.mantissa = big.mantissa + small.mantissa * Self::UNIT.powi(small.scale - big.scale);
            self.scale = big.scale;
        }
        if self.mantissa >= Self::UNIT {
            self.mantissa /= Self::UNIT;
            self.scale += 1;
        }
    }

    /// `self / other`
    #[inline]
    fn ratio(self, other: Self) -> f64 {
        let ratio = self.mantissa / other.mantissa;
        if self.scale == other.scale {
            ratio
        } else {
            ratio * Self::UNIT.powi(self.scale - other.scale)
        }
    }
}

/// Betweenness of every vertex over ordered pairs of other vertices, not normalised, by Brandes'
/// algorithm. Also returns the sum of all values, which is exact: a pair at distance `d` gives
/// each of its shortest paths' `d - 1` inner vertices a share, and so `d - 1` in total.
fn betweenness<B: Bits>(g: &Graph<B>) -> (Vec<f64>, u64) {
    let n = g.n();
    let nbrs = NeighborLists::new(g);
    let mut total = vec![0.0f64; n];
    let mut sum = 0u64;
    let mut dist = vec![usize::MAX; n];
    let mut paths = vec![PathCount::ZERO; n];
    let mut dependency = vec![0.0f64; n];
    let mut queue: Vec<usize> = Vec::with_capacity(n);
    for s in 0..n {
        dist[s] = 0;
        paths[s] = PathCount::ONE;
        queue.push(s);
        let mut head = 0;
        while head < queue.len() {
            let u = queue[head];
            head += 1;
            for v in nbrs.of(u) {
                if dist[v] == usize::MAX {
                    dist[v] = dist[u] + 1;
                    sum += dist[u] as u64;
                    queue.push(v);
                }
                if dist[v] == dist[u] + 1 {
                    let through_u = paths[u];
                    paths[v].add(through_u);
                }
            }
        }
        // Vertices next to the source pass nothing on but to the source itself.
        for &w in queue[1..].iter().rev() {
            total[w] += dependency[w];
            if dist[w] == 1 {
                continue;
            }
            for v in nbrs.of(w) {
                if dist[v] + 1 == dist[w] {
                    dependency[v] += paths[v].ratio(paths[w]) * (1.0 + dependency[w]);
                }
            }
        }
        for u in queue.drain(..) {
            dist[u] = usize::MAX;
            paths[u] = PathCount::ZERO;
            dependency[u] = 0.0;
        }
    }
    (total, sum)
}

/// Freeman's centralization: how far the largest betweenness lies above the others on average,
/// from 0 (all equal) to 1 (a star).
fn central_point_dominance<B: Bits>(g: &Graph<B>) -> f64 {
    let n = g.n();
    if n < 3 {
        return 0.0;
    }
    let (values, sum) = betweenness(g);
    let max = values.into_iter().fold(0.0, f64::max);
    // Ordered pairs of other vertices, for a value of 1, times the `n - 1` of the mean.
    let scale = (n - 1) as f64 * ((n - 1) * (n - 2)) as f64;
    let value = (n as f64 * max - sum as f64) / scale;
    // Equal values come out as a rounding error of either sign; the result is no more exact than
    // this in any case.
    if value < 1e-13 { 0.0 } else { value }
}

/// Shannon entropy, in nats, of the degree of a random vertex.
fn degree_entropy<B: Bits>(g: &Graph<B>) -> f64 {
    let n = g.n();
    let mut count = vec![0usize; n];
    for d in g.degrees() {
        count[d] += 1;
    }
    count.into_iter().filter(|&c| c > 0).fold(0.0, |sum, c| {
        sum + c as f64 / n as f64 * (n as f64 / c as f64).ln()
    })
}

/// Evaluate a numeric property of this module. `None` if the name is unknown or the value undefined.
pub fn eval_network_num<B: Bits>(g: &Graph<B>, name: &str) -> Option<f64> {
    match name {
        "transitivity" => Some(transitivity(g)),
        "avg_clustering" => Some(avg_clustering(g)),
        "assortativity" => assortativity(g),
        "global_efficiency" => Some(global_efficiency(g)),
        "central_point_dominance" => Some(central_point_dominance(g)),
        "degree_entropy" => Some(degree_entropy(g)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::bits::Wide;
    use crate::graph::builders::Rng;
    use crate::graph::BitGraph;

    fn graph<B: Bits>(n: usize, edges: &[(usize, usize)]) -> Graph<B> {
        let mut g = Graph::empty(n);
        for &(u, v) in edges {
            g.add_edge(u, v);
        }
        g
    }

    fn assert_close(got: Option<f64>, want: Option<f64>, label: &str) {
        match (got, want) {
            (Some(a), Some(b)) => {
                assert!((a - b).abs() <= 1e-12 * b.abs().max(1.0), "{label}: {a} != {b}")
            }
            _ => assert_eq!(got, want, "{label}"),
        }
    }

    #[test]
    fn values_of_known_graphs() {
        let check = |label: &str, g: &BitGraph, expected: [Option<f64>; 6]| {
            for (name, want) in NETWORK_PROPERTIES.iter().zip(expected) {
                assert_close(eval_network_num(g, name), want, &format!("{label} {name}"));
            }
        };
        let zero = Some(0.0);
        for n in 0..3 {
            check("no edges", &BitGraph::empty(n), [zero, zero, None, zero, zero, zero]);
        }
        check("K_2", &graph(2, &[(0, 1)]), [zero, zero, None, Some(1.0), zero, zero]);
        check(
            "K_3",
            &graph(3, &[(0, 1), (0, 2), (1, 2)]),
            [Some(1.0), Some(1.0), None, Some(1.0), zero, zero],
        );
        // Star on 5 vertices: 4 pairs at distance 1 and 6 at distance 2; every edge joins the
        // center to a leaf; one vertex of degree 4 and four of degree 1.
        check(
            "K_{1,4}",
            &graph(5, &[(0, 1), (0, 2), (0, 3), (0, 4)]),
            [
                zero,
                zero,
                Some(-1.0),
                Some(0.7),
                Some(1.0),
                Some(0.2 * 5f64.ln() + 0.8 * 1.25f64.ln()),
            ],
        );
        // Triangle 0, 1, 2 with the leaf 3 at vertex 0. One triangle against 5 paths; clustering
        // 1/3, 1, 1, 0; both pairs 1-3 and 2-3 pass through vertex 0, giving it 2 of 3 pairs.
        check(
            "paw",
            &graph(4, &[(0, 1), (0, 2), (1, 2), (0, 3)]),
            [
                Some(0.6),
                Some(7.0 / 12.0),
                Some(-5.0 / 7.0),
                Some(5.0 / 6.0),
                Some(2.0 / 3.0),
                Some(0.5 * 4f64.ln() + 0.5 * 2f64.ln()),
            ],
        );
    }

    #[test]
    fn equal_betweenness_gives_exactly_zero() {
        for n in 3..40 {
            let cycle: Vec<_> = (0..n).map(|u| (u, (u + 1) % n)).collect();
            assert_eq!(central_point_dominance(&graph::<u128>(n, &cycle)), 0.0, "C_{n}");
        }
    }

    /// Every property straight from its definition, with distances and path counts of all pairs.
    fn by_definition<B: Bits>(g: &Graph<B>) -> [Option<f64>; 6] {
        let n = g.n();
        let mut dist = vec![vec![usize::MAX; n]; n];
        let mut paths = vec![vec![0.0; n]; n];
        for s in 0..n {
            // Walks of length `len` from `s`: the first ones to reach a vertex are its paths.
            let mut walks: Vec<f64> = (0..n).map(|v| f64::from(u8::from(v == s))).collect();
            for len in 0..n {
                for v in 0..n {
                    if walks[v] > 0.0 && dist[s][v] == usize::MAX {
                        (dist[s][v], paths[s][v]) = (len, walks[v]);
                    }
                }
                walks = (0..n)
                    .map(|v| (0..n).filter(|&w| g.has_edge(v, w)).map(|w| walks[w]).sum())
                    .collect();
            }
        }

        let (mut closed, mut triples, mut clustering) = (0.0, 0.0, 0.0);
        for v in 0..n {
            let (mut c, mut t) = (0.0, 0.0);
            for a in (0..n).filter(|&a| g.has_edge(v, a)) {
                for b in (0..a).filter(|&b| g.has_edge(v, b)) {
                    t += 1.0;
                    c += f64::from(u8::from(g.has_edge(a, b)));
                }
            }
            closed += c;
            triples += t;
            clustering += if t > 0.0 { c / t } else { 0.0 };
        }

        let mut ends = Vec::new();
        for (u, v) in g.edge_list() {
            ends.push((g.degree(u) as f64, g.degree(v) as f64));
            ends.push((g.degree(v) as f64, g.degree(u) as f64));
        }
        let mean = ends.iter().map(|e| e.0).sum::<f64>() / ends.len() as f64;
        let variance: f64 = ends.iter().map(|e| (e.0 - mean).powi(2)).sum();
        let covariance: f64 = ends.iter().map(|e| (e.0 - mean) * (e.1 - mean)).sum();
        let mixed = ends.iter().any(|e| e.0 != ends[0].0);

        let mut efficiency = 0.0;
        let mut between = vec![0.0; n];
        for s in 0..n {
            for t in (0..s).filter(|&t| dist[s][t] != usize::MAX) {
                efficiency += 1.0 / dist[s][t] as f64;
                for v in (0..n).filter(|&v| v != s && v != t && dist[s][v] != usize::MAX) {
                    if dist[s][v] + dist[v][t] == dist[s][t] {
                        between[v] += paths[s][v] * paths[v][t] / paths[s][t];
                    }
                }
            }
        }
        let pairs = |k: usize| (k * k.saturating_sub(1)) as f64 / 2.0;
        let max = between.iter().copied().fold(0.0, f64::max);
        let excess: f64 = between.iter().map(|b| (max - b) / pairs(n.max(3) - 1)).sum();

        let entropy = (0..n).fold(0.0, |sum, d| {
            let p = (0..n).filter(|&u| g.degree(u) == d).count() as f64 / n as f64;
            if p > 0.0 { sum - p * p.ln() } else { sum }
        });
        [
            Some(if triples > 0.0 { closed / triples } else { 0.0 }),
            Some(if n > 0 { clustering / n as f64 } else { 0.0 }),
            mixed.then(|| covariance / variance),
            Some(if n > 1 { efficiency / pairs(n) } else { 0.0 }),
            Some(if n > 2 { excess / (n - 1) as f64 } else { 0.0 }),
            Some(entropy),
        ]
    }

    #[test]
    fn random_graphs_match_the_definitions_at_every_width() {
        fn check<B: Bits>(n: usize, edges: &[(usize, usize)]) {
            let g = graph::<B>(n, edges);
            for (name, want) in NETWORK_PROPERTIES.iter().zip(by_definition(&g)) {
                assert_close(eval_network_num(&g, name), want, &format!("{name} {n} {edges:?}"));
            }
        }
        let mut rng = Rng::new(11);
        for case in 0..150 {
            let n = case % 11;
            let density = [15, 30, 50, 80][case % 4];
            let mut edges = Vec::new();
            for v in 0..n {
                edges.extend((0..v).filter(|_| rng.next_usize(100) < density).map(|u| (u, v)));
            }
            check::<u128>(n, &edges);
            check::<Wide<4>>(n, &edges);
            check::<Wide<256>>(n, &edges);
        }
    }

    #[test]
    fn path_counts_beyond_f64_keep_their_ratios() {
        // 3^k against 3^(k + 1) far past 1.8e308, and a sum of counts of different scale.
        let mut count = PathCount::ONE;
        for _ in 0..5000 {
            let previous = count;
            count.add(previous);
            count.add(previous);
            assert!(count.mantissa >= 1.0 && count.mantissa < PathCount::UNIT);
            assert!((previous.ratio(count) * 3.0 - 1.0).abs() < 1e-15);
        }
        let mut sum = PathCount::ONE;
        sum.add(count);
        assert_eq!(sum.ratio(count), 1.0);
        assert_eq!(PathCount::ONE.ratio(count), 0.0);
    }

    #[test]
    fn betweenness_survives_path_counts_beyond_f64() {
        // Layers of three vertices, consecutive ones completely joined, have 3^(k - 2) paths
        // between the end layers. The 18 ordered pairs of two layers split evenly over the three
        // vertices of each layer between them, and the 6 pairs inside a layer over its neighbors.
        const K: usize = 650;
        let mut g = Graph::<Wide<64>>::empty(3 * K);
        for u in 0..3 * (K - 1) {
            for v in 0..3 {
                g.add_edge(u, (u / 3 + 1) * 3 + v);
            }
        }
        let (values, sum) = betweenness(&g);
        let inside = |layer: usize| if layer == 0 || layer == K - 1 { 2.0 } else { 1.0 };
        let mut expected_sum = 0.0;
        for (v, &value) in values.iter().enumerate() {
            let layer = v / 3;
            let mut expected = (6 * layer * (K - 1 - layer)) as f64;
            if layer > 0 {
                expected += inside(layer - 1);
            }
            if layer < K - 1 {
                expected += inside(layer + 1);
            }
            expected_sum += expected;
            assert!((value - expected).abs() <= 1e-12 * expected, "{v}: {value} != {expected}");
        }
        assert_eq!(sum as f64, expected_sum);
    }
}
