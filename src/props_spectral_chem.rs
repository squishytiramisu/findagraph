//! Spectral, algebraic, chemical/topological-index, and symmetry properties
//! on `BitGraph` in pure Rust `std`.

use crate::bits::Bits;
use crate::graph::Graph;
use crate::spectral::{
    adjacency_spectrum, algebraic_connectivity, graph_energy, laplacian_spectrum, spectral_gap,
};

/// All unique spectral, chemical, and algebraic/symmetry property names.
pub const SPECTRAL_CHEM_PROPERTIES: &[&str] = &[
    // Spectral numeric
    "spectral_radius",
    "second_eigenvalue",
    "smallest_eigenvalue",
    "spectral_gap",
    "graph_energy",
    "algebraic_connectivity",
    "laplacian_largest",
    "laplacian_energy",
    "laplacian_trace",
    "num_positive_eigenvalues",
    "num_negative_eigenvalues",
    "num_zero_eigenvalues",
    "num_distinct_eigenvalues",
    "estrada_index",
    "kirchhoff_index",
    "spectral_spread",
    "adjacency_sum_sq",
    // Chemical / topological indices
    "first_zagreb_index",
    "second_zagreb_index",
    "randic_index",
    "harmonic_index",
    "sombor_index",
    "forgotten_index",
    "abc_index",
    "ga_index",
    "hyper_zagreb_index",
    "eccentric_connectivity_index",
    "total_eccentricity",
    "avg_eccentricity",
    "zagreb_coindex_m1",
    "sum_connectivity_index",
    "albertson_index",
    "augmented_zagreb_index",
    // Algebraic / symmetry booleans
    "is_integral_spectrum",
    "is_symmetric_spectrum",
    "is_strongly_regular",
    "is_distance_regular",
    "is_ramanujan_like",
    "is_walk_regular_small",
];

fn all_pairs_distances<B: Bits>(g: &Graph<B>) -> Vec<usize> {
    let n = g.n();
    let mut dist = vec![usize::MAX; n * n];
    let mut queue = Vec::with_capacity(n);
    for s in 0..n {
        let row = s * n;
        queue.clear();
        dist[row + s] = 0;
        queue.push(s);
        let mut head = 0;
        while head < queue.len() {
            let u = queue[head];
            head += 1;
            let du = dist[row + u] + 1;
            let mut mask = g.row(u);
            while mask != B::ZERO {
                let v = mask.trailing_zeros() as usize;
                mask.clear_lowest();
                if dist[row + v] == usize::MAX {
                    dist[row + v] = du;
                    queue.push(v);
                }
            }
        }
    }
    dist
}

fn eccentricities<B: Bits>(g: &Graph<B>) -> Vec<usize> {
    let n = g.n();
    let dist = all_pairs_distances(g);
    let mut ecc = vec![0usize; n];
    for u in 0..n {
        let mut max_d = 0usize;
        let row = &dist[u * n..(u + 1) * n];
        for &d in row {
            if d != usize::MAX && d > max_d {
                max_d = d;
            }
        }
        ecc[u] = max_d;
    }
    ecc
}

fn is_regular_degree<B: Bits>(g: &Graph<B>) -> Option<usize> {
    let n = g.n();
    if n == 0 {
        return Some(0);
    }
    let d0 = g.degree(0);
    if (1..n).all(|u| g.degree(u) == d0) {
        Some(d0)
    } else {
        None
    }
}

fn num_distinct_eigs(spec: &[f64], tol: f64) -> usize {
    if spec.is_empty() {
        return 0;
    }
    let mut count = 1usize;
    let mut prev = spec[0];
    for &x in &spec[1..] {
        if (x - prev).abs() > tol {
            count += 1;
            prev = x;
        }
    }
    count
}

fn is_strongly_regular<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n <= 1 {
        return false;
    }
    if is_regular_degree(g).is_none() {
        return false;
    }
    let mut adj_cn: Option<usize> = None;
    let mut non_adj_cn: Option<usize> = None;
    for u in 0..n {
        for v in (u + 1)..n {
            let cn = g.common_neighbors(u, v);
            if g.has_edge(u, v) {
                match adj_cn {
                    None => adj_cn = Some(cn),
                    Some(prev) if prev != cn => return false,
                    _ => {}
                }
            } else {
                match non_adj_cn {
                    None => non_adj_cn = Some(cn),
                    Some(prev) if prev != cn => return false,
                    _ => {}
                }
            }
        }
    }
    true
}

fn is_distance_regular<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n <= 1 {
        return true;
    }
    if !g.is_connected() || is_regular_degree(g).is_none() {
        return false;
    }
    let dist = all_pairs_distances(g);
    let mut diam = 0usize;
    for &d in &dist {
        if d > diam {
            diam = d;
        }
    }

    let mut params: Vec<Option<(usize, usize, usize)>> = vec![None; diam + 1];
    for u in 0..n {
        let row_u = &dist[u * n..(u + 1) * n];
        for v in 0..n {
            let d = row_u[v];
            let mut c_d = 0usize;
            let mut a_d = 0usize;
            let mut b_d = 0usize;
            let mut mask = g.row(v);
            while mask != B::ZERO {
                let w = mask.trailing_zeros() as usize;
                mask.clear_lowest();
                let dw = row_u[w];
                if dw + 1 == d {
                    c_d += 1;
                } else if dw == d {
                    a_d += 1;
                } else if dw == d + 1 {
                    b_d += 1;
                }
            }
            let cur = (c_d, a_d, b_d);
            match params[d] {
                None => params[d] = Some(cur),
                Some(prev) if prev != cur => return false,
                _ => {}
            }
        }
    }
    true
}

fn is_ramanujan_like<B: Bits>(g: &Graph<B>) -> bool {
    let Some(d) = is_regular_degree(g) else {
        return false;
    };
    if d < 2 || g.n() < 2 {
        return false;
    }
    let bound = 2.0 * ((d - 1) as f64).sqrt() + 1e-6;
    let spec = adjacency_spectrum(g);
    for &lam in &spec {
        if (lam.abs() - d as f64).abs() <= 1e-6 {
            continue;
        }
        if lam.abs() > bound {
            return false;
        }
    }
    true
}

fn is_walk_regular_small<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n <= 1 {
        return true;
    }
    let max_k = n.min(6);
    let mut adj = vec![B::ZERO; n];
    for i in 0..n {
        adj[i] = g.row(i);
    }
    // Represent A^k as flattened n x n matrix of u64, sparse push over nonzero entries.
    let mut cur = vec![0u64; n * n];
    for i in 0..n {
        cur[i * n + i] = 1;
    }
    let mut next = vec![0u64; n * n];
    for _k in 1..=max_k {
        next.fill(0);
        for i in 0..n {
            let cur_row = i * n;
            let next_row = i * n;
            for w in 0..n {
                let c = cur[cur_row + w];
                if c == 0 {
                    continue;
                }
                let mut mask = adj[w];
                while mask != B::ZERO {
                    let j = mask.trailing_zeros() as usize;
                    mask.clear_lowest();
                    next[next_row + j] = next[next_row + j].wrapping_add(c);
                }
            }
        }
        let d0 = next[0];
        for i in 1..n {
            if next[i * n + i] != d0 {
                return false;
            }
        }
        std::mem::swap(&mut cur, &mut next);
    }
    true
}

/// Degrees of both ends of every edge.
fn edge_degrees<B: Bits>(g: &Graph<B>) -> impl Iterator<Item = (usize, usize)> + '_ {
    let degs = g.degrees();
    let mut u = 0;
    let mut rest = B::ZERO;
    std::iter::from_fn(move || {
        while rest == B::ZERO {
            if u == g.n() {
                return None;
            }
            // Row `u` up to the diagonal, so that every edge comes once.
            rest = g.row(u) & B::first(u);
            u += 1;
        }
        let v = rest.trailing_zeros() as usize;
        rest.clear_lowest();
        Some((degs[u - 1], degs[v]))
    })
}

/// Sum that carries the rounding error of every step along (Neumaier), so that the error does not
/// grow with the number of terms: dense graphs have millions of edges.
fn sum(terms: impl Iterator<Item = f64>) -> f64 {
    let (mut total, mut lost) = (0.0f64, 0.0);
    for x in terms {
        let next = total + x;
        lost += if total.abs() >= x.abs() { (total - next) + x } else { (x - next) + total };
        total = next;
    }
    total + lost
}

/// Sum of the squared degrees. Like the other sums of powers it can pass 2^32, which is all that
/// `usize` holds in the browser.
fn first_zagreb<B: Bits>(g: &Graph<B>) -> u64 {
    g.degrees().into_iter().map(|d| (d * d) as u64).sum()
}

/// The value of a property that follows from the adjacency spectrum, largest eigenvalue first, with 1
/// for true and 0 for false.
pub(crate) fn adjacency_value(spec: &[f64], name: &str) -> Option<f64> {
    let count = |keep: fn(f64) -> bool| spec.iter().filter(|&&x| keep(x)).count() as f64;
    let at = |i: usize| spec.get(i).copied().unwrap_or(0.0);
    Some(match name {
        "spectral_radius" => at(0),
        "second_eigenvalue" => at(1),
        "smallest_eigenvalue" => spec.last().copied().unwrap_or(0.0),
        "spectral_gap" => if spec.len() < 2 { 0.0 } else { spec[0] - spec[1] },
        "graph_energy" => spec.iter().map(|x| x.abs()).sum(),
        "num_positive_eigenvalues" => count(|x| x > 1e-6),
        "num_negative_eigenvalues" => count(|x| x < -1e-6),
        "num_zero_eigenvalues" => count(|x| x.abs() <= 1e-6),
        "num_distinct_eigenvalues" => num_distinct_eigs(spec, 1e-5) as f64,
        "estrada_index" => spec.iter().map(|x| x.exp()).sum(),
        "spectral_spread" => if spec.is_empty() { 0.0 } else { spec[0] - spec[spec.len() - 1] },
        "adjacency_sum_sq" => spec.iter().map(|x| x * x).sum(),
        "is_integral_spectrum" => f64::from(spec.iter().all(|x| (x - x.round()).abs() <= 1e-5)),
        "is_symmetric_spectrum" => {
            f64::from(spec.iter().zip(spec.iter().rev()).all(|(a, b)| (a + b).abs() <= 1e-5))
        }
        _ => return None,
    })
}

/// The value of a property that follows from the Laplacian spectrum, smallest eigenvalue first.
pub(crate) fn laplacian_value<B: Bits>(g: &Graph<B>, lap: &[f64], name: &str) -> Option<f64> {
    let n = g.n();
    Some(match name {
        "algebraic_connectivity" => if n < 2 { 0.0 } else { lap[1] },
        "laplacian_largest" => lap.last().copied().unwrap_or(0.0),
        "laplacian_energy" => {
            let avg_deg = if n == 0 { 0.0 } else { (2 * g.m()) as f64 / n as f64 };
            lap.iter().map(|mu| (mu - avg_deg).abs()).sum()
        }
        "laplacian_trace" => lap.iter().sum(),
        "kirchhoff_index" => {
            if n <= 1 {
                0.0
            } else if !g.is_connected() {
                f64::INFINITY
            } else {
                n as f64 * lap.iter().filter(|&&mu| mu > 1e-6).map(|mu| 1.0 / mu).sum::<f64>()
            }
        }
        _ => return None,
    })
}

/// Evaluate a numeric spectral or chemical/topological-index property by name.
pub fn eval_spectral_chem_num<B: Bits>(g: &Graph<B>, name: &str) -> Option<f64> {
    let n = g.n();
    match name {
        // Spectral numeric
        "spectral_radius" | "second_eigenvalue" | "smallest_eigenvalue" | "num_positive_eigenvalues"
        | "num_negative_eigenvalues" | "num_zero_eigenvalues" | "num_distinct_eigenvalues" | "estrada_index"
        | "spectral_spread" | "adjacency_sum_sq" => adjacency_value(&adjacency_spectrum(g), name),
        "spectral_gap" => Some(spectral_gap(g)),
        "graph_energy" => Some(graph_energy(g)),
        "algebraic_connectivity" => Some(algebraic_connectivity(g)),
        "laplacian_largest" | "laplacian_energy" | "laplacian_trace" | "kirchhoff_index" => {
            laplacian_value(g, &laplacian_spectrum(g), name)
        }

        // Chemical / topological indices
        "first_zagreb_index" => Some(first_zagreb(g) as f64),
        "second_zagreb_index" => Some(edge_degrees(g).map(|(a, b)| (a * b) as u64).sum::<u64>() as f64),
        "hyper_zagreb_index" => {
            Some(edge_degrees(g).map(|(a, b)| (a + b).pow(2) as u64).sum::<u64>() as f64)
        }
        "forgotten_index" => {
            Some(g.degrees().into_iter().map(|d| (d as u64).pow(3)).sum::<u64>() as f64)
        }
        "randic_index" => Some(sum(edge_degrees(g).map(|(a, b)| 1.0 / ((a * b) as f64).sqrt()))),
        "harmonic_index" => Some(sum(edge_degrees(g).map(|(a, b)| 2.0 / (a + b) as f64))),
        "sombor_index" => Some(sum(edge_degrees(g).map(|(a, b)| ((a * a + b * b) as f64).sqrt()))),
        "abc_index" => {
            Some(sum(edge_degrees(g).map(|(a, b)| ((a + b - 2) as f64 / (a * b) as f64).sqrt())))
        }
        "ga_index" => {
            Some(sum(edge_degrees(g).map(|(a, b)| 2.0 * ((a * b) as f64).sqrt() / (a + b) as f64)))
        }
        "eccentric_connectivity_index" => {
            let ecc = eccentricities(g);
            let sum: u64 = (0..n).map(|u| (g.degree(u) * ecc[u]) as u64).sum();
            Some(sum as f64)
        }
        "total_eccentricity" => {
            let sum: usize = eccentricities(g).into_iter().sum();
            Some(sum as f64)
        }
        "avg_eccentricity" => {
            if n == 0 {
                return Some(0.0);
            }
            let sum: usize = eccentricities(g).into_iter().sum();
            Some(sum as f64 / n as f64)
        }
        "zagreb_coindex_m1" => {
            if n <= 1 {
                return Some(0.0);
            }
            // Identity: M1_bar(G) = sum_{uv not in E} (d_u + d_v) = (n - 1) * 2m - M1(G).
            Some(((n - 1) as u64 * (2 * g.m()) as u64 - first_zagreb(g)) as f64)
        }
        "sum_connectivity_index" => {
            Some(sum(edge_degrees(g).map(|(a, b)| 1.0 / ((a + b) as f64).sqrt())))
        }
        "albertson_index" => {
            Some(edge_degrees(g).map(|(a, b)| a.abs_diff(b) as u64).sum::<u64>() as f64)
        }
        // An isolated edge divides by zero, which leaves the index undefined.
        "augmented_zagreb_index" => edge_degrees(g).all(|(a, b)| a + b > 2).then(|| {
            sum(edge_degrees(g).map(|(a, b)| ((a * b) as f64 / (a + b - 2) as f64).powi(3)))
        }),

        _ => None,
    }
}

/// Evaluate a boolean algebraic or symmetry property by name.
pub fn eval_spectral_chem_bool<B: Bits>(g: &Graph<B>, name: &str) -> Option<bool> {
    match name {
        "is_integral_spectrum" | "is_symmetric_spectrum" => {
            adjacency_value(&adjacency_spectrum(g), name).map(|x| x == 1.0)
        }
        "is_strongly_regular" => Some(is_strongly_regular(g)),
        "is_distance_regular" => Some(is_distance_regular(g)),
        "is_ramanujan_like" => Some(is_ramanujan_like(g)),
        "is_walk_regular_small" => Some(is_walk_regular_small(g)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bits::Wide;
    use crate::builders::Rng;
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

    fn c4() -> BitGraph {
        let mut g = BitGraph::empty(4);
        for u in 0..4 {
            g.add_edge(u, (u + 1) % 4);
        }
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
    fn property_list_count_and_uniqueness() {
        assert!(SPECTRAL_CHEM_PROPERTIES.len() >= 35);
        let unique: HashSet<&str> = SPECTRAL_CHEM_PROPERTIES.iter().copied().collect();
        assert_eq!(unique.len(), SPECTRAL_CHEM_PROPERTIES.len());
    }

    #[test]
    fn all_properties_evaluate_on_k4_c4_petersen() {
        for (label, g) in [("K_4", k4()), ("C_4", c4()), ("Petersen", petersen())] {
            for &name in SPECTRAL_CHEM_PROPERTIES {
                let num = eval_spectral_chem_num(&g, name);
                let flag = eval_spectral_chem_bool(&g, name);
                assert!(
                    num.is_some() ^ flag.is_some(),
                    "property '{name}' on {label} must evaluate as exactly one of num/bool (got num={num:?}, bool={flag:?})"
                );
            }
        }
    }

    #[test]
    fn exact_spot_checks() {
        let k4_g = k4();
        let c4_g = c4();
        let pet = petersen();

        // Booleans
        assert_eq!(eval_spectral_chem_bool(&pet, "is_strongly_regular"), Some(true));
        assert_eq!(eval_spectral_chem_bool(&pet, "is_distance_regular"), Some(true));
        assert_eq!(eval_spectral_chem_bool(&pet, "is_integral_spectrum"), Some(true));
        assert_eq!(eval_spectral_chem_bool(&pet, "is_ramanujan_like"), Some(true));
        assert_eq!(eval_spectral_chem_bool(&pet, "is_walk_regular_small"), Some(true));

        assert_eq!(eval_spectral_chem_bool(&k4_g, "is_integral_spectrum"), Some(true));
        assert_eq!(eval_spectral_chem_bool(&k4_g, "is_symmetric_spectrum"), Some(false));
        assert_eq!(eval_spectral_chem_bool(&c4_g, "is_symmetric_spectrum"), Some(true));
        assert_eq!(eval_spectral_chem_bool(&c4_g, "is_strongly_regular"), Some(true));

        // Exact numeric values for K_4 (n=4, m=6, all deg=3)
        let m1_k4 = eval_spectral_chem_num(&k4_g, "first_zagreb_index").unwrap();
        assert!((m1_k4 - 36.0).abs() < 1e-9);
        let m2_k4 = eval_spectral_chem_num(&k4_g, "second_zagreb_index").unwrap();
        assert!((m2_k4 - 54.0).abs() < 1e-9);
        let randic_k4 = eval_spectral_chem_num(&k4_g, "randic_index").unwrap();
        assert!((randic_k4 - 2.0).abs() < 1e-9);
        // Laplacian of K_4: 0, 4, 4, 4 -> Kirchhoff = 4 * (3 / 4) = 3.0
        let kf_k4 = eval_spectral_chem_num(&k4_g, "kirchhoff_index").unwrap();
        assert!((kf_k4 - 3.0).abs() < 1e-6);

        // Exact numeric values for C_4 (n=4, m=4, all deg=2)
        // Laplacian of C_4: 0, 2, 2, 4 -> Kirchhoff = 4 * (1/2 + 1/2 + 1/4) = 5.0
        let kf_c4 = eval_spectral_chem_num(&c4_g, "kirchhoff_index").unwrap();
        assert!((kf_c4 - 5.0).abs() < 1e-6);
        let m1_c4 = eval_spectral_chem_num(&c4_g, "first_zagreb_index").unwrap();
        assert!((m1_c4 - 16.0).abs() < 1e-9);
        let randic_c4 = eval_spectral_chem_num(&c4_g, "randic_index").unwrap();
        assert!((randic_c4 - 2.0).abs() < 1e-9);
        // Non-edges of C_4: (0,2) and (1,3), each with deg sum 2+2 = 4 -> coindex = 8
        let co_c4 = eval_spectral_chem_num(&c4_g, "zagreb_coindex_m1").unwrap();
        assert!((co_c4 - 8.0).abs() < 1e-9);
    }

    #[test]
    fn edge_sums_stay_accurate_on_a_large_complete_graph() {
        let n = 500;
        let mut g = Graph::<Wide<8>>::empty(n);
        for u in 0..n {
            for v in 0..u {
                g.add_edge(u, v);
            }
        }
        let (m, d) = ((n * (n - 1) / 2) as f64, (n - 1) as f64);
        for (name, want) in [
            ("randic_index", m / d),
            ("harmonic_index", m / d),
            ("sombor_index", m * d * 2f64.sqrt()),
            ("sum_connectivity_index", m / (2.0 * d).sqrt()),
            ("augmented_zagreb_index", m * (d * d / (2.0 * d - 2.0)).powi(3)),
        ] {
            let got = eval_spectral_chem_num(&g, name).unwrap();
            assert!((got / want - 1.0).abs() < 2e-15, "{name}: {got} != {want}");
        }
    }

    #[test]
    fn edge_degree_indices_of_known_graphs() {
        let names = ["sum_connectivity_index", "albertson_index", "augmented_zagreb_index"];
        let check = |g: &BitGraph, expected: [Option<f64>; 3]| {
            for (name, want) in names.into_iter().zip(expected) {
                let got = eval_spectral_chem_num(g, name);
                match (got, want) {
                    (Some(a), Some(b)) => assert!((a - b).abs() < 1e-12, "{name}: {a} != {b}"),
                    _ => assert_eq!(got, want, "{name}"),
                }
            }
        };
        check(&BitGraph::empty(0), [Some(0.0); 3]);
        check(&BitGraph::empty(3), [Some(0.0); 3]);
        // Six edges with both degrees 3: 6 / sqrt(6), 0 and 6 * (9 / 4)^3.
        check(&k4(), [Some(6f64.sqrt()), Some(0.0), Some(68.34375)]);
        // Four edges with both degrees 2: 4 / sqrt(4), 0 and 4 * (4 / 2)^3.
        check(&c4(), [Some(2.0), Some(0.0), Some(32.0)]);
        // Star with three leaves: 3 / sqrt(4), 3 * 2 and 3 * (3 / 2)^3.
        let mut star = BitGraph::empty(5);
        for leaf in 1..4 {
            star.add_edge(0, leaf);
        }
        check(&star, [Some(1.5), Some(6.0), Some(10.125)]);
        // One more edge apart from the star has both degrees 1.
        let mut g = BitGraph::empty(6);
        for (u, v) in star.edge_list() {
            g.add_edge(u, v);
        }
        g.add_edge(4, 5);
        check(&g, [Some(1.5 + 0.5f64.sqrt()), Some(6.0), None]);
    }

    #[test]
    fn edge_degrees_match_the_edge_list_at_every_width() {
        fn check<B: Bits>(n: usize, rng: &mut Rng) {
            let mut g = Graph::<B>::empty(n);
            for _ in 0..2 * n {
                g.add_edge(rng.next_usize(n), rng.next_usize(n));
            }
            let sorted = |mut pairs: Vec<(usize, usize)>| {
                pairs.iter_mut().for_each(|p| *p = (p.0.min(p.1), p.0.max(p.1)));
                pairs.sort_unstable();
                pairs
            };
            let from_list = g.edge_list().into_iter().map(|(u, v)| (g.degree(u), g.degree(v)));
            assert_eq!(sorted(edge_degrees(&g).collect()), sorted(from_list.collect()));
        }
        let mut rng = Rng::new(3);
        for n in [1, 2, 9, 64, 128] {
            check::<u128>(n, &mut rng);
        }
        check::<Wide<4>>(256, &mut rng);
        check::<Wide<16>>(700, &mut rng);
    }
}
