//! Spectral, algebraic, chemical/topological-index, and symmetry properties
//! on `BitGraph` in pure Rust `std` (36 unique properties).

use crate::graph::BitGraph;
use crate::spectral::{
    adjacency_spectrum, algebraic_connectivity, graph_energy, laplacian_spectrum, spectral_gap,
};

/// All 36 unique spectral, chemical, and algebraic/symmetry property names.
pub const SPECTRAL_CHEM_PROPERTIES: &[&str] = &[
    // Spectral numeric (17)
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
    // Chemical / topological indices (13)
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
    // Algebraic / symmetry booleans (6)
    "is_integral_spectrum",
    "is_symmetric_spectrum",
    "is_strongly_regular",
    "is_distance_regular",
    "is_ramanujan_like",
    "is_walk_regular_small",
];

fn all_pairs_distances(g: &BitGraph) -> Vec<usize> {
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
            while mask != 0 {
                let v = mask.trailing_zeros() as usize;
                mask &= mask - 1;
                if dist[row + v] == usize::MAX {
                    dist[row + v] = du;
                    queue.push(v);
                }
            }
        }
    }
    dist
}

fn eccentricities(g: &BitGraph) -> Vec<usize> {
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

fn is_regular_degree(g: &BitGraph) -> Option<usize> {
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

fn is_strongly_regular(g: &BitGraph) -> bool {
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

fn is_distance_regular(g: &BitGraph) -> bool {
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
            while mask != 0 {
                let w = mask.trailing_zeros() as usize;
                mask &= mask - 1;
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

fn is_ramanujan_like(g: &BitGraph) -> bool {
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

fn is_walk_regular_small(g: &BitGraph) -> bool {
    let n = g.n();
    if n <= 1 {
        return true;
    }
    let max_k = n.min(6);
    let mut adj = [0u128; 128];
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
                while mask != 0 {
                    let j = mask.trailing_zeros() as usize;
                    mask &= mask - 1;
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

/// Evaluate a numeric spectral or chemical/topological-index property by name.
pub fn eval_spectral_chem_num(g: &BitGraph, name: &str) -> Option<f64> {
    let n = g.n();
    match name {
        // Spectral numeric
        "spectral_radius" => {
            let spec = adjacency_spectrum(g);
            Some(spec.first().copied().unwrap_or(0.0))
        }
        "second_eigenvalue" => {
            let spec = adjacency_spectrum(g);
            Some(spec.get(1).copied().unwrap_or(0.0))
        }
        "smallest_eigenvalue" => {
            let spec = adjacency_spectrum(g);
            Some(spec.last().copied().unwrap_or(0.0))
        }
        "spectral_gap" => Some(spectral_gap(g)),
        "graph_energy" => Some(graph_energy(g)),
        "algebraic_connectivity" => Some(algebraic_connectivity(g)),
        "laplacian_largest" => {
            let lap = laplacian_spectrum(g);
            Some(lap.last().copied().unwrap_or(0.0))
        }
        "laplacian_energy" => {
            if n == 0 {
                return Some(0.0);
            }
            let lap = laplacian_spectrum(g);
            let avg_deg = (2 * g.m()) as f64 / n as f64;
            Some(lap.into_iter().map(|mu| (mu - avg_deg).abs()).sum())
        }
        "laplacian_trace" => Some(laplacian_spectrum(g).into_iter().sum()),
        "num_positive_eigenvalues" => {
            let spec = adjacency_spectrum(g);
            Some(spec.into_iter().filter(|&x| x > 1e-6).count() as f64)
        }
        "num_negative_eigenvalues" => {
            let spec = adjacency_spectrum(g);
            Some(spec.into_iter().filter(|&x| x < -1e-6).count() as f64)
        }
        "num_zero_eigenvalues" => {
            let spec = adjacency_spectrum(g);
            Some(spec.into_iter().filter(|&x| x.abs() <= 1e-6).count() as f64)
        }
        "num_distinct_eigenvalues" => {
            let spec = adjacency_spectrum(g);
            Some(num_distinct_eigs(&spec, 1e-5) as f64)
        }
        "estrada_index" => {
            let spec = adjacency_spectrum(g);
            Some(spec.into_iter().map(f64::exp).sum())
        }
        "kirchhoff_index" => {
            if n <= 1 {
                return Some(0.0);
            }
            if !g.is_connected() {
                return Some(f64::INFINITY);
            }
            let lap = laplacian_spectrum(g);
            let sum_inv: f64 = lap
                .into_iter()
                .filter(|&mu| mu > 1e-6)
                .map(|mu| 1.0 / mu)
                .sum();
            Some(n as f64 * sum_inv)
        }
        "spectral_spread" => {
            let spec = adjacency_spectrum(g);
            if spec.is_empty() {
                Some(0.0)
            } else {
                Some(spec[0] - spec[spec.len() - 1])
            }
        }
        "adjacency_sum_sq" => {
            let spec = adjacency_spectrum(g);
            Some(spec.into_iter().map(|x| x * x).sum())
        }

        // Chemical / topological indices (zero heap allocations via stack degree cache & bitset iteration)
        "first_zagreb_index" => {
            let sum: usize = (0..n).map(|u| { let d = g.degree(u); d * d }).sum();
            Some(sum as f64)
        }
        "second_zagreb_index" => {
            let mut degs = [0usize; 128];
            for u in 0..n {
                degs[u] = g.degree(u);
            }
            let mut sum = 0usize;
            for u in 0..n {
                let du = degs[u];
                let mut mask = g.row(u) & if u + 1 >= 128 { 0 } else { !0u128 << (u + 1) };
                while mask != 0 {
                    let v = mask.trailing_zeros() as usize;
                    sum += du * degs[v];
                    mask &= mask - 1;
                }
            }
            Some(sum as f64)
        }
        "randic_index" => {
            let mut degs = [0.0f64; 128];
            for u in 0..n {
                degs[u] = g.degree(u) as f64;
            }
            let mut sum = 0.0f64;
            for u in 0..n {
                let du = degs[u];
                if du == 0.0 {
                    continue;
                }
                let mut mask = g.row(u) & if u + 1 >= 128 { 0 } else { !0u128 << (u + 1) };
                while mask != 0 {
                    let v = mask.trailing_zeros() as usize;
                    sum += 1.0 / (du * degs[v]).sqrt();
                    mask &= mask - 1;
                }
            }
            Some(sum)
        }
        "harmonic_index" => {
            let mut degs = [0usize; 128];
            for u in 0..n {
                degs[u] = g.degree(u);
            }
            let mut sum = 0.0f64;
            for u in 0..n {
                let du = degs[u];
                let mut mask = g.row(u) & if u + 1 >= 128 { 0 } else { !0u128 << (u + 1) };
                while mask != 0 {
                    let v = mask.trailing_zeros() as usize;
                    let s = (du + degs[v]) as f64;
                    if s > 0.0 {
                        sum += 2.0 / s;
                    }
                    mask &= mask - 1;
                }
            }
            Some(sum)
        }
        "sombor_index" => {
            let mut degs = [0.0f64; 128];
            for u in 0..n {
                degs[u] = g.degree(u) as f64;
            }
            let mut sum = 0.0f64;
            for u in 0..n {
                let du2 = degs[u] * degs[u];
                let mut mask = g.row(u) & if u + 1 >= 128 { 0 } else { !0u128 << (u + 1) };
                while mask != 0 {
                    let v = mask.trailing_zeros() as usize;
                    let dv = degs[v];
                    sum += (du2 + dv * dv).sqrt();
                    mask &= mask - 1;
                }
            }
            Some(sum)
        }
        "forgotten_index" => {
            let sum: usize = (0..n)
                .map(|u| {
                    let d = g.degree(u);
                    d * d * d
                })
                .sum();
            Some(sum as f64)
        }
        "abc_index" => {
            let mut degs = [0.0f64; 128];
            for u in 0..n {
                degs[u] = g.degree(u) as f64;
            }
            let mut sum = 0.0f64;
            for u in 0..n {
                let du = degs[u];
                if du == 0.0 {
                    continue;
                }
                let mut mask = g.row(u) & if u + 1 >= 128 { 0 } else { !0u128 << (u + 1) };
                while mask != 0 {
                    let v = mask.trailing_zeros() as usize;
                    let dv = degs[v];
                    let num = du + dv - 2.0;
                    if num > 0.0 {
                        sum += (num / (du * dv)).sqrt();
                    }
                    mask &= mask - 1;
                }
            }
            Some(sum)
        }
        "ga_index" => {
            let mut degs = [0.0f64; 128];
            for u in 0..n {
                degs[u] = g.degree(u) as f64;
            }
            let mut sum = 0.0f64;
            for u in 0..n {
                let du = degs[u];
                let mut mask = g.row(u) & if u + 1 >= 128 { 0 } else { !0u128 << (u + 1) };
                while mask != 0 {
                    let v = mask.trailing_zeros() as usize;
                    let dv = degs[v];
                    let s = du + dv;
                    if s > 0.0 {
                        sum += 2.0 * (du * dv).sqrt() / s;
                    }
                    mask &= mask - 1;
                }
            }
            Some(sum)
        }
        "hyper_zagreb_index" => {
            let mut degs = [0usize; 128];
            for u in 0..n {
                degs[u] = g.degree(u);
            }
            let mut sum = 0usize;
            for u in 0..n {
                let du = degs[u];
                let mut mask = g.row(u) & if u + 1 >= 128 { 0 } else { !0u128 << (u + 1) };
                while mask != 0 {
                    let v = mask.trailing_zeros() as usize;
                    let s = du + degs[v];
                    sum += s * s;
                    mask &= mask - 1;
                }
            }
            Some(sum as f64)
        }
        "eccentric_connectivity_index" => {
            let ecc = eccentricities(g);
            let sum: usize = (0..n).map(|u| g.degree(u) * ecc[u]).sum();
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
            let m1: usize = (0..n).map(|u| { let d = g.degree(u); d * d }).sum();
            Some(((n - 1) * 2 * g.m() - m1) as f64)
        }

        _ => None,
    }
}

/// Evaluate a boolean algebraic or symmetry property by name.
pub fn eval_spectral_chem_bool(g: &BitGraph, name: &str) -> Option<bool> {
    match name {
        "is_integral_spectrum" => {
            let spec = adjacency_spectrum(g);
            Some(spec.into_iter().all(|x| (x - x.round()).abs() <= 1e-5))
        }
        "is_symmetric_spectrum" => {
            let spec = adjacency_spectrum(g);
            let n = spec.len();
            Some((0..n).all(|i| (spec[i] + spec[n - 1 - i]).abs() <= 1e-5))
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
}
