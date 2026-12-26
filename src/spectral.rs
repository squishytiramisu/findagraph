use std::cmp::Ordering;

use crate::builders::{Rng, regular_circulant};
use crate::bits::Bits;
use crate::graph::Graph;

#[inline]
fn pythag(a: f64, b: f64) -> f64 {
    let aa = a.abs();
    let bb = b.abs();
    if aa > bb {
        let r = bb / aa;
        aa * (1.0 + r * r).sqrt()
    } else if bb == 0.0 {
        0.0
    } else {
        let r = aa / bb;
        bb * (1.0 + r * r).sqrt()
    }
}

/// Householder tridiagonalization (eigenvalues only, reads lower triangle of `a`)
/// followed by implicit QL with Wilkinson shift. Writes unsorted eigenvalues into `d`.
fn symmetric_eigenvalues_inplace(a: &mut [f64], n: usize, d: &mut [f64], e: &mut [f64]) {
    if n == 0 {
        return;
    }
    if n == 1 {
        d[0] = a[0];
        return;
    }

    // tred1: reduce symmetric matrix (lower triangle used) to tridiagonal (d, e).
    for i in (1..n).rev() {
        let l = i - 1;
        let mut h = 0.0_f64;
        let mut scale = 0.0_f64;
        let row_i = i * n;
        if l > 0 {
            for k in 0..=l {
                scale += a[row_i + k].abs();
            }
            if scale == 0.0 {
                e[i] = a[row_i + l];
            } else {
                let inv_scale = 1.0 / scale;
                for k in 0..=l {
                    let v = a[row_i + k] * inv_scale;
                    a[row_i + k] = v;
                    h += v * v;
                }
                let f = a[row_i + l];
                let g = if f >= 0.0 { -h.sqrt() } else { h.sqrt() };
                e[i] = scale * g;
                h -= f * g;
                a[row_i + l] = f - g;
                let inv_h = 1.0 / h;
                let mut f_acc = 0.0_f64;
                for j in 0..=l {
                    let row_j = j * n;
                    let mut g_acc = 0.0_f64;
                    for k in 0..=j {
                        g_acc += a[row_j + k] * a[row_i + k];
                    }
                    for k in (j + 1)..=l {
                        g_acc += a[k * n + j] * a[row_i + k];
                    }
                    let ej = g_acc * inv_h;
                    e[j] = ej;
                    f_acc += ej * a[row_i + j];
                }
                let hh = f_acc / (h + h);
                for j in 0..=l {
                    let f_j = a[row_i + j];
                    let g_j = e[j] - hh * f_j;
                    e[j] = g_j;
                    let row_j = j * n;
                    for k in 0..=j {
                        a[row_j + k] -= f_j * e[k] + g_j * a[row_i + k];
                    }
                }
            }
        } else {
            e[i] = a[row_i + l];
        }
        d[i] = a[row_i + i];
    }
    d[0] = a[0];

    // tql1: implicit QL algorithm on symmetric tridiagonal (d, e).
    for i in 1..n {
        e[i - 1] = e[i];
    }
    e[n - 1] = 0.0;

    for l in 0..n {
        let mut iter = 0usize;
        loop {
            let mut m = l;
            while m < n - 1 {
                let dd = d[m].abs() + d[m + 1].abs();
                if e[m].abs() + dd == dd {
                    break;
                }
                m += 1;
            }
            if m == l || iter >= 60 {
                break;
            }
            iter += 1;
            let mut g = (d[l + 1] - d[l]) / (2.0 * e[l]);
            let mut r = pythag(g, 1.0);
            g = d[m] - d[l] + e[l] / (g + r.copysign(g));
            let mut s = 1.0_f64;
            let mut c = 1.0_f64;
            let mut p = 0.0_f64;
            let mut broke = false;
            for i in (l..m).rev() {
                let f = s * e[i];
                let b = c * e[i];
                r = pythag(f, g);
                e[i + 1] = r;
                if r == 0.0 {
                    d[i + 1] -= p;
                    e[m] = 0.0;
                    broke = true;
                    break;
                }
                s = f / r;
                c = g / r;
                g = d[i + 1] - p;
                r = (d[i] - g) * s + 2.0 * c * b;
                p = s * r;
                d[i + 1] = g + p;
                g = c * r - b;
            }
            if broke {
                continue;
            }
            d[l] -= p;
            e[l] = g;
            e[m] = 0.0;
        }
    }
}

/// Compute all eigenvalues of a real symmetric matrix using Householder
/// tridiagonalization + implicit QL, sorted **descending** (`λ1 >= λ2 >= ... >= λn`).
pub fn symmetric_eigenvalues(mat: &[Vec<f64>]) -> Vec<f64> {
    let n = mat.len();
    if n == 0 {
        return Vec::new();
    }
    if n == 1 {
        return vec![mat[0][0]];
    }

    let mut a = vec![0.0_f64; n * n];
    for i in 0..n {
        let row = i * n;
        for j in 0..=i {
            a[row + j] = 0.5 * (mat[i][j] + mat[j][i]);
        }
    }

    let mut d = vec![0.0_f64; n];
    let mut e = vec![0.0_f64; n];
    symmetric_eigenvalues_inplace(&mut a, n, &mut d, &mut e);
    d.sort_by(|x, y| y.partial_cmp(x).unwrap_or(Ordering::Equal));
    d
}

/// Fill lower triangle of flat row-major matrix `a` with adjacency matrix of `g`.
#[inline]
fn fill_adjacency_lower<B: Bits>(g: &Graph<B>, a: &mut [f64], n: usize) {
    a.fill(0.0);
    for u in 0..n {
        let mut mask = g.row(u);
        let row = u * n;
        while mask != B::ZERO {
            let v = mask.trailing_zeros() as usize;
            if v > u {
                break;
            }
            a[row + v] = 1.0;
            mask.clear_lowest();
        }
    }
}

/// Compute adjacency spectral gap `λ1 - λ2` using reusable scratch buffers.
#[inline]
fn spectral_gap_with_buf<B: Bits>(g: &Graph<B>, a: &mut [f64], d: &mut [f64], e: &mut [f64]) -> f64 {
    let n = g.n();
    if n < 2 {
        return 0.0;
    }
    fill_adjacency_lower(g, a, n);
    symmetric_eigenvalues_inplace(a, n, d, e);
    let mut lam1 = f64::NEG_INFINITY;
    let mut lam2 = f64::NEG_INFINITY;
    for &x in &d[..n] {
        if x > lam1 {
            lam2 = lam1;
            lam1 = x;
        } else if x > lam2 {
            lam2 = x;
        }
    }
    lam1 - lam2
}

/// Adjacency matrix eigenvalues of `g`, sorted **descending** (`λ1 >= λ2 >= ... >= λn`).
pub fn adjacency_spectrum<B: Bits>(g: &Graph<B>) -> Vec<f64> {
    let n = g.n();
    if n == 0 {
        return Vec::new();
    }
    if n == 1 {
        return vec![0.0];
    }
    let mut a = vec![0.0_f64; n * n];
    fill_adjacency_lower(g, &mut a, n);
    let mut d = vec![0.0_f64; n];
    let mut e = vec![0.0_f64; n];
    symmetric_eigenvalues_inplace(&mut a, n, &mut d, &mut e);
    d.sort_by(|x, y| y.partial_cmp(x).unwrap_or(Ordering::Equal));
    d
}

/// Combinatorial Laplacian (`L = D - A`) eigenvalues of `g`, sorted **ascending**
/// (`0 = μ1 <= μ2 <= ... <= μn`).
pub fn laplacian_spectrum<B: Bits>(g: &Graph<B>) -> Vec<f64> {
    let n = g.n();
    if n == 0 {
        return Vec::new();
    }
    if n == 1 {
        return vec![0.0];
    }
    let mut a = vec![0.0_f64; n * n];
    for u in 0..n {
        let row = u * n;
        a[row + u] = g.degree(u) as f64;
        let mut mask = g.row(u);
        while mask != B::ZERO {
            let v = mask.trailing_zeros() as usize;
            if v >= u {
                break;
            }
            a[row + v] = -1.0;
            mask.clear_lowest();
        }
    }
    let mut d = vec![0.0_f64; n];
    let mut e = vec![0.0_f64; n];
    symmetric_eigenvalues_inplace(&mut a, n, &mut d, &mut e);
    d.sort_by(|x, y| x.partial_cmp(y).unwrap_or(Ordering::Equal));
    d
}

/// Adjacency spectral gap `λ1 - λ2` (returns `0.0` if `n < 2`).
pub fn spectral_gap<B: Bits>(g: &Graph<B>) -> f64 {
    let n = g.n();
    if n < 2 {
        return 0.0;
    }
    let mut a = vec![0.0_f64; n * n];
    let mut d = vec![0.0_f64; n];
    let mut e = vec![0.0_f64; n];
    spectral_gap_with_buf(g, &mut a, &mut d, &mut e)
}

/// Algebraic connectivity (Fiedler value `μ2`) from the Laplacian spectrum
/// (returns `0.0` if `n < 2`).
pub fn algebraic_connectivity<B: Bits>(g: &Graph<B>) -> f64 {
    let spec = laplacian_spectrum(g);
    if spec.len() < 2 {
        0.0
    } else {
        spec[1]
    }
}

/// Graph energy `sum_i |λi|` of the adjacency spectrum.
pub fn graph_energy<B: Bits>(g: &Graph<B>) -> f64 {
    adjacency_spectrum(g).into_iter().map(f64::abs).sum()
}

/// Returns `true` if `a` and `b` have the same number of vertices and their
/// adjacency spectra match element-wise within `tol`.
pub fn are_cospectral<B: Bits>(a: &Graph<B>, b: &Graph<B>, tol: f64) -> bool {
    if a.n() != b.n() {
        return false;
    }
    let sa = adjacency_spectrum(a);
    let sb = adjacency_spectrum(b);
    sa.iter()
        .zip(sb.iter())
        .all(|(x, y)| (x - y).abs() <= tol)
}

/// Starting from `regular_circulant(n, k)`, apply degree-preserving `two_switch`
/// moves (preserving connectivity) with simulated annealing to **maximize**
/// the adjacency spectral gap `λ1 - λ2`.
pub fn optimize_spectral_gap_regular<B: Bits>(
    n: usize,
    k: usize,
    iters: usize,
    seed: u64,
) -> Option<(Graph<B>, f64)> {
    let mut current = regular_circulant(n, k)?;
    let mut a_buf = vec![0.0_f64; n * n];
    let mut d_buf = vec![0.0_f64; n];
    let mut e_buf = vec![0.0_f64; n];
    let mut current_gap = spectral_gap_with_buf(&current, &mut a_buf, &mut d_buf, &mut e_buf);
    let mut best = current.clone();
    let mut best_gap = current_gap;

    let mut edges = current.edge_list();
    if edges.len() < 2 || iters == 0 {
        return Some((best, best_gap));
    }

    let mut rng = Rng::new(seed);
    let t_start = 0.5_f64;
    let t_ratio = 0.002_f64;
    let inv_iters = 1.0 / iters as f64;
    let temp_step = t_ratio.powf(inv_iters);
    let mut temp_cur = t_start;

    for _step in 0..iters {
        let temp = temp_cur.max(1e-4);
        temp_cur *= temp_step;

        let i = rng.next_usize(edges.len());
        let mut j = rng.next_usize(edges.len() - 1);
        if j >= i {
            j += 1;
        }

        let (u, v) = edges[i];
        let (x0, y0) = edges[j];
        let (x, y) = if rng.next_u64() & 1 == 0 {
            (x0, y0)
        } else {
            (y0, x0)
        };

        if !current.two_switch(u, v, x, y) {
            continue;
        }

        if !current.is_connected() {
            current.two_switch(u, y, x, v);
            continue;
        }

        let new_gap = spectral_gap_with_buf(&current, &mut a_buf, &mut d_buf, &mut e_buf);
        let delta = new_gap - current_gap;
        let accept = delta >= 0.0 || rng.next_f64() < (delta / temp).exp();

        if accept {
            edges[i] = (u, y);
            edges[j] = (x, v);
            current_gap = new_gap;
            if current_gap > best_gap {
                best_gap = current_gap;
                best = current.clone();
            }
        } else {
            current.two_switch(u, y, x, v);
        }
    }

    Some((best, best_gap))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::BitGraph;

    fn complete_graph(n: usize) -> BitGraph {
        let mut g = BitGraph::empty(n);
        for u in 0..n {
            for v in (u + 1)..n {
                g.add_edge(u, v);
            }
        }
        g
    }

    fn cycle_graph(n: usize) -> BitGraph {
        let mut g = BitGraph::empty(n);
        for u in 0..n {
            g.add_edge(u, (u + 1) % n);
        }
        g
    }

    #[test]
    fn k4_adjacency_spectrum() {
        let k4 = complete_graph(4);
        let spec = adjacency_spectrum(&k4);
        let expected = [3.0, -1.0, -1.0, -1.0];
        assert_eq!(spec.len(), expected.len());
        for (got, exp) in spec.iter().zip(expected.iter()) {
            assert!(
                (got - exp).abs() < 1e-6,
                "expected {exp}, got {got} (spec={spec:?})"
            );
        }
    }

    #[test]
    fn c4_algebraic_connectivity() {
        let c4 = cycle_graph(4);
        let fiedler = algebraic_connectivity(&c4);
        assert!(
            (fiedler - 2.0).abs() < 1e-6,
            "expected Fiedler value 2.0, got {fiedler}"
        );
    }

    #[test]
    fn benchmark_b6_optimize_spectral_gap_regular() {
        let init = regular_circulant::<u128>(12, 3).expect("12,3 circulant exists");
        let init_gap = spectral_gap(&init);

        let (opt, opt_gap) =
            optimize_spectral_gap_regular::<u128>(12, 3, 2_000, 42).expect("optimization succeeds");

        assert!(opt.is_connected(), "optimized graph must remain connected");
        assert!(
            opt.degrees().into_iter().all(|d| d == 3),
            "optimized graph must remain 3-regular"
        );
        assert!(
            (opt_gap - spectral_gap(&opt)).abs() < 1e-9,
            "returned gap must match recomputed gap"
        );
        assert!(
            opt_gap > init_gap,
            "expected opt_gap ({opt_gap:.6}) > init_gap ({init_gap:.6})"
        );
    }

    #[test]
    fn are_cospectral_identical_and_distinct() {
        let k4 = complete_graph(4);
        let c4 = cycle_graph(4);
        assert!(are_cospectral(&k4, &k4.clone(), 1e-6));
        assert!(are_cospectral(&c4, &c4.clone(), 1e-6));
        assert!(!are_cospectral(&k4, &c4, 1e-6));
    }
}
