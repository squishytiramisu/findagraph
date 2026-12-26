//! Planar-preserving manifold seeders and MCMC move operators on `BitGraph`.
//! Pure Rust `std` with zero external crates.

use crate::builders::Rng;
use crate::bits::Bits;
use crate::graph::{BitGraph, Graph};
use crate::topology::is_planar;

/// Build a maximal planar triangulation on `n` vertices together with its
/// consistently oriented triangular face list and optional directed-edge index.
fn build_triangulation_with_index(
    n: usize,
    rng: &mut Rng,
    with_index: bool,
) -> Option<(BitGraph, Vec<[usize; 3]>, Vec<u16>)> {
    if !(3..=128).contains(&n) {
        return None;
    }

    let mut g = BitGraph::empty(n);
    g.add_edge(0, 1);
    g.add_edge(1, 2);
    g.add_edge(2, 0);

    // Two faces of K_3 on the sphere with consistent opposite orientations.
    let mut faces: Vec<[usize; 3]> = Vec::with_capacity(2 * n - 4);
    faces.push([0, 1, 2]);
    faces.push([0, 2, 1]);

    let mut edge_to_face = if with_index {
        let mut idx = vec![u16::MAX; n * n];
        idx[0 * n + 1] = (0 << 2) | 0;
        idx[1 * n + 2] = (0 << 2) | 1;
        idx[2 * n + 0] = (0 << 2) | 2;
        idx[0 * n + 2] = (1 << 2) | 0;
        idx[2 * n + 1] = (1 << 2) | 1;
        idx[1 * n + 0] = (1 << 2) | 2;
        idx
    } else {
        Vec::new()
    };

    // Repeatedly insert vertex `v` inside a randomly chosen triangular face.
    // Replacing `[a, b, c]` with `[a, b, v]`, `[b, c, v]`, `[c, a, v]` preserves
    // the oriented-edge invariant, simplicity, planarity, and `m = 3n - 6`.
    for v in 3..n {
        let f_idx = rng.next_usize(faces.len());
        let [a, b, c] = faces[f_idx];
        g.add_edge(a, v);
        g.add_edge(b, v);
        g.add_edge(c, v);
        let f1 = faces.len();
        let f2 = f1 + 1;
        faces[f_idx] = [a, b, v];
        faces.push([b, c, v]);
        faces.push([c, a, v]);
        if with_index {
            let fi = (f_idx as u16) << 2;
            let f1i = (f1 as u16) << 2;
            let f2i = (f2 as u16) << 2;
            edge_to_face[b * n + v] = fi | 1;
            edge_to_face[v * n + a] = fi | 2;
            edge_to_face[b * n + c] = f1i;
            edge_to_face[c * n + v] = f1i | 1;
            edge_to_face[v * n + b] = f1i | 2;
            edge_to_face[c * n + a] = f2i;
            edge_to_face[a * n + v] = f2i | 1;
            edge_to_face[v * n + c] = f2i | 2;
        }
    }

    Some((g, faces, edge_to_face))
}

fn build_triangulation(n: usize, rng: &mut Rng) -> Option<(BitGraph, Vec<[usize; 3]>)> {
    build_triangulation_with_index(n, rng, false).map(|(g, faces, _)| (g, faces))
}

/// Seed a maximal planar triangulation on `n` vertices (`3 <= n <= 128`).
///
/// Starts from `K_3` and repeatedly subdivides a tracked triangular face by
/// inserting a new vertex connected to all three boundary vertices.
/// Guaranteed simple, maximal planar, `m = 3n - 6`, and 3-vertex-connected
/// for all `n >= 4`.
pub fn seed_planar_triangulation(n: usize, rng: &mut Rng) -> Option<BitGraph> {
    build_triangulation(n, rng).map(|(g, _)| g)
}

/// Seed a connected planar bipartite graph on `n` vertices (`n <= 128`).
///
/// For `n >= 4`, starts from `C_4` (two oppositely oriented quadrilateral faces)
/// and repeatedly inserts each new vertex inside a random quadrilateral face,
/// connecting it to two opposite boundary vertices of the opposite color.
/// This yields a simple planar bipartite quadrangulation (`m = 2n - 4`) that is
/// connected (in fact 2-connected), bipartite, and planar.
pub fn seed_planar_bipartite(n: usize, rng: &mut Rng) -> Option<BitGraph> {
    if n > 128 {
        return None;
    }
    if n <= 1 {
        return Some(BitGraph::empty(n));
    }
    if n == 2 {
        let mut g = BitGraph::empty(2);
        g.add_edge(0, 1);
        return Some(g);
    }
    if n == 3 {
        let mut g = BitGraph::empty(3);
        g.add_edge(0, 1);
        g.add_edge(1, 2);
        return Some(g);
    }

    let mut g = BitGraph::empty(n);
    g.add_edge(0, 1);
    g.add_edge(1, 2);
    g.add_edge(2, 3);
    g.add_edge(3, 0);

    // Track oriented 4-faces `[a, b, c, d]` where `a, c` share a color and
    // `b, d` share the opposite color.
    let mut faces: Vec<[usize; 4]> = Vec::with_capacity(n - 2);
    faces.push([0, 1, 2, 3]);
    faces.push([0, 3, 2, 1]);

    for v in 4..n {
        let f_idx = rng.next_usize(faces.len());
        let [a, b, c, d] = faces[f_idx];
        // Choose which opposite pair on the quad to connect `v` to.
        if rng.next_usize(2) == 0 {
            g.add_edge(v, b);
            g.add_edge(v, d);
            faces[f_idx] = [a, b, v, d];
            faces.push([c, d, v, b]);
        } else {
            g.add_edge(v, a);
            g.add_edge(v, c);
            faces[f_idx] = [b, c, v, a];
            faces.push([d, a, v, c]);
        }
    }

    Some(g)
}

/// A maximal planar triangulation equipped with its consistently oriented
/// triangular faces, enabling fast Pachner 2-2 edge flips that stay strictly
/// inside the manifold of simple maximal planar graphs.
pub struct PlanarTriangulation {
    g: BitGraph,
    faces: Vec<[usize; 3]>,
    edge_to_face: Vec<u16>,
}

impl PlanarTriangulation {
    /// Construct a new random planar triangulation on `n` vertices (`3 <= n <= 128`).
    pub fn new(n: usize, rng: &mut Rng) -> Option<Self> {
        let (g, faces, edge_to_face) = build_triangulation_with_index(n, rng, true)?;
        Some(Self { g, faces, edge_to_face })
    }

    /// Borrow the underlying `BitGraph`.
    #[inline]
    pub fn graph(&self) -> &BitGraph {
        &self.g
    }

    /// Attempt a single Pachner 2-2 edge flip on a random edge.
    ///
    /// Picks a face `[a, b, c]` and one of its directed edges `a -> b`, locates
    /// the unique adjacent face `[b, a, d]` in O(1), and if `c != d` and `!g.has_edge(c, d)`,
    /// replaces edge `(a, b)` with `(c, d)` and updates both faces to
    /// `[b, c, d]` and `[a, d, c]`.
    pub fn flip_edge(&mut self, rng: &mut Rng) -> bool {
        let n = self.g.n();
        if self.faces.is_empty() || n < 4 {
            return false;
        }
        let f1_idx = rng.next_usize(self.faces.len());
        let slot = rng.next_usize(3);
        let f1 = self.faces[f1_idx];
        let a = f1[slot];
        let b = f1[(slot + 1) % 3];
        let c = f1[(slot + 2) % 3];

        // O(1) lookup of the unique opposite face containing directed edge `b -> a`.
        let entry = self.edge_to_face[b * n + a];
        if entry == u16::MAX {
            return false;
        }
        let f2_idx = (entry >> 2) as usize;
        let s = (entry & 3) as usize;
        let d = self.faces[f2_idx][(s + 2) % 3];

        if c == d || self.g.has_edge(c, d) {
            return false;
        }

        self.g.remove_edge(a, b);
        self.g.add_edge(c, d);
        self.faces[f1_idx] = [b, c, d];
        self.faces[f2_idx] = [a, d, c];

        self.edge_to_face[a * n + b] = u16::MAX;
        self.edge_to_face[b * n + a] = u16::MAX;
        let f1i = (f1_idx as u16) << 2;
        let f2i = (f2_idx as u16) << 2;
        self.edge_to_face[b * n + c] = f1i;
        self.edge_to_face[c * n + d] = f1i | 1;
        self.edge_to_face[d * n + b] = f1i | 2;
        self.edge_to_face[a * n + d] = f2i;
        self.edge_to_face[d * n + c] = f2i | 1;
        self.edge_to_face[c * n + a] = f2i | 2;
        true
    }

    /// Perform `steps` attempted Pachner 2-2 edge flips, returning the number
    /// of accepted flips.
    pub fn random_walk(&mut self, steps: usize, rng: &mut Rng) -> usize {
        let mut accepted = 0usize;
        for _ in 0..steps {
            if self.flip_edge(rng) {
                accepted += 1;
            }
        }
        accepted
    }
}

/// Attempt a planarity-preserving single-edge swap on a general `BitGraph`.
///
/// Removes a random existing edge `(u, v)` and adds a random non-edge `(x, y)`,
/// accepting the move only if `is_planar(g)` remains true. Reverts otherwise.
pub fn planar_edge_swap_preserving<B: Bits>(g: &mut Graph<B>, rng: &mut Rng) -> bool {
    let n = g.n();
    let m = g.m();
    if n < 2 || m == 0 {
        return false;
    }
    let max_edges = n * (n - 1) / 2;
    if m >= max_edges {
        return false;
    }

    let mut target = rng.next_usize(m);
    let mut u = 0usize;
    let mut v = 0usize;
    for i in 0..n {
        if i + 1 >= n {
            break;
        }
        let mask = g.row(i) & B::at_least(i + 1);
        let cnt = mask.count_ones() as usize;
        if target < cnt {
            u = i;
            let mut msk = mask;
            for _ in 0..target {
                msk.clear_lowest();
            }
            v = msk.trailing_zeros() as usize;
            break;
        }
        target -= cnt;
    }

    let mut chosen_non_edge = None;
    for _ in 0..32 {
        let x = rng.next_usize(n);
        let y = rng.next_usize(n);
        if x == y {
            continue;
        }
        if (x == u && y == v) || (x == v && y == u) {
            continue;
        }
        if !g.has_edge(x, y) {
            chosen_non_edge = Some((x, y));
            break;
        }
    }

    let Some((x, y)) = chosen_non_edge else {
        return false;
    };

    g.remove_edge(u, v);
    g.add_edge(x, y);
    if is_planar(g) {
        true
    } else {
        g.remove_edge(x, y);
        g.add_edge(u, v);
        false
    }
}

/// Attempt a degree-preserving 2-switch that stays strictly inside the
/// bipartition `(side_a, !side_a)`.
///
/// Only swaps pairs of edges oriented from `side_a` to `!side_a`, replacing
/// `(u, v)` and `(x, y)` with `(u, y)` and `(x, v)`.
pub fn bipartite_two_switch<B: Bits>(g: &mut Graph<B>, side_a: B, rng: &mut Rng) -> bool {
    if g.m() < 2 {
        return false;
    }

    let n = g.n();
    let side_b = !side_a;
    let n_mask = B::first(n);
    let a_mask = side_a & n_mask;

    let mut total_cross = 0usize;
    let mut a_iter = a_mask;
    while a_iter != B::ZERO {
        let u = a_iter.trailing_zeros() as usize;
        total_cross += (g.row(u) & side_b).count_ones() as usize;
        a_iter.clear_lowest();
    }
    if total_cross < 2 {
        return false;
    }

    fn nth_cross<B: Bits>(g: &Graph<B>, a_mask: B, side_b: B, target: usize) -> (usize, usize) {
        let mut rem = target;
        let mut it = a_mask;
        while it != B::ZERO {
            let u = it.trailing_zeros() as usize;
            let mut nbrs = g.row(u) & side_b;
            let cnt = nbrs.count_ones() as usize;
            if rem < cnt {
                for _ in 0..rem {
                    nbrs.clear_lowest();
                }
                return (u, nbrs.trailing_zeros() as usize);
            }
            rem -= cnt;
            it.clear_lowest();
        }
        unreachable!()
    }

    for _ in 0..32 {
        let i = rng.next_usize(total_cross);
        let j = rng.next_usize(total_cross);
        if i == j {
            continue;
        }
        let (u, v) = nth_cross(g, a_mask, side_b, i);
        let (x, y) = nth_cross(g, a_mask, side_b, j);
        if g.two_switch(u, v, x, y) {
            return true;
        }
    }

    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::topology::is_k_vertex_connected;

    #[test]
    fn seed_planar_triangulation_properties() {
        let mut rng = Rng::new(0x1234_5678);
        let g = seed_planar_triangulation(12, &mut rng).expect("valid n=12 triangulation");
        assert_eq!(g.n(), 12);
        assert_eq!(g.m(), 3 * 12 - 6);
        assert!(is_planar(&g));
        assert!(is_k_vertex_connected(&g, 3));

        assert!(seed_planar_triangulation(2, &mut rng).is_none());
        let k3 = seed_planar_triangulation(3, &mut rng).expect("n=3 is K3");
        assert_eq!(k3.m(), 3);
        assert!(is_planar(&k3));
        assert!(seed_planar_triangulation(129, &mut rng).is_none());
    }

    #[test]
    fn planar_triangulation_random_walk_preserves_manifold() {
        let mut rng = Rng::new(0xDEAD_BEEF);
        let n = 12;
        let mut pt = PlanarTriangulation::new(n, &mut rng).expect("valid triangulation");
        let accepted = pt.random_walk(200, &mut rng);
        assert!(accepted > 0, "expected at least one accepted Pachner flip");
        let g = pt.graph();
        assert_eq!(g.n(), n);
        assert_eq!(g.m(), 3 * n - 6);
        assert!(is_planar(g));
        assert!(is_k_vertex_connected(g, 3));
    }

    #[test]
    fn seed_planar_bipartite_properties() {
        let mut rng = Rng::new(0xCAFE_BABE);
        let g = seed_planar_bipartite(10, &mut rng).expect("valid n=10 planar bipartite");
        assert_eq!(g.n(), 10);
        assert!(g.is_connected());
        assert!(g.is_bipartite());
        assert!(is_planar(&g));

        assert!(seed_planar_bipartite(129, &mut rng).is_none());
        assert_eq!(seed_planar_bipartite(0, &mut rng).unwrap().n(), 0);
        assert_eq!(seed_planar_bipartite(1, &mut rng).unwrap().n(), 1);
        assert!(seed_planar_bipartite(2, &mut rng).unwrap().is_connected());
        assert!(seed_planar_bipartite(3, &mut rng).unwrap().is_bipartite());
    }

    #[test]
    fn bipartite_two_switch_preserves_degrees_and_bipartition() {
        let mut rng = Rng::new(0x0F0F_1E1E);
        let mut g = BitGraph::empty(6);
        // Side A = {0, 1, 2}, Side B = {3, 4, 5}.
        let side_a: u128 = (1 << 0) | (1 << 1) | (1 << 2);
        g.add_edge(0, 3);
        g.add_edge(1, 4);
        g.add_edge(2, 5);
        g.add_edge(0, 4);
        let orig_deg = g.degrees();

        let mut accepted = 0usize;
        for _ in 0..50 {
            if bipartite_two_switch(&mut g, side_a, &mut rng) {
                accepted += 1;
                assert_eq!(g.degrees(), orig_deg);
                assert!(g.is_bipartite());
                for (u, v) in g.edge_list() {
                    let u_a = ((side_a >> u) & 1) == 1;
                    let v_a = ((side_a >> v) & 1) == 1;
                    assert_ne!(u_a, v_a);
                }
            }
        }
        assert!(accepted > 0, "expected at least one accepted bipartite 2-switch");
    }

    #[test]
    fn planar_edge_swap_preserving_stays_planar() {
        let mut rng = Rng::new(0xABCD_EF01);
        let mut g = seed_planar_bipartite(8, &mut rng).expect("planar bipartite");
        let orig_m = g.m();
        let mut accepted = 0usize;
        for _ in 0..50 {
            if planar_edge_swap_preserving(&mut g, &mut rng) {
                accepted += 1;
            }
            assert_eq!(g.m(), orig_m);
            assert!(is_planar(&g));
        }
        assert!(accepted > 0, "expected at least one accepted planar edge swap");
    }
}
