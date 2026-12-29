//! Planar-preserving manifold seeders and MCMC move operators on `BitGraph`.
//! Pure Rust `std` with zero external crates.

use crate::builders::Rng;
use crate::bits::Bits;
use crate::graph::{BitGraph, Graph};
use crate::topology::is_planar;

/// Seed a maximal planar triangulation on `n` vertices (`3 <= n <= 128`).
///
/// Starts from `K_3` and repeatedly subdivides a tracked triangular face by
/// inserting a new vertex connected to all three boundary vertices.
/// Guaranteed simple, maximal planar, `m = 3n - 6`, and 3-vertex-connected
/// for all `n >= 4`.
pub fn seed_planar_triangulation(n: usize, rng: &mut Rng) -> Option<BitGraph> {
    PlanarTriangulation::new(n, rng).map(|t| t.graph())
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

/// No vertex, in [`PlanarTriangulation`].
const NONE: u16 = u16::MAX;

/// A maximal planar graph together with its faces, which are all triangles. Flips keep it one.
#[derive(Clone, Debug)]
pub struct PlanarTriangulation {
    n: usize,
    /// `third[u * n + v]` is the third vertex of the face to the left of the edge from `u` to `v`,
    /// or [`NONE`] if there is no such edge.
    third: Vec<u16>,
    edges: Vec<(usize, usize)>,
}

/// Replaces edge number `edge`, which joins `old`, by one that joins `new`: the other two corners of
/// the two faces beside it.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Flip {
    edge: usize,
    pub old: (usize, usize),
    pub new: (usize, usize),
}

impl PlanarTriangulation {
    /// A random planar triangulation, for `3 <= n <= 128`. Starts from a triangle, and puts one
    /// vertex after the other, in random order, into a random face.
    pub fn new(n: usize, rng: &mut Rng) -> Option<Self> {
        if !(3..=128).contains(&n) {
            return None;
        }
        let mut order: Vec<usize> = (0..n).collect();
        for i in (1..n).rev() {
            order.swap(i, rng.next_usize(i + 1));
        }
        let mut faces = Vec::with_capacity(2 * n - 4);
        faces.extend([[order[0], order[1], order[2]], [order[0], order[2], order[1]]]);
        for &v in &order[3..] {
            let i = rng.next_usize(faces.len());
            let [a, b, c] = faces[i];
            faces[i] = [a, b, v];
            faces.extend([[b, c, v], [c, a, v]]);
        }
        let mut t = PlanarTriangulation { n, third: vec![NONE; n * n], edges: Vec::with_capacity(3 * n - 6) };
        for [a, b, c] in faces {
            t.set_face(a, b, c);
            t.edges.extend([(a, b), (b, c), (c, a)].into_iter().filter(|(u, v)| u < v));
        }
        Some(t)
    }

    fn set_face(&mut self, a: usize, b: usize, c: usize) {
        for (u, v, w) in [(a, b, c), (b, c, a), (c, a, b)] {
            self.third[u * self.n + v] = w as u16;
        }
    }

    pub fn edges(&self) -> &[(usize, usize)] {
        &self.edges
    }

    pub fn graph(&self) -> BitGraph {
        let mut g = BitGraph::empty(self.n);
        self.edges.iter().for_each(|&(u, v)| {
            g.add_edge(u, v);
        });
        g
    }

    /// The flip of this edge, unless the new edge is there already.
    pub fn flip_of(&self, edge: usize) -> Option<Flip> {
        let (a, b) = self.edges[edge];
        let (c, d) = (self.third[a * self.n + b] as usize, self.third[b * self.n + a] as usize);
        (c != d && self.third[c * self.n + d] == NONE).then_some(Flip { edge, old: (a, b), new: (c, d) })
    }

    /// Carry out a flip that [`PlanarTriangulation::flip_of`] gave for the current graph.
    pub fn flip(&mut self, flip: Flip) {
        let Flip { edge, old: (a, b), new: (c, d) } = flip;
        self.third[a * self.n + b] = NONE;
        self.third[b * self.n + a] = NONE;
        self.set_face(c, d, b);
        self.set_face(d, c, a);
        self.edges[edge] = flip.new;
    }

    /// Try to flip `steps` random edges, and return how many could be.
    pub fn random_walk(&mut self, steps: usize, rng: &mut Rng) -> usize {
        let mut flipped = 0;
        for _ in 0..steps {
            if let Some(flip) = self.flip_of(rng.next_usize(self.edges.len())) {
                self.flip(flip);
                flipped += 1;
            }
        }
        flipped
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
        assert!(is_planar(&g));
        assert!(is_k_vertex_connected(&g, 3));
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
