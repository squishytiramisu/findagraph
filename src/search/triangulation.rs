//! Planar triangulations, and the edge flips that lead from one to another.

use crate::graph::builders::Rng;
use crate::graph::BitGraph;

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
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::props::topology::is_planar;
    use crate::props::topology::is_k_vertex_connected;

    #[test]
    fn flips_keep_a_triangulation() {
        let mut rng = Rng::new(0xDEAD_BEEF);
        assert!(PlanarTriangulation::new(2, &mut rng).is_none());
        assert!(PlanarTriangulation::new(129, &mut rng).is_none());
        for n in [3, 4, 12] {
            let mut t = PlanarTriangulation::new(n, &mut rng).unwrap();
            let mut flipped = 0;
            for _ in 0..200 {
                if let Some(flip) = t.flip_of(rng.next_usize(t.edges().len())) {
                    t.flip(flip);
                    flipped += 1;
                }
            }
            assert_eq!(flipped > 0, n > 4);
            let g = t.graph();
            assert_eq!((g.n(), g.m()), (n, 3 * n - 6));
            assert!(is_planar(&g));
            assert!(n < 4 || is_k_vertex_connected(&g, 3));
        }
    }
}
