//! Graphs that are a union of planar graphs.
//!
//! The thickness of a graph is the least number of planar graphs whose union it is. It is NP-hard
//! to work out, so a search that proposes graphs and then checks them gets nowhere. [`Layers`] turns
//! it around: it holds the planar graphs, and changes them so that they stay planar. Every graph
//! that the search visits has the thickness that was asked for, and comes with the proof.
//!
//! Each layer is a triangulation, because every planar graph is a part of one, and flips of single
//! edges reach every triangulation from every other. Edges of the union can be hidden, which makes
//! the graphs with fewer edges available too.

use crate::graph::bits::Bits;
use crate::graph::builders::Rng;
use crate::graph::Graph;
use crate::search::triangulation::{Flip, PlanarTriangulation};
use crate::query::spec::Certificate;
use crate::props::topology::is_planar;

/// One of this many moves hides or shows an edge. The others are flips.
const HIDE_ONE_IN: usize = 16;
/// Orders of the edges in which [`split`] tries to place them.
const ATTEMPTS: u64 = 60;

/// Planar triangulations on the same vertices, and the graph that is their union without the hidden
/// edges.
#[derive(Clone, Debug)]
pub struct Layers {
    n: usize,
    layers: Vec<PlanarTriangulation>,
    /// By pair of vertices: the number of layers that join them, and whether the edge is hidden.
    /// Only pairs that some layer joins can be hidden.
    times: Vec<u8>,
    hidden: Vec<bool>,
}

/// A change of [`Layers`] that keeps every layer planar.
#[derive(Clone, Copy, Debug)]
pub enum LayerMove {
    Flip(usize, Flip),
    /// Hide the edge if it is shown, and show it if it is hidden.
    Hide((usize, usize)),
}

impl Layers {
    /// Random layers with nothing hidden, for 3 to 128 vertices.
    pub fn random(n: usize, count: usize, rng: &mut Rng) -> Option<Self> {
        let layers = (0..count).map(|_| PlanarTriangulation::new(n, rng)).collect::<Option<Vec<_>>>()?;
        let mut out = Layers { n, layers, times: vec![0; n * n], hidden: vec![false; n * n] };
        for i in 0..count {
            for e in out.layers[i].edges().to_vec() {
                let pair = out.pair(e);
                out.times[pair] += 1;
            }
        }
        Some(out)
    }

    fn pair(&self, (u, v): (usize, usize)) -> usize {
        u.min(v) * self.n + u.max(v)
    }

    /// The union, without the hidden edges.
    pub fn graph<B: Bits>(&self) -> Graph<B> {
        let mut g = Graph::empty(self.n);
        for (u, v) in self.parts().into_iter().flatten() {
            g.add_edge(u, v);
        }
        g
    }

    /// Planar graphs without a common edge whose union is [`Layers::graph`].
    pub fn parts(&self) -> Vec<Vec<(usize, usize)>> {
        let mut seen = self.hidden.clone();
        let mut part = |layer: &PlanarTriangulation| {
            let new = |&(u, v): &(usize, usize)| (!std::mem::replace(&mut seen[self.pair((u, v))], true)).then_some((u.min(v), u.max(v)));
            layer.edges().iter().filter_map(new).collect()
        };
        self.layers.iter().map(&mut part).collect()
    }

    /// Choose a move, and list what it changes in the union.
    pub fn propose(&self, rng: &mut Rng, changes: &mut Vec<((usize, usize), bool)>) -> Option<LayerMove> {
        let i = rng.next_usize(self.layers.len());
        let edge = rng.next_usize(self.layers[i].edges().len());
        if rng.next_usize(HIDE_ONE_IN) == 0 {
            let e = self.layers[i].edges()[edge];
            changes.push((e, self.hidden[self.pair(e)]));
            return Some(LayerMove::Hide(e));
        }
        let flip = self.layers[i].flip_of(edge)?;
        if self.times[self.pair(flip.old)] == 1 && !self.hidden[self.pair(flip.old)] {
            changes.push((flip.old, false));
        }
        if self.times[self.pair(flip.new)] == 0 {
            changes.push((flip.new, true));
        }
        Some(LayerMove::Flip(i, flip))
    }

    /// Carry out a move that [`Layers::propose`] gave for the current layers.
    pub fn apply(&mut self, change: LayerMove) {
        match change {
            LayerMove::Hide(e) => {
                let pair = self.pair(e);
                self.hidden[pair] = !self.hidden[pair];
            }
            LayerMove::Flip(i, flip) => {
                let (old, new) = (self.pair(flip.old), self.pair(flip.new));
                self.layers[i].flip(flip);
                self.times[old] -= 1;
                self.times[new] += 1;
                if self.times[old] == 0 {
                    self.hidden[old] = false;
                }
            }
        }
    }
}

fn graph_of<B: Bits>(n: usize, edges: &[(usize, usize)]) -> Graph<B> {
    let mut g = Graph::empty(n);
    edges.iter().for_each(|&(u, v)| {
        g.add_edge(u, v);
    });
    g
}

/// Whether these edge sets are planar and their union is the graph.
pub fn is_split<B: Bits>(g: &Graph<B>, parts: &[Vec<(usize, usize)>]) -> bool {
    let n = g.n();
    let inside = parts.iter().flatten().all(|&(u, v)| u < n && v < n && g.has_edge(u, v));
    inside
        && graph_of::<B>(n, &parts.concat()).m() == g.m()
        && parts.iter().all(|part| is_planar(&graph_of::<B>(n, part)))
}

/// Try to write the graph as a union of `count` planar graphs, by placing its edges one after the
/// other in several orders. `None` does not mean that it is impossible.
pub fn split<B: Bits>(g: &Graph<B>, count: usize) -> Option<Vec<Vec<(usize, usize)>>> {
    let mut edges = g.edge_list();
    let mut rng = Rng::new(1);
    'orders: for _ in 0..ATTEMPTS {
        let mut layers = vec![Graph::<B>::empty(g.n()); count];
        for i in 0..edges.len() {
            let (u, v) = edges[i];
            let fits = layers.iter_mut().any(|layer| {
                layer.add_edge(u, v);
                let planar = is_planar(layer);
                if !planar {
                    layer.remove_edge(u, v);
                }
                planar
            });
            if !fits {
                // Edges that did not fit come first the next time.
                edges[..=i].rotate_right(1);
                let (a, b) = (rng.next_usize(edges.len()), rng.next_usize(edges.len()));
                edges.swap(a, b);
                continue 'orders;
            }
        }
        return Some(layers.iter().map(Graph::edge_list).collect());
    }
    None
}

/// Whether the graph is a union of `count` planar graphs, by these parts or else by [`split`].
pub fn certificate<B: Bits>(g: &Graph<B>, count: usize, parts: Option<&[Vec<(usize, usize)>]>) -> Certificate {
    let own = if parts.is_none() { split(g, count) } else { None };
    let parts = parts.or(own.as_deref()).filter(|parts| parts.len() <= count && is_split(g, parts));
    Certificate {
        property: format!("thickness<={count}"),
        satisfied: parts.is_some(),
        evidence: match parts {
            Some(parts) => format!("planar parts: {parts:?}"),
            None => format!("no {count} planar graphs with this union were found"),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn complete_graph<B: Bits>(n: usize) -> Graph<B> {
        let mut g = Graph::empty(n);
        for v in 0..n {
            (0..v).for_each(|u| {
                g.add_edge(u, v);
            });
        }
        g
    }

    #[test]
    fn moves_change_the_union_as_announced_and_keep_the_layers_planar() {
        let mut rng = Rng::new(3);
        for (n, count) in [(4, 1), (11, 2), (16, 3)] {
            let mut layers = Layers::random(n, count, &mut rng).unwrap();
            let mut g: Graph<u128> = layers.graph();
            let mut changes = Vec::new();
            for step in 0..3_000 {
                changes.clear();
                let Some(change) = layers.propose(&mut rng, &mut changes) else { continue };
                for &((u, v), present) in &changes {
                    assert_ne!(g.has_edge(u, v), present, "step {step}");
                    if present { g.add_edge(u, v) } else { g.remove_edge(u, v) };
                }
                layers.apply(change);
                if step % 100 == 0 {
                    assert_eq!(layers.graph::<u128>().edge_list(), g.edge_list());
                    assert!(is_split(&g, &layers.parts()) && layers.parts().len() == count);
                }
            }
        }
        assert!(Layers::random(2, 2, &mut rng).is_none());
    }

    #[test]
    fn the_thickness_of_complete_graphs() {
        // K8 is a union of two planar graphs, and K9 is not (Battle, Harary and Kodama; Tutte).
        let certificate = |n, count| certificate::<u128>(&complete_graph(n), count, None);
        assert!(certificate(4, 1).satisfied && !certificate(5, 1).satisfied);
        assert!(certificate(7, 2).satisfied && !certificate(9, 2).satisfied);
        let k5: Graph<u128> = complete_graph(5);
        assert!(!is_split(&k5, &[k5.edge_list()]), "a part must be planar");
        assert!(!is_split(&k5, &[vec![(0, 1)], vec![(2, 3)]]), "every edge must be in a part");
    }
}
