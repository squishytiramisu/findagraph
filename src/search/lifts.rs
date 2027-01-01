//! Regular graphs with a rotation: moves that keep both.
//!
//! The vertices are divided into blocks of `cycle` consecutive ones, and moving every vertex one
//! step along its block is a symmetry. Such a graph is a lift of a small multigraph with one vertex
//! per block, whose edges carry the number of steps. An edge comes with all its copies, its orbit,
//! which is named by any one of them. A move exchanges the ends of two orbits or turns one end, so
//! that all degrees stay. The adjacency of a small multigraph and a few numbers are all there is to
//! search, and yet many extremal graphs are of this kind.

use crate::graph::bits::Bits;
use crate::graph::builders::Rng;
use crate::graph::Graph;

/// Tries to connect the blocks before [`random`] gives up.
const ATTEMPTS: usize = 2_000;

type Edge = (usize, usize);

/// Orbits to remove, by position in the list, and orbits to add.
#[derive(Clone, Copy, Debug, Default)]
pub struct Exchange {
    pub out: [Option<usize>; 2],
    pub into: [Option<Edge>; 2],
}

/// `v`, moved by `steps` along its block.
fn turned(v: usize, steps: usize, cycle: usize) -> usize {
    v / cycle * cycle + (v % cycle + steps) % cycle
}

/// Whether the edge joins opposite vertices of a block. Its orbit has only `cycle / 2` copies, and
/// adds 1 to the degrees of the block instead of 2.
fn is_diameter((u, v): Edge, cycle: usize) -> bool {
    u / cycle == v / cycle && cycle.is_multiple_of(2) && (u + cycle - v % cycle) % cycle == (cycle / 2 + u / cycle * cycle) % cycle
}

/// All copies of an edge.
pub fn copies(e: Edge, cycle: usize) -> impl Iterator<Item = Edge> {
    let count = if is_diameter(e, cycle) { cycle / 2 } else { cycle };
    (0..count).map(move |i| (turned(e.0, i, cycle), turned(e.1, i, cycle)))
}

fn same_orbit(e: Edge, (u, v): Edge, cycle: usize) -> bool {
    copies(e, cycle).any(|f| f == (u, v) || f == (v, u))
}

/// Orbits of a random graph with this degree. `None` if there is none or it was not found.
pub fn random(n: usize, cycle: usize, degree: usize, rng: &mut Rng) -> Option<Vec<Edge>> {
    if cycle == 0 || !n.is_multiple_of(cycle) {
        return None;
    }
    let blocks = n / cycle;
    let mut ends: Vec<usize> = (0..blocks * degree).map(|i| i % blocks).collect();
    let single = ends.len() % 2 == 1;
    if single && cycle % 2 == 1 {
        return None;
    }
    'attempts: for _ in 0..ATTEMPTS {
        for i in (1..ends.len()).rev() {
            ends.swap(i, rng.next_usize(i + 1));
        }
        let mut orbits: Vec<Edge> = Vec::new();
        let (first, pairs) = ends.split_at(usize::from(single));
        let diameters = first.iter().map(|a| (a * cycle, a * cycle + cycle / 2));
        let others = pairs.as_chunks::<2>().0.iter().map(|p| (p[0] * cycle, p[1] * cycle + rng.next_usize(cycle)));
        for (i, e) in diameters.chain(others).enumerate() {
            let wrong = e.0 == e.1 || is_diameter(e, cycle) && i >= first.len();
            if wrong || orbits.iter().any(|&f| same_orbit(f, e, cycle)) {
                continue 'attempts;
            }
            orbits.push(e);
        }
        return Some(orbits);
    }
    None
}

pub fn graph<B: Bits>(n: usize, cycle: usize, orbits: &[Edge]) -> Graph<B> {
    let mut g = Graph::empty(n);
    for (u, v) in orbits.iter().flat_map(|&e| copies(e, cycle)) {
        g.add_edge(u, v);
    }
    g
}

/// Choose a move, and list the edges that it removes and adds.
pub fn propose<B: Bits>(
    g: &Graph<B>,
    cycle: usize,
    orbits: &[Edge],
    rng: &mut Rng,
    changes: &mut Vec<(Edge, bool)>,
) -> Option<Exchange> {
    if orbits.is_empty() {
        return None;
    }
    let (i, j) = (rng.next_usize(orbits.len()), rng.next_usize(orbits.len()));
    let (mut a, b) = (orbits[i], orbits[j]);
    let (half_a, half_b) = (is_diameter(a, cycle), is_diameter(b, cycle));
    if rng.next_u64() & 1 == 1 {
        a = (a.1, a.0);
    }
    let mut join = |u: usize, v: usize| (u, v / cycle * cycle + rng.next_usize(cycle));
    let diameter = |u: usize| (u, turned(u, cycle / 2, cycle));
    // New orbits, and how many of them, from the end, are diameters.
    let (into, diameters) = match (i == j, half_a, half_b) {
        (true, true, _) => return None,
        // Turn one end, or let each end go to the opposite vertex.
        (true, false, _) if cycle.is_multiple_of(2) && orbits.len() % 4 == j % 4 => ([Some(diameter(a.0)), Some(diameter(a.1))], 2),
        (true, false, _) => ([Some(join(a.0, a.1)), None], 0),
        (false, true, true) => ([Some(join(a.0, b.0)), None], 0),
        (false, true, false) => ([Some(join(b.0, a.0)), Some(diameter(b.1))], 1),
        (false, false, true) => ([Some(join(a.0, b.0)), Some(diameter(a.1))], 1),
        (false, false, false) => ([Some(join(a.0, b.1)), Some(join(b.0, a.1))], 0),
    };
    let out = [Some(i), (i != j).then_some(j)];
    let count = into.iter().flatten().count();
    for (k, &e) in into.iter().flatten().enumerate() {
        let known = g.has_edge(e.0, e.1) && !out.iter().flatten().any(|&o| same_orbit(orbits[o], e, cycle));
        if e.0 == e.1 || known || is_diameter(e, cycle) != (k + diameters >= count) {
            return None;
        }
    }
    if let [Some(e), Some(f)] = into {
        if same_orbit(e, f, cycle) {
            return None;
        }
    }
    changes.extend(out.iter().flatten().flat_map(|&o| copies(orbits[o], cycle)).map(|e| (e, false)));
    changes.extend(into.iter().flatten().flat_map(|&e| copies(e, cycle)).map(|e| (e, true)));
    Some(Exchange { out, into })
}

/// Bring the list of orbits up to date with a move.
pub fn apply(orbits: &mut Vec<Edge>, Exchange { mut out, into }: Exchange) {
    out.sort_unstable();
    for i in out.into_iter().flatten().rev() {
        orbits.swap_remove(i);
    }
    orbits.extend(into.into_iter().flatten());
}

/// Whether moving every vertex one step along its block of `cycle` vertices is a symmetry.
pub fn has_rotation<B: Bits>(g: &Graph<B>, cycle: usize) -> bool {
    let turn = |v| turned(v, 1, cycle);
    cycle > 0 && g.n().is_multiple_of(cycle) && g.edge_list().into_iter().all(|(u, v)| g.has_edge(turn(u), turn(v)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn moves_keep_the_degrees_and_the_rotation() {
        let mut rng = Rng::new(4);
        for (n, cycle, degree) in [(24, 4, 3), (30, 5, 3), (18, 6, 3), (20, 2, 4), (9, 3, 4), (14, 14, 3), (12, 1, 3)] {
            let mut orbits = random(n, cycle, degree, &mut rng).unwrap();
            let mut g: Graph<u128> = graph(n, cycle, &orbits);
            let (mut changes, mut made) = (Vec::new(), 0);
            for _ in 0..2_000 {
                changes.clear();
                let Some(exchange) = propose(&g, cycle, &orbits, &mut rng, &mut changes) else { continue };
                for &((u, v), present) in &changes {
                    assert!(u != v && g.has_edge(u, v) != present, "{n} {cycle}: {exchange:?}");
                    if present { g.add_edge(u, v) } else { g.remove_edge(u, v) };
                }
                apply(&mut orbits, exchange);
                made += 1;
                assert_eq!(g.edge_list(), graph::<u128>(n, cycle, &orbits).edge_list());
                assert!(has_rotation(&g, cycle) && g.degrees().iter().all(|&d| d == degree));
            }
            assert!(made > 50, "{n} {cycle} {degree}: {made}");
        }
        assert!(random(15, 5, 3, &mut rng).is_none(), "an odd number of edges");
    }
}
