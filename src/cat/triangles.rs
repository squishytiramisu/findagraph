//! Triangles that share no edge, and edges that meet every triangle.
//!
//! The *triangle packing number* is the largest number of triangles without a common edge, and the
//! *triangle cover number* the fewest edges whose removal leaves no triangle. Every cover has an edge
//! in each packed triangle, and all edges of a largest packing form a cover, so the cover number is
//! between the packing number and three times it. Tuza conjectured that two times is enough.
//!
//! Both numbers add up over *clusters*: classes of triangles linked through shared edges. Within a
//! cluster, a packing is searched for by branching on an edge in few triangles, and a cover with the
//! solver for smallest sets of [`super::minimum`]. In both cases a quick search comes first, and in
//! most graphs its result meets one of these bounds:
//!
//! * At a vertex of degree `d`, packed triangles use at most `2 * floor(d / 2)` edges. If all degrees
//!   are even, then so are those of the edges left over, and one or two edges cannot be left over.
//! * An edge survives the removal of all but two vertices. So over all ways to remove one of `n`
//!   vertices, the cover numbers add up to at most `n - 2` times that of the whole graph.

use super::minimum::{entry, hitting_set_between, members, with_set_type};
use super::parameter::{Arg, Cost, Parameter, Value};
use super::structure::Structure;
use crate::graph::bits::{Bits, MAX_CAPACITY};
use crate::graph::builders::Rng;
use std::collections::HashMap;

/// Triangles linked through shared edges, as positions in `edges`.
#[derive(Default)]
struct Cluster {
    /// Vertices are numbered from 0 to `vertices - 1`.
    vertices: usize,
    edges: Vec<(usize, usize)>,
    triangles: Vec<[usize; 3]>,
}

fn clusters(s: &Structure) -> Vec<Cluster> {
    let neighbors = s.neighbors();
    let edges: Vec<(usize, usize)> =
        (0..s.n).flat_map(|u| neighbors[u].iter().filter(move |&&v| v > u).map(move |&v| (u, v))).collect();
    let position = |u: usize, v: usize| edges.binary_search(&(u, v)).ok();
    let mut triangles = Vec::new();
    for (i, &(u, v)) in edges.iter().enumerate() {
        for &w in neighbors[v].iter().filter(|&&w| w > v) {
            if let (Some(j), Some(k)) = (position(u, w), position(v, w)) {
                triangles.push([i, j, k]);
            }
        }
    }
    // Union-find over the edges.
    let mut parent: Vec<usize> = (0..edges.len()).collect();
    fn root(parent: &mut [usize], mut i: usize) -> usize {
        while parent[i] != i {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        i
    }
    for &[i, j, k] in &triangles {
        let top = root(&mut parent, i);
        for other in [j, k] {
            let other = root(&mut parent, other);
            parent[other] = top;
        }
    }
    let mut out: Vec<Cluster> = Vec::new();
    let mut cluster_of = HashMap::new();
    let mut edge_at = HashMap::new();
    let mut vertex_at = HashMap::new();
    for triangle in &triangles {
        let c = *cluster_of.entry(root(&mut parent, triangle[0])).or_insert(out.len());
        if c == out.len() {
            out.push(Cluster::default());
        }
        let cluster = &mut out[c];
        let local = triangle.map(|e| {
            *edge_at.entry(e).or_insert_with(|| {
                let mut vertex = |v: usize| {
                    *vertex_at.entry((c, v)).or_insert_with(|| {
                        cluster.vertices += 1;
                        cluster.vertices - 1
                    })
                };
                let (u, v) = (vertex(edges[e].0), vertex(edges[e].1));
                cluster.edges.push((u, v));
                cluster.edges.len() - 1
            })
        });
        cluster.triangles.push(local);
    }
    out
}

/// Adds up a number over all clusters.
macro_rules! sum_over_clusters {
    ($s:expr, $f:ident) => {{
        let mut total = 0;
        for cluster in clusters($s) {
            if cluster.edges.len() > MAX_CAPACITY {
                return Value::TooLarge;
            }
            total += with_set_type!(cluster.edges.len(), B => $f::<B>(&cluster, &sets::<B>(&cluster)));
        }
        Value::Num(total as f64)
    }};
}

fn sets<B: Bits>(cluster: &Cluster) -> Vec<B> {
    cluster.triangles.iter().map(|t| t.iter().fold(B::ZERO, |set, &e| set | B::bit(e))).collect()
}

fn triangle_packing(s: &Structure, _: &[Arg]) -> Value {
    sum_over_clusters!(s, most_disjoint)
}

fn triangle_cover(s: &Structure, _: &[Arg]) -> Value {
    sum_over_clusters!(s, fewest_edges)
}

/// Upper bound on the number of triangles without a common edge among these edges.
fn room<B: Bits>(cluster: &Cluster, edges: B, degree: &mut Vec<usize>) -> usize {
    degree.clear();
    degree.resize(cluster.vertices, 0);
    for e in members(edges) {
        let (u, v) = cluster.edges[e];
        degree[u] += 1;
        degree[v] += 1;
    }
    let usable = degree.iter().map(|d| d / 2).sum::<usize>();
    let count = edges.count_ones() as usize;
    // `usable` is the number of edges exactly if all degrees are even.
    if usable == count && !count.is_multiple_of(3) { count.saturating_sub(3) / 3 } else { usable / 3 }
}

fn most_disjoint<B: Bits>(cluster: &Cluster, triangles: &[B]) -> usize {
    let mut degree = Vec::new();
    let all = triangles.iter().fold(B::ZERO, |all, &t| all | t);
    let most = room(cluster, all, &mut degree);
    let best = quick_packing(triangles, most);
    let mut search = Packing { cluster, best, most, degree, uses: vec![0; cluster.edges.len()] };
    search.extend(triangles.to_vec(), 0);
    search.best
}

/// Adds triangles in random order, also when one other has to make way. Stops at `most`, or after a
/// number of steps in proportion to the number of triangles.
fn quick_packing<B: Bits>(triangles: &[B], most: usize) -> usize {
    const ROUNDS: usize = 30;
    let mut rng = Rng::new(1);
    let mut packed: Vec<B> = Vec::new();
    for _ in 0..ROUNDS * triangles.len() {
        if packed.len() == most {
            break;
        }
        let new = triangles[rng.next_usize(triangles.len())];
        let mut hit = (0..packed.len()).filter(|&i| packed[i] & new != B::ZERO);
        match (hit.next(), hit.next()) {
            (None, _) => packed.push(new),
            (Some(i), None) => packed[i] = new,
            _ => {}
        }
    }
    packed.len()
}

/// Branch and bound for the most triangles without a common edge.
struct Packing<'a> {
    cluster: &'a Cluster,
    best: usize,
    /// Upper bound for the whole cluster.
    most: usize,
    /// Reused in every step: degrees of the vertices, and the triangles left at each edge.
    degree: Vec<usize>,
    uses: Vec<u32>,
}

impl Packing<'_> {
    /// Looks for more than `best` triangles, of which `taken` are chosen and the others are in `left`.
    fn extend<B: Bits>(&mut self, mut left: Vec<B>, mut taken: usize) {
        loop {
            self.best = self.best.max(taken);
            let all = left.iter().fold(B::ZERO, |all, &t| all | t);
            if self.best >= self.most || taken + room(self.cluster, all, &mut self.degree) <= self.best {
                return;
            }
            self.uses.fill(0);
            left.iter().for_each(|&t| members(t).for_each(|e| self.uses[e] += 1));
            // A triangle that shares at most one edge with others can be exchanged for any of them.
            let is_free = |t: &&B| members(**t).filter(|&e| self.uses[e] == 1).count() >= 2;
            let Some(&free) = left.iter().find(is_free) else { break };
            left.retain(|&t| t & free == B::ZERO);
            taken += 1;
        }
        let used = (0..self.uses.len()).filter(|&e| self.uses[e] > 0);
        let Some(edge) = used.min_by_key(|&e| self.uses[e]).map(B::bit) else { return };
        let mut at_edge: Vec<B> = left.iter().copied().filter(|&t| t & edge != B::ZERO).collect();
        at_edge.sort_by_key(|&t| members(t).map(|e| self.uses[e]).sum::<u32>());
        for chosen in at_edge {
            self.extend(left.iter().copied().filter(|&t| t & chosen == B::ZERO).collect(), taken + 1);
        }
        left.retain(|&t| t & edge == B::ZERO);
        self.extend(left, taken);
    }
}

fn fewest_edges<B: Bits>(cluster: &Cluster, triangles: &[B]) -> usize {
    let known = quick_cover(cluster, triangles);
    let floor = cover_at_least(cluster);
    if floor >= known.count_ones() as usize {
        return known.count_ones() as usize;
    }
    hitting_set_between(cluster.edges.len(), triangles.to_vec(), floor, known).count_ones() as usize
}

/// A small cover. The edges inside the two parts of any partition of the vertices meet every
/// triangle, so this looks for partitions with many edges across.
fn quick_cover<B: Bits>(cluster: &Cluster, triangles: &[B]) -> B {
    const ATTEMPTS: usize = 20;
    let mut rng = Rng::new(1);
    let mut at: Vec<Vec<usize>> = vec![Vec::new(); cluster.vertices];
    for &(u, v) in &cluster.edges {
        at[u].push(v);
        at[v].push(u);
    }
    let mut best = B::first(cluster.edges.len());
    for _ in 0..ATTEMPTS {
        let mut side: Vec<bool> = (0..cluster.vertices).map(|_| rng.next_usize(2) == 1).collect();
        let improves = |side: &[bool], v: usize| 2 * at[v].iter().filter(|&&u| side[u] == side[v]).count() > at[v].len();
        while let Some(v) = (0..cluster.vertices).find(|&v| improves(&side, v)) {
            side[v] = !side[v];
        }
        let inside = cluster.edges.iter().enumerate().filter(|(_, &(u, v))| side[u] == side[v]);
        let mut cover = inside.fold(B::ZERO, |set, (e, _)| set | B::bit(e));
        // Some of these edges may not be needed.
        for e in members(cover) {
            let without = cover & !B::bit(e);
            if triangles.iter().all(|&t| t & without != B::ZERO) {
                cover = without;
            }
        }
        if cover.count_ones() < best.count_ones() {
            best = cover;
        }
    }
    best
}

/// Lower bound on the size of a cover, from those of the graphs with one vertex less.
fn cover_at_least(cluster: &Cluster) -> usize {
    /// The time doubles with each vertex, and so does the memory.
    const MOST_VERTICES: usize = 20;
    /// Up to here it takes well below a millisecond. Beyond, only dense graphs are worth it.
    const ALWAYS: usize = 12;
    let n = cluster.vertices;
    let is_dense = cluster.triangles.len() >= 2 * cluster.edges.len();
    if n > MOST_VERTICES || (n > ALWAYS && !is_dense) {
        return 1;
    }
    let mut adjacent = vec![0u32; n];
    for &(u, v) in &cluster.edges {
        adjacent[u] |= 1 << v;
        adjacent[v] |= 1 << u;
    }
    let mut least = vec![0u16; 1 << n];
    for set in 0u32..1 << n {
        let size = set.count_ones() as usize;
        if size < 3 {
            continue;
        }
        let smaller = members(u128::from(set)).map(|v| least[(set & !(1 << v)) as usize]);
        let (sum, most) = smaller.fold((0, 0), |(sum, most), x| (sum + usize::from(x), most.max(x)));
        least[set as usize] = if size == 3 {
            u16::from(members(u128::from(set)).all(|v| set & !adjacent[v] == 1 << v))
        } else {
            most.max(sum.div_ceil(size - 2) as u16)
        };
    }
    usize::from(least[(1 << n) - 1])
}

pub const PARAMETERS: &[Parameter] = &[
    entry(
        "triangle_packing",
        280,
        "Triangle Packing Number",
        "Matching & Cover",
        Cost::High,
        triangle_packing,
        "Most triangles of which no two share an edge.",
    ),
    entry(
        "triangle_cover",
        281,
        "Triangle Cover Number",
        "Matching & Cover",
        Cost::High,
        triangle_cover,
        "Fewest edges whose removal leaves no triangle.",
    ),
];

#[cfg(test)]
mod tests {
    use super::super::minimum::tests::{random_graphs, value};
    use super::*;

    /// Both numbers from the definitions, by going through all sets of edges.
    fn by_definition(s: &Structure) -> (f64, f64) {
        let edges: Vec<(u32, u32)> = s.cells.iter().map(|c| (c.ends[0], c.ends[1])).collect();
        let mut triangles = Vec::new();
        for a in 0..edges.len() {
            for b in a + 1..edges.len() {
                for c in b + 1..edges.len() {
                    let mut ends = [edges[a], edges[b], edges[c]].map(|(u, v)| [u, v]).concat();
                    ends.sort_unstable();
                    if ends[0] == ends[1] && ends[1] < ends[2] && ends[2] == ends[3] && ends[3] < ends[4] && ends[4] == ends[5] {
                        triangles.push(1u32 << a | 1 << b | 1 << c);
                    }
                }
            }
        }
        fn most(triangles: &[u32], used: u32) -> u32 {
            let Some((&t, rest)) = triangles.split_first() else { return 0 };
            let without = most(rest, used);
            if t & used == 0 { without.max(1 + most(rest, used | t)) } else { without }
        }
        let covers = (0u32..1 << edges.len()).filter(|set| triangles.iter().all(|t| t & set != 0));
        (f64::from(most(&triangles, 0)), f64::from(covers.map(u32::count_ones).min().unwrap()))
    }

    #[test]
    fn both_numbers_match_the_definitions() {
        let small = |s: &Structure| s.cells.len() <= 15;
        let graphs = [(5, 30), (6, 60), (7, 60), (8, 60)];
        for s in graphs.into_iter().flat_map(|(n, count)| random_graphs(n, count)).filter(small) {
            let (packing, cover) = by_definition(&s);
            assert_eq!(triangle_packing(&s, &[]), Value::Num(packing), "{s}");
            assert_eq!(triangle_cover(&s, &[]), Value::Num(cover), "{s}");
        }
    }

    #[test]
    fn complete_graphs_have_the_known_values() {
        // The packing numbers of pairs by triples are known for every n (Schönheim, Spencer), and the
        // rest of a smallest cover is a balanced complete bipartite graph (Mantel).
        for (n, packing) in [(3, 1), (4, 1), (5, 2), (6, 4), (7, 7), (8, 8), (9, 12), (10, 13), (11, 17), (12, 20)] {
            let graph = format!("K{n}");
            assert_eq!(value(&graph, triangle_packing), Value::Num(f64::from(packing)), "{graph}");
            let cover = n * (n - 1) / 2 - n * n / 4;
            assert_eq!(value(&graph, triangle_cover), Value::Num(f64::from(cover)), "{graph}");
        }
        for graph in ["C5", "K3_3", "Petersen", "P4"] {
            assert_eq!(value(graph, triangle_packing), Value::Num(0.0), "{graph}");
            assert_eq!(value(graph, triangle_cover), Value::Num(0.0), "{graph}");
        }
    }

    #[test]
    fn clusters_add_up_and_the_numbers_bound_each_other() {
        // Two copies of K5 with a common vertex, and a triangle elsewhere.
        let five = |at: [usize; 5]| (0..5).flat_map(move |i| (i + 1..5).map(move |j| (at[i], at[j])));
        let edges = five([0, 1, 2, 3, 4]).chain(five([0, 5, 6, 7, 8])).chain([(9, 10), (10, 11), (9, 11)]);
        let s = Structure::simple(12, edges);
        assert_eq!(clusters(&s).len(), 3);
        assert_eq!(triangle_packing(&s, &[]), Value::Num(5.0));
        assert_eq!(triangle_cover(&s, &[]), Value::Num(9.0));
        for s in random_graphs(11, 30) {
            let (Value::Num(packing), Value::Num(cover)) = (triangle_packing(&s, &[]), triangle_cover(&s, &[])) else {
                panic!("{s}")
            };
            assert!(packing <= cover && cover <= 3.0 * packing && 2.0 * cover <= s.cells.len() as f64, "{s}");
        }
    }
}
