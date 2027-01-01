//! Graph classes and modular decomposition: interval, distance-hereditary and line graphs, and modular-width.

use crate::graph::bits::Bits;
use crate::graph::Graph;
use std::collections::HashMap;

/// Names of the properties in this module.
pub const CLASSES_PROPERTIES: &[&str] = &[
    "modular_width",
    "is_interval",
    "is_distance_hereditary",
    "is_line_graph",
];

/// Evaluate a numeric property of this module. `None` if the name is unknown or the value undefined.
pub fn eval_classes_num<B: Bits>(g: &Graph<B>, name: &str) -> Option<f64> {
    match name {
        "modular_width" => Some(modular_width(g) as f64),
        _ => None,
    }
}

/// Evaluate a yes/no property of this module. `None` if the name is unknown.
pub fn eval_classes_bool<B: Bits>(g: &Graph<B>, name: &str) -> Option<bool> {
    match name {
        "is_interval" => Some(is_interval(g)),
        "is_distance_hereditary" => Some(is_distance_hereditary(g)),
        "is_line_graph" => Some(is_line_graph(g)),
        _ => None,
    }
}

const NONE: usize = usize::MAX;

/// Elements of a set in ascending order.
fn members<B: Bits>(mut set: B) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if set == B::ZERO {
            return None;
        }
        let v = set.trailing_zeros() as usize;
        set.clear_lowest();
        Some(v)
    })
}

/// A class of an [`OrderedPartition`]: the items at positions `start..end`.
struct Class {
    start: usize,
    end: usize,
    /// Items moved to one end by the `separate` call in progress.
    moved: usize,
}

/// Items `0..n` in a sequence of classes that only ever get split.
struct OrderedPartition {
    order: Vec<usize>,
    pos: Vec<usize>,
    class_of: Vec<usize>,
    classes: Vec<Class>,
    touched: Vec<usize>,
}

impl OrderedPartition {
    fn new(n: usize) -> Self {
        OrderedPartition {
            order: (0..n).collect(),
            pos: (0..n).collect(),
            class_of: vec![0; n],
            classes: vec![Class { start: 0, end: n, moved: 0 }],
            touched: Vec::new(),
        }
    }

    /// Split each class into the given items and the others, with the given items in front or
    /// behind. Takes time proportional to the number of items given.
    fn separate(&mut self, items: impl Iterator<Item = usize>, in_front: bool) {
        for x in items {
            let c = self.class_of[x];
            let class = &mut self.classes[c];
            let to = if in_front { class.start + class.moved } else { class.end - 1 - class.moved };
            if class.moved == 0 {
                self.touched.push(c);
            }
            class.moved += 1;
            let (from, other) = (self.pos[x], self.order[to]);
            self.order.swap(from, to);
            self.pos[x] = to;
            self.pos[other] = from;
        }
        while let Some(c) = self.touched.pop() {
            let new = self.classes.len();
            let class = &mut self.classes[c];
            let moved = std::mem::take(&mut class.moved);
            if moved == class.end - class.start {
                continue;
            }
            let (start, end) = if in_front {
                class.start += moved;
                (class.start - moved, class.start)
            } else {
                class.end -= moved;
                (class.end, class.end + moved)
            };
            self.classes.push(Class { start, end, moved: 0 });
            for &x in &self.order[start..end] {
                self.class_of[x] = new;
            }
        }
    }
}

/// Maximal cliques of a chordal graph, joined into a forest of clique trees.
struct CliqueForest {
    /// Position of each vertex in a lexicographic breadth-first search.
    pos: Vec<usize>,
    /// The clique each vertex was added to when the search reached it.
    home: Vec<usize>,
    /// First and last vertex added to each clique. A clique is its last vertex with the neighbors
    /// searched before that; it meets its parent in the neighbors searched before its first.
    first: Vec<usize>,
    last: Vec<usize>,
    parent: Vec<usize>,
}

impl CliqueForest {
    /// `None` if the graph is not chordal.
    fn new<B: Bits>(g: &Graph<B>) -> Option<Self> {
        let n = g.n();
        let mut search = OrderedPartition::new(n);
        let mut home = vec![NONE; n];
        let (mut first, mut last, mut parent) = (Vec::new(), Vec::new(), Vec::new());
        let mut size: Vec<usize> = Vec::new();
        let mut seen = B::ZERO;
        for i in 0..n {
            let v = search.order[i];
            search.classes[search.class_of[v]].start += 1;
            let before = g.row(v) & seen;
            seen |= B::bit(v);
            search.separate(members(g.row(v) & !seen), true);

            let near = members(before).max_by_key(|&u| search.pos[u]);
            if near.is_some_and(|u| before & !(g.row(u) | B::bit(u)) != B::ZERO) {
                return None;
            }
            let near_home = near.map_or(NONE, |u| home[u]);
            // `before` lies inside the clique of `near`, so equal sizes mean equal sets.
            let count = before.count_ones() as usize;
            if near.is_some() && size[near_home] == count {
                home[v] = near_home;
                last[near_home] = v;
                size[near_home] += 1;
            } else {
                home[v] = first.len();
                first.push(v);
                last.push(v);
                parent.push(near_home);
                size.push(count + 1);
            }
        }
        Some(CliqueForest { pos: search.pos, home, first, last, parent })
    }

    /// Replace the contents of `out` by the cliques that contain `x`.
    fn containing<B: Bits>(&self, g: &Graph<B>, x: usize, out: &mut Vec<usize>) {
        out.clear();
        let later = members(g.row(x)).filter(|&v| self.pos[v] > self.pos[x]);
        let tops = std::iter::once(x).chain(later).filter(|&v| self.last[self.home[v]] == v);
        out.extend(tops.map(|v| self.home[v]));
    }
}

/// Interval graphs are the chordal graphs whose maximal cliques can be ordered so that those
/// containing any one vertex are consecutive. Finds the order by partition refinement (Habib,
/// McConnell, Paul and Viennot 2000), then checks it, in about `n + m` steps.
fn is_interval<B: Bits>(g: &Graph<B>) -> bool {
    let Some(forest) = CliqueForest::new(g) else {
        return false;
    };
    let k = forest.first.len();
    // Children of each clique as linked lists.
    let (mut child, mut sibling) = (vec![NONE; k], vec![NONE; k]);
    for c in 0..k {
        let p = forest.parent[c];
        if p != NONE {
            sibling[c] = child[p];
            child[p] = c;
        }
    }

    let mut line = OrderedPartition::new(k);
    // Whether the tree edge from a clique to its parent has been used.
    let mut cut: Vec<bool> = forest.parent.iter().map(|&p| p == NONE).collect();
    let mut queued = B::ZERO;
    let mut pivots: Vec<usize> = Vec::new();
    // The cliques in hand, also as marks: `mark[c] == round`.
    let mut hand = Vec::new();
    let mut mark = vec![0usize; k];
    let mut round = 0;
    // Cliques from this one on have a class of their own.
    let mut latest = k;
    loop {
        if let Some(x) = pivots.pop() {
            // The cliques of `x` must be consecutive, so pull those in the outermost classes
            // toward each other.
            forest.containing(g, x, &mut hand);
            let classes = || hand.iter().map(|&c| line.class_of[c]);
            let a = classes().min_by_key(|&c| line.classes[c].start).unwrap();
            let b = classes().max_by_key(|&c| line.classes[c].start).unwrap();
            for (class, in_front) in [(a, false), (b, true)] {
                let inside: Vec<usize> =
                    hand.iter().copied().filter(|&c| line.class_of[c] == class).collect();
                line.separate(inside.into_iter(), in_front);
            }
        } else {
            // Nothing is forced: the clique found last can go at the end of its class.
            let alone = |c: usize| {
                let class = &line.classes[line.class_of[c]];
                class.end - class.start == 1
            };
            while latest > 0 && alone(latest - 1) {
                latest -= 1;
            }
            if latest == 0 {
                break;
            }
            line.separate(std::iter::once(latest - 1), false);
            hand.clear();
            hand.push(latest - 1);
        }

        // Vertices shared by a clique in hand and a tree neighbor outside are the next pivots.
        round += 1;
        hand.iter().for_each(|&c| mark[c] = round);
        let mut follow_edge = |c: usize, neighbor: usize| {
            if cut[c] || mark[neighbor] == round {
                return;
            }
            cut[c] = true;
            let f = forest.first[c];
            for x in members(g.row(f) & !queued).filter(|&x| forest.pos[x] < forest.pos[f]) {
                queued |= B::bit(x);
                pivots.push(x);
            }
        };
        for &c in &hand {
            follow_edge(c, forest.parent[c]);
            let mut d = child[c];
            while d != NONE {
                follow_edge(d, d);
                d = sibling[d];
            }
        }
    }

    (0..g.n()).all(|x| {
        forest.containing(g, x, &mut hand);
        let places = || hand.iter().map(|&c| line.pos[c]);
        places().max().unwrap() - places().min().unwrap() + 1 == hand.len()
    })
}

/// 64 well-mixed bits per vertex (SplitMix64).
fn vertex_hashes(n: usize, seed: u64) -> Vec<u64> {
    (0..n as u64)
        .map(|v| {
            let mut z = ((seed << 32) + v + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        })
        .collect()
}

/// Delete one of two twins (vertices with the same neighbors apart from each other) for as long as
/// there are any, and with `pendants` also vertices of degree at most one. Returns what is left.
fn prune<B: Bits>(g: &Graph<B>, pendants: bool) -> B {
    // Every match of hashes is checked, so a collision costs a fresh start, not a wrong answer.
    (0..).find_map(|seed| try_prune(g, pendants, &vertex_hashes(g.n(), seed))).unwrap()
}

/// [`prune`] with twins found by hashing neighborhoods. `None` if two different ones collide.
fn try_prune<B: Bits>(g: &Graph<B>, pendants: bool, hash: &[u64]) -> Option<B> {
    let n = g.n();
    let mut alive = B::first(n);
    let mut degree = g.degrees();
    // XOR of the hashes of the neighbors; with the vertex's own hash, of its closed neighborhood.
    let mut open: Vec<u64> =
        g.rows().iter().map(|&row| members(row).fold(0, |h, u| h ^ hash[u])).collect();
    // Vertices to look at. All others are filed under both of their hashes.
    let mut todo: Vec<usize> = (0..n).collect();
    let mut waiting = vec![true; n];
    let mut filed: HashMap<u64, usize> = HashMap::with_capacity(2 * n);
    while let Some(v) = todo.pop() {
        let keys = [open[v], open[v] ^ hash[v]];
        if !(pendants && degree[v] <= 1) {
            let Some(&twin) = keys.iter().find_map(|key| filed.get(key)) else {
                keys.iter().for_each(|&key| {
                    filed.insert(key, v);
                });
                waiting[v] = false;
                continue;
            };
            let mut differ = g.row(v);
            differ ^= g.row(twin);
            if differ & alive & !(B::bit(v) | B::bit(twin)) != B::ZERO {
                return None;
            }
        }
        alive &= !B::bit(v);
        for u in members(g.row(v) & alive) {
            if !waiting[u] {
                filed.remove(&open[u]);
                filed.remove(&(open[u] ^ hash[u]));
                waiting[u] = true;
                todo.push(u);
            }
            open[u] ^= hash[v];
            degree[u] -= 1;
        }
    }
    Some(alive)
}

/// Distance-hereditary graphs are those that deleting twins and vertices of degree at most one,
/// in any order, takes down to nothing (Bandelt and Mulder 1986).
fn is_distance_hereditary<B: Bits>(g: &Graph<B>) -> bool {
    prune(g, true) == B::ZERO
}

/// A partition of the edges into cliques, at most two at each vertex, grown from one clique.
struct KrauszPartition<'a, B: Bits> {
    rows: &'a [B],
    cells: Vec<B>,
    /// The first cell found at each vertex. The second is then the vertex and its other neighbors.
    first: Vec<usize>,
    /// Whether the second cell is in `cells` too, or holds no edge.
    complete: Vec<bool>,
}

impl<B: Bits> KrauszPartition<'_, B> {
    fn second(&self, v: usize) -> B {
        (self.rows[v] & !self.cells[self.first[v]]) | B::bit(v)
    }

    /// Add a cell and everything it forces, which is its whole component. `false` on a
    /// contradiction.
    fn grow(&mut self, mut cell: B) -> bool {
        let mut pending = Vec::new();
        loop {
            let id = self.cells.len();
            self.cells.push(cell);
            for v in members(cell) {
                if cell & !(self.rows[v] | B::bit(v)) != B::ZERO {
                    return false;
                }
                if self.first[v] == NONE {
                    self.first[v] = id;
                    self.complete[v] = self.second(v) == B::bit(v);
                    if !self.complete[v] {
                        pending.push(v);
                    }
                } else if self.second(v) == cell {
                    self.complete[v] = true;
                } else {
                    return false;
                }
            }
            loop {
                let Some(v) = pending.pop() else {
                    return true;
                };
                if !self.complete[v] {
                    cell = self.second(v);
                    break;
                }
            }
        }
    }

    /// Undo a failed [`grow`](Self::grow) that started with `len` cells.
    fn shrink(&mut self, len: usize) {
        for cell in self.cells.drain(len..) {
            for v in members(cell) {
                self.first[v] = NONE;
            }
        }
    }
}

/// Line graphs are the graphs with a Krausz partition; its cells are the vertices of the root
/// graph. Fixing the cell of one edge forces all others, and at most two cells are possible, so
/// this needs no special treatment of small roots such as the triangle.
fn is_line_graph<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    let mut partition = KrauszPartition {
        rows: g.rows(),
        cells: Vec::new(),
        first: vec![NONE; n],
        complete: vec![false; n],
    };
    for x in 0..n {
        let row = g.row(x);
        if row == B::ZERO || partition.first[x] != NONE {
            continue;
        }
        let y = row.trailing_zeros() as usize;
        // For root edges x = ab and y = ac, the common neighbors are the other edges at a, and
        // possibly bc, which meets none of those.
        let edge = B::bit(x) | B::bit(y);
        let common = row & g.row(y);
        let mut lone = members(common).filter(|&z| g.row(z) & common == B::ZERO);
        let (one, two) = (lone.next(), lone.next());
        let without = |z: usize| edge | (common & !B::bit(z));
        let (cell, other) = match (one, two) {
            (None, _) => (edge | common, None),
            (Some(z), None) if common == B::bit(z) => (edge | common, Some(edge)),
            (Some(z), two) => (without(z), two.map(without)),
        };
        let len = partition.cells.len();
        if !partition.grow(cell) {
            partition.shrink(len);
            if !other.is_some_and(|cell| partition.grow(cell)) {
                return false;
            }
        }
    }
    true
}

/// The part of `set` connected to its smallest vertex, in the graph or in its complement.
fn component<B: Bits>(rows: &[B], set: B, complement: bool) -> B {
    let mut rest = set.without_lowest();
    let mut frontier = B::bit(set.trailing_zeros() as usize);
    while frontier != B::ZERO && rest != B::ZERO {
        let row = rows[frontier.trailing_zeros() as usize];
        frontier.clear_lowest();
        let new = rest & if complement { !row } else { row };
        rest &= !new;
        frontier |= new;
    }
    set & !rest
}

/// Largest number of children of a prime node in the modular decomposition, 0 if there is none.
fn modular_width<B: Bits>(g: &Graph<B>) -> usize {
    let rows = g.rows();
    let mut width = 0;
    // Twins share a child of every prime node, so dropping one keeps the width. It also takes
    // cographs, whose decomposition can be as deep as `n`, down to one vertex.
    let mut todo = vec![prune(g, false)];
    while let Some(set) = todo.pop() {
        // A prime node has at least four children, and no more than there are vertices.
        if set.count_ones() as usize <= width.max(3) {
            continue;
        }
        let part = [false, true]
            .into_iter()
            .map(|complement| component(rows, set, complement))
            .find(|&part| part != set);
        if let Some(part) = part {
            todo.push(part);
            todo.push(set & !part);
        } else {
            width = width.max(split_prime(rows, set, &mut todo));
        }
    }
    width
}

/// Number of maximal proper modules of the graph induced by `set`, where it and its complement
/// are connected. Those that may contain further prime nodes are added to `todo`.
fn split_prime<B: Bits>(rows: &[B], set: B, todo: &mut Vec<B>) -> usize {
    let v = set.trailing_zeros() as usize;
    // First the maximal modules avoiding `v`: `heads` gets the smallest vertex of each, `modules`
    // those with more than one. `jobs` holds classes with the vertices that may still split them.
    let mut heads = B::ZERO;
    let mut modules = Vec::new();
    let mut jobs = vec![(set.without_lowest(), B::bit(v))];
    while let Some((class, mut splitters)) = jobs.pop() {
        let head = B::bit(class.trailing_zeros() as usize);
        if class == head {
            heads |= head;
            continue;
        }
        let split = loop {
            if splitters == B::ZERO {
                break None;
            }
            let adjacent = class & rows[splitters.trailing_zeros() as usize];
            splitters.clear_lowest();
            if adjacent != B::ZERO && adjacent != class {
                break Some((adjacent, class & !adjacent));
            }
        };
        let Some((a, b)) = split else {
            heads |= head;
            modules.push(class);
            continue;
        };
        // Smaller part last, so it is taken first and `jobs` stays logarithmic in length.
        let (large, small) = if a.count_ones() > b.count_ones() { (a, b) } else { (b, a) };
        jobs.push((large, splitters | small));
        jobs.push((small, splitters | large));
    }

    // They are the modules sought, except that some of them unite with `v`. A module containing
    // `v` and `x` contains every `y` that tells them apart; say that `x` forces `y`. The heads
    // outside the module of `v` are those that force everything. One of them is the last start of
    // a search along this relation, and the others are those that lead to it.
    let mut unseen = heads;
    let mut outside = B::ZERO;
    while unseen != B::ZERO {
        let mut frontier = B::bit(unseen.trailing_zeros() as usize);
        outside = frontier;
        unseen.clear_lowest();
        while frontier != B::ZERO {
            let mut forced = rows[frontier.trailing_zeros() as usize];
            frontier.clear_lowest();
            forced ^= rows[v];
            forced &= unseen;
            unseen &= !forced;
            frontier |= forced;
        }
    }
    let mut frontier = outside;
    while frontier != B::ZERO {
        let y = frontier.trailing_zeros() as usize;
        frontier.clear_lowest();
        let forcing = if rows[v].has(y) { !rows[y] } else { rows[y] } & heads & !outside;
        outside |= forcing;
        frontier |= forcing;
    }

    let mut around_v = set & !outside;
    for module in modules {
        if outside.has(module.trailing_zeros() as usize) {
            around_v &= !module;
            todo.push(module);
        }
    }
    todo.push(around_v);
    outside.count_ones() as usize + 1
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::bits::Wide;
    use crate::graph::builders::Rng;
    use crate::graph::BitGraph;

    fn graph<B: Bits>(n: usize, edges: impl IntoIterator<Item = (usize, usize)>) -> Graph<B> {
        let mut g = Graph::empty(n);
        for (u, v) in edges {
            g.add_edge(u, v);
        }
        g
    }

    fn path<B: Bits>(n: usize) -> Graph<B> {
        graph(n, (1..n).map(|v| (v - 1, v)))
    }

    fn cycle(n: usize) -> BitGraph {
        graph(n, (0..n).map(|v| (v, (v + 1) % n)))
    }

    fn complete(n: usize) -> BitGraph {
        graph(n, (0..n).flat_map(|v| (0..v).map(move |u| (u, v))))
    }

    /// Values in the order interval, distance-hereditary, line graph, modular-width.
    fn values<B: Bits>(g: &Graph<B>) -> (bool, bool, bool, usize) {
        (is_interval(g), is_distance_hereditary(g), is_line_graph(g), modular_width(g))
    }

    fn random(n: usize, percent: usize, rng: &mut Rng) -> BitGraph {
        let mut g = BitGraph::empty(n);
        for v in 0..n {
            for u in 0..v {
                if rng.next_usize(100) < percent {
                    g.add_edge(u, v);
                }
            }
        }
        g
    }

    /// The same graph with its vertices shuffled into `0..n`, for `n >= g.n()`.
    fn relabel<A: Bits, B: Bits>(g: &Graph<A>, n: usize, rng: &mut Rng) -> Graph<B> {
        let mut names: Vec<usize> = (0..n).collect();
        for i in (1..n).rev() {
            names.swap(i, rng.next_usize(i + 1));
        }
        graph(n, g.edge_list().into_iter().map(|(u, v)| (names[u], names[v])))
    }

    /// Sweep a line from left to right: `v` can start once every vertex that started before and
    /// is not its neighbor has met all of its own neighbors, so that its interval can end.
    fn interval_by_sweeping(g: &BitGraph) -> bool {
        let n = g.n();
        let mut reached = vec![false; 1 << n];
        reached[0] = true;
        for started in 0..1usize << n {
            if !reached[started] {
                continue;
            }
            let s = started as u128;
            for v in members(u128::first(n) & !s) {
                if members(s & !g.row(v)).all(|u| g.row(u) & !s == 0) {
                    reached[started | 1 << v] = true;
                }
            }
        }
        reached[(1 << n) - 1]
    }

    /// Distances from `s` inside `set`.
    fn distances(g: &BitGraph, set: u128, s: usize) -> Vec<usize> {
        let mut dist = vec![NONE; g.n()];
        let mut queue = vec![s];
        dist[s] = 0;
        let mut head = 0;
        while head < queue.len() {
            let u = queue[head];
            head += 1;
            for v in members(g.row(u) & set) {
                if dist[v] == NONE {
                    dist[v] = dist[u] + 1;
                    queue.push(v);
                }
            }
        }
        dist
    }

    /// Distances in every induced subgraph are infinite or those of the graph.
    fn distance_hereditary_by_subgraphs(g: &BitGraph) -> bool {
        let n = g.n();
        let full: Vec<_> = (0..n).map(|s| distances(g, u128::first(n), s)).collect();
        (0..1u128 << n).all(|set| {
            members(set).all(|s| {
                let dist = distances(g, set, s);
                (0..n).all(|v| dist[v] == NONE || dist[v] == full[s][v])
            })
        })
    }

    /// Name every vertex by a pair of root vertices, taking unused root vertices in order.
    fn line_graph_by_naming(g: &BitGraph, names: &mut Vec<(usize, usize)>, used: usize) -> bool {
        let v = names.len();
        if v == g.n() {
            return true;
        }
        for b in 1..used + 2 {
            for a in 0..b {
                if b > used && a > used || b == used + 1 && a < used {
                    continue;
                }
                let fits = names.iter().enumerate().all(|(u, &(c, d))| {
                    let meet = a == c || a == d || b == c || b == d;
                    (a, b) != (c, d) && meet == g.has_edge(u, v)
                });
                if fits {
                    names.push((a, b));
                    if line_graph_by_naming(g, names, used.max(b + 1)) {
                        return true;
                    }
                    names.pop();
                }
            }
        }
        false
    }

    /// Decomposition from the list of all modules.
    fn modular_width_by_modules(g: &BitGraph) -> usize {
        let n = g.n();
        let is_module = |m: u128| {
            (0..n).all(|v| m.has(v) || g.row(v) & m == 0 || g.row(v) & m == m)
        };
        let modules: Vec<u128> = (1..1u128 << n).filter(|&m| is_module(m)).collect();
        let overlap = |a: u128, b: u128| a & b != 0 && a & !b != 0 && b & !a != 0;
        let strong: Vec<u128> =
            modules.iter().copied().filter(|&a| !modules.iter().any(|&b| overlap(a, b))).collect();
        let mut width = 0;
        for &node in &strong {
            let below: Vec<u128> =
                strong.iter().copied().filter(|&a| a != node && a & !node == 0).collect();
            let children: Vec<u128> = below
                .iter()
                .copied()
                .filter(|&a| !below.iter().any(|&b| a != b && a & !b == 0))
                .collect();
            // Any two children of a parallel or series node form a module; of a prime node, none.
            if children.len() > 2 && !is_module(children[0] | children[1]) {
                width = width.max(children.len());
            }
        }
        width
    }

    fn by_definition(g: &BitGraph) -> (bool, bool, bool, usize) {
        (
            interval_by_sweeping(g),
            distance_hereditary_by_subgraphs(g),
            line_graph_by_naming(g, &mut Vec::new(), 0),
            modular_width_by_modules(g),
        )
    }

    #[test]
    fn known_graphs() {
        for n in 0..4 {
            assert_eq!(values(&complete(n)), (true, true, true, 0));
        }
        assert_eq!(values(&BitGraph::empty(9)), (true, true, true, 0));
        // K6 is the line graph of a star; complete graphs are cographs.
        assert_eq!(values(&complete(6)), (true, true, true, 0));
        assert_eq!(values(&path::<u128>(9)), (true, true, true, 9));
        // C4 joins two pairs of twins. Longer cycles are prime and not distance-hereditary.
        assert_eq!(values(&cycle(4)), (false, true, true, 0));
        assert_eq!(values(&cycle(8)), (false, false, true, 8));
        let claw = graph::<u128>(4, [(0, 1), (0, 2), (0, 3)]);
        assert_eq!(values(&claw), (true, true, false, 0));
        // Subdivided claw: the smallest tree that is not an interval graph.
        let spider = graph::<u128>(7, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6)]);
        assert_eq!(values(&spider), (false, true, false, 7));
        // K4 minus an edge is the line graph of a triangle with a pendant edge; K5 minus an edge
        // is one of Beineke's forbidden graphs; the octahedron is the line graph of K4.
        let mut g = complete(4);
        g.remove_edge(0, 1);
        assert!(is_line_graph(&g));
        g = complete(5);
        g.remove_edge(0, 1);
        assert!(!is_line_graph(&g));
        g = complete(6);
        (0..3).for_each(|i| assert!(g.remove_edge(i, i + 3)));
        assert_eq!(values(&g), (false, true, true, 0));
        // Wheel with five spokes: a series node above a prime C5, and forbidden by Beineke.
        let mut wheel = graph::<u128>(6, cycle(5).edge_list());
        (0..5).for_each(|v| assert!(wheel.add_edge(v, 5)));
        assert_eq!(values(&wheel), (false, false, false, 5));
    }

    #[test]
    fn matches_the_definitions_on_small_graphs() {
        let mut rng = Rng::new(0x9e37_79b9_7f4a_7c15);
        for i in 0..400 {
            let n = i % 8;
            let percent = 15 + rng.next_usize(75);
            let g = random(n, percent, &mut rng);
            let expected = by_definition(&g);
            assert_eq!(values(&g), expected, "{:?}", g.edge_list());
            // Isolated vertices change none of the four; here they fill up a wider row.
            let wide: Graph<Wide<4>> = relabel(&g, 150, &mut rng);
            assert_eq!(values(&wide), expected, "wide {:?}", g.edge_list());
        }
    }

    #[test]
    fn accepts_generated_members() {
        let mut rng = Rng::new(77);
        for round in 0..60 {
            let n = 4 + rng.next_usize(60);

            let longest = 1 + rng.next_usize(2 * n);
            let spans: Vec<(usize, usize)> = (0..n)
                .map(|_| {
                    let start = rng.next_usize(2 * n);
                    (start, start + rng.next_usize(longest))
                })
                .collect();
            let mut g = BitGraph::empty(n);
            for v in 0..n {
                for u in 0..v {
                    if spans[u].0 <= spans[v].1 && spans[v].0 <= spans[u].1 {
                        g.add_edge(u, v);
                    }
                }
            }
            assert!(is_interval(&g), "round {round}: {spans:?}");

            // Grow by pendant vertices and by false and true twins.
            let mut g = BitGraph::empty(n);
            for v in 1..n {
                let u = rng.next_usize(v);
                let kind = rng.next_usize(3);
                if kind != 0 {
                    members(g.row(u)).for_each(|w| {
                        g.add_edge(v, w);
                    });
                }
                if kind != 1 {
                    g.add_edge(u, v);
                }
            }
            let g: BitGraph = relabel(&g, n, &mut rng);
            assert!(is_distance_hereditary(&g), "round {round}: {:?}", g.edge_list());

            let (order, percent) = (5 + rng.next_usize(8), 10 + rng.next_usize(90));
            let root = random(order, percent, &mut rng).edge_list();
            let mut g = BitGraph::empty(root.len());
            for (v, &(a, b)) in root.iter().enumerate() {
                for (u, &(c, d)) in root[..v].iter().enumerate() {
                    if a == c || a == d || b == c || b == d {
                        g.add_edge(u, v);
                    }
                }
            }
            let g: BitGraph = relabel(&g, root.len(), &mut rng);
            assert!(is_line_graph(&g), "round {round}: {root:?}");
        }
    }

    /// Every vertex of a prime graph replaced by a smaller prime graph, repeatedly.
    #[test]
    fn modular_width_finds_the_widest_level() {
        let mut rng = Rng::new(5);
        let shapes = [cycle(5), path(4), cycle(7), path(6)];
        for (outer, inner) in [(0, 1), (1, 2), (2, 3), (3, 2), (1, 1)] {
            let (a, b) = (&shapes[outer], &shapes[inner]);
            let k = b.n();
            let mut g = BitGraph::empty(a.n() * k);
            for v in 0..g.n() {
                for u in 0..v {
                    let same = u / k == v / k;
                    if if same { b.has_edge(u % k, v % k) } else { a.has_edge(u / k, v / k) } {
                        g.add_edge(u, v);
                    }
                }
            }
            for _ in 0..10 {
                let g: BitGraph = relabel(&g, g.n(), &mut rng);
                assert_eq!(modular_width(&g), a.n().max(k));
            }
        }
    }

    #[test]
    fn hash_collisions_are_noticed() {
        // With equal hashes, every two vertices of the same degree parity look like twins.
        assert_eq!(try_prune(&path::<u128>(6), false, &[1; 6]), None);
        assert_eq!(try_prune(&path::<u128>(6), false, &vertex_hashes(6, 0)), Some(0b11_1111));
    }

    /// Browsers give WebAssembly little stack, so nothing may recurse as deep as the graph.
    #[test]
    fn long_paths_and_deep_decompositions_fit_a_small_stack() {
        let run = || {
            let n = 3000;
            assert_eq!(values(&path::<Wide<64>>(n)), (true, true, true, n));
            // Threshold graph: its decomposition is a chain of `n - 1` nodes.
            let threshold = (1..600).step_by(2).flat_map(|v| (0..v).map(move |u| (u, v)));
            assert_eq!(values(&graph::<Wide<16>>(600, threshold)), (true, true, false, 0));
        };
        std::thread::Builder::new().stack_size(512 * 1024).spawn(run).unwrap().join().unwrap();
    }
}
