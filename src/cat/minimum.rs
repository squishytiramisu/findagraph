//! Smallest sets with a monotone property, and the games and packings built on such sets.
//!
//! Let `P` be a property of subsets of a finite ground set `E` that is kept when elements are
//! added, and that `E` itself has. Then `S` has `P` exactly if `S` meets `E \ M` for every maximal
//! set `M` without `P`:
//!
//! - If `S` misses `E \ M`, then `S` lies inside `M`, and since `M` fails, so does `S`.
//! - If `S` fails, it extends to a maximal failing set `M`, and `S` misses `E \ M`.
//!
//! So a smallest set with `P` is a smallest set that hits all those complements, its *obstacles*.
//! There can be exponentially many, but few of them matter. [`smallest`] finds them only when
//! needed: it searches for a set that hits the obstacles known so far, tests it, and if the test
//! fails it grows the set to a maximal failing one, whose complement is an obstacle that no earlier
//! one implies. This is what makes one solver enough for forts (zero forcing), nonplanar subgraphs
//! (skewness), pairs of vertices to tell apart (metric dimension) and complements of convex sets
//! (hull number). A parameter supplies only its test; if the test is a closure operator, the closure
//! gets the search to a maximal failing set faster.

use super::parameter::{Arg, Cost, Parameter, Value};
use super::relax::heaviest_independent;
use super::structure::{Kind, Structure};
use crate::graph::bits::{Bits, MAX_CAPACITY};
use crate::graph::builders::Rng;
use crate::graph::Graph;
use std::collections::HashSet;

/// Most memory in bytes that a table may take.
const MAX_TABLE: usize = 1 << 30;

/// [`with_row_type!`](crate::with_row_type) with fewer widths, because each one compiles every
/// solver of this module again.
macro_rules! with_set_type {
    ($n:expr, $B:ident => $body:expr) => {{
        use $crate::graph::bits::Wide;
        match $n {
            0..=128 => { type $B = u128; $body }
            129..=512 => { type $B = Wide<8>; $body }
            513..=4096 => { type $B = Wide<64>; $body }
            n => { assert!(n <= $crate::graph::bits::MAX_CAPACITY); type $B = Wide<256>; $body }
        }
    }};
}
pub(super) use with_set_type;

pub(super) fn members<B: Bits>(mut set: B) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        (set != B::ZERO).then(|| {
            let v = set.trailing_zeros() as usize;
            set.clear_lowest();
            v
        })
    })
}

/// Classes of elements that every permutation may mix without changing the property. A search
/// then needs to look only at sets that take the first few elements of each class.
struct Twins {
    before: Vec<usize>,
    after: Vec<usize>,
}

const NONE: usize = usize::MAX;

impl Twins {
    fn none(n: usize) -> Self {
        Twins { before: vec![NONE; n], after: vec![NONE; n] }
    }

    /// Vertices with the same neighbors, apart from each other. Swapping two of them is an
    /// automorphism, so every property of vertex sets that comes from the graph alone allows it.
    fn of<B: Bits>(adj: &[B]) -> Self {
        let mut out = Self::none(adj.len());
        for v in 0..adj.len() {
            let alike = |&u: &usize| adj[u] & !B::bit(v) == adj[v] & !B::bit(u);
            if let Some(u) = (0..v).rev().find(alike) {
                out.before[v] = u;
                out.after[u] = v;
            }
        }
        out
    }

    /// If a solution may miss only one member of each class, then it can be the last one. These sets
    /// say so.
    fn all_but_last<B: Bits>(&self) -> Vec<B> {
        (0..self.after.len()).filter(|&v| self.after[v] != NONE).map(B::bit).collect()
    }

    /// Add `v` and everything reached from it by `step`.
    fn close<B: Bits>(step: &[usize], set: &mut B, mut v: usize) {
        while v != NONE && !set.has(v) {
            *set |= B::bit(v);
            v = step[v];
        }
    }
}

/// What a partial solution leads to.
enum Outcome {
    Dead,
    Solved,
    /// Every solution has one of these elements.
    Branch(Vec<usize>),
}

struct Solver<'a, B> {
    n: usize,
    obstacles: Vec<B>,
    /// Number of obstacles that contain each element.
    weight: Vec<u32>,
    twins: Twins,
    fail: &'a mut dyn FnMut(B) -> Option<B>,
    /// Reused by [`Solver::settle`].
    open: Vec<B>,
    count: Vec<u32>,
}

impl<B: Bits> Solver<'_, B> {
    fn add_obstacle(&mut self, set: B) {
        members(set).for_each(|v| self.weight[v] += 1);
        self.obstacles.push(set);
    }

    /// Grow a failing set until it is maximal. Elements already in many obstacles come first, to
    /// keep the new obstacle apart from the others, which makes the packing bound strong. Excluded
    /// ones come last, to leave few ways to hit it.
    fn maximal(&mut self, mut set: B, excluded: B) -> B {
        let mut order: Vec<usize> = (0..self.n).filter(|&v| !set.has(v)).collect();
        order.sort_by_key(|&v| (excluded.has(v), std::cmp::Reverse(self.weight[v])));
        for v in order {
            if !set.has(v) {
                if let Some(larger) = (self.fail)(set | B::bit(v)) {
                    set = larger;
                }
            }
        }
        set
    }

    /// Draw all easy conclusions about solutions of size at most `k` between `chosen` and the
    /// complement of `excluded`.
    fn settle(&mut self, k: usize, chosen: &mut B, excluded: &mut B) -> Outcome {
        loop {
            self.open.clear();
            let mut forced = false;
            for &set in &self.obstacles {
                if set & *chosen != B::ZERO {
                    continue;
                }
                let left = set & !*excluded;
                if left == B::ZERO {
                    return Outcome::Dead;
                }
                if left.without_lowest() == B::ZERO {
                    Twins::close(&self.twins.before, chosen, left.trailing_zeros() as usize);
                    forced = true;
                } else {
                    self.open.push(left);
                }
            }
            let size = chosen.count_ones() as usize;
            if size > k {
                return Outcome::Dead;
            }
            if forced {
                continue;
            }
            let room = k - size;
            if self.open.is_empty() {
                let Some(mut failing) = (self.fail)(*chosen) else { return Outcome::Solved };
                // One obstacle would do, but several disjoint ones say more about the size.
                loop {
                    let obstacle = B::first(self.n) & !self.maximal(failing, *excluded);
                    self.add_obstacle(obstacle);
                    match (self.fail)(failing | obstacle) {
                        Some(larger) => failing = larger,
                        None => break,
                    }
                }
                continue;
            }
            // Disjoint obstacles need an element each.
            self.open.sort_unstable_by_key(|s| s.count_ones());
            let mut packed = B::ZERO;
            let mut packing = 0;
            for &set in &self.open {
                if set & packed == B::ZERO {
                    packed |= set;
                    packing += 1;
                }
            }
            if packing > room {
                return Outcome::Dead;
            }
            if packing == room {
                // Then every further element lies in one of them.
                let useless = B::first(self.n) & !packed & !*chosen & !*excluded;
                if useless != B::ZERO {
                    members(useless).for_each(|v| Twins::close(&self.twins.after, excluded, v));
                    continue;
                }
            }
            // The best `room` elements must hit enough of them.
            self.count.clear();
            self.count.resize(self.n, 0);
            for &set in &self.open {
                members(set).for_each(|v| self.count[v] += 1);
            }
            let mut best = self.count.clone();
            best.sort_unstable_by(|a, b| b.cmp(a));
            if best.iter().take(room).map(|&c| c as usize).sum::<usize>() < self.open.len() {
                return Outcome::Dead;
            }
            let fewest = self.open[0].count_ones();
            let score = |s: &B| members(*s).map(|v| self.count[v]).sum::<u32>();
            let set = self.open.iter().take_while(|s| s.count_ones() == fewest).max_by_key(|s| score(s));
            let mut branch: Vec<usize> = set.map_or(Vec::new(), |&s| members(s).collect());
            branch.sort_by_key(|&v| self.count[v]);
            return Outcome::Branch(branch);
        }
    }

    /// A set of at most `k` elements with the property, or `None` if there is none.
    fn within(&mut self, k: usize) -> Option<B> {
        /// The elements in `todo` are tried from the back; those already tried are excluded.
        struct Level<B> {
            chosen: B,
            excluded: B,
            todo: Vec<usize>,
        }
        let mut stack: Vec<Level<B>> = Vec::new();
        let (mut chosen, mut excluded) = (B::ZERO, B::ZERO);
        loop {
            match self.settle(k, &mut chosen, &mut excluded) {
                Outcome::Solved => return Some(chosen),
                Outcome::Branch(todo) => stack.push(Level { chosen, excluded, todo }),
                Outcome::Dead => {}
            }
            loop {
                let level = stack.last_mut()?;
                let Some(v) = level.todo.pop() else {
                    stack.pop();
                    continue;
                };
                if level.excluded.has(v) {
                    continue;
                }
                (chosen, excluded) = (level.chosen, level.excluded);
                Twins::close(&self.twins.before, &mut chosen, v);
                Twins::close(&self.twins.after, &mut level.excluded, v);
                break;
            }
        }
    }

    /// A set with the property from which nothing can be removed.
    fn minimal(&mut self, order: &[usize]) -> B {
        let mut set = B::first(self.n);
        for &v in order {
            let smaller = set & !B::bit(v);
            if (self.fail)(smaller).is_none() {
                set = smaller;
            }
        }
        set
    }
}

/// A smallest subset of `0..n` with a monotone property that the whole set has.
///
/// `fail(S)` is `None` if `S` has the property, and otherwise any set without it that contains
/// `S`, the larger the better. `obstacles` are sets known to meet every solution, and `floor` is a
/// known lower bound on the size. `known` is a solution to improve on, if there is one.
fn smallest<B: Bits>(
    n: usize,
    obstacles: Vec<B>,
    floor: usize,
    twins: Twins,
    known: Option<B>,
    fail: &mut dyn FnMut(B) -> Option<B>,
) -> B {
    let mut solver =
        Solver { n, obstacles: Vec::new(), weight: vec![0; n], twins, fail, open: Vec::new(), count: Vec::new() };
    obstacles.into_iter().for_each(|set| solver.add_obstacle(set));
    let best = known.unwrap_or_else(|| {
        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by_key(|&v| solver.weight[v]);
        let mut best = solver.minimal(&order);
        let mut rng = Rng::new(1);
        for _ in 0..4 {
            shuffle(&mut order, &mut rng);
            let set = solver.minimal(&order);
            if set.count_ones() < best.count_ones() {
                best = set;
            }
        }
        best
    });
    (floor..best.count_ones() as usize).find_map(|k| solver.within(k)).unwrap_or(best)
}

fn shuffle(items: &mut [usize], rng: &mut Rng) {
    for i in (1..items.len()).rev() {
        items.swap(i, rng.next_usize(i + 1));
    }
}

/// A smallest subset of `0..n` that passes a monotone test, or `None` if not even the whole set
/// does. Sets are sorted lists.
pub fn smallest_with(n: usize, mut test: impl FnMut(&[usize]) -> bool) -> Option<Vec<usize>> {
    let all: Vec<usize> = (0..n).collect();
    if !test(&all) {
        return None;
    }
    Some(with_set_type!(n, B => {
        let mut fail = |s: B| (!test(&members(s).collect::<Vec<_>>())).then_some(s);
        members(smallest(n, Vec::new(), 0, Twins::none(n), None, &mut fail)).collect()
    }))
}

/// Remove sets that contain another one, which hitting the smaller one implies.
fn minimal_sets<B: Bits>(mut sets: Vec<B>) -> Vec<B> {
    sets.sort_by_key(|s| s.count_ones());
    let mut out: Vec<B> = Vec::new();
    for s in sets {
        if !out.iter().any(|&t| t & !s == B::ZERO) {
            out.push(s);
        }
    }
    out
}

fn hitting_set<B: Bits>(n: usize, sets: Vec<B>, twins: Twins) -> B {
    let sets = minimal_sets(sets);
    let test = sets.clone();
    smallest(n, sets, 0, twins, None, &mut |s| test.iter().find(|&&t| t & s == B::ZERO).map(|&t| B::first(n) & !t))
}

/// A smallest subset of `0..n` that meets every given set, if `known` is one that does and at least
/// `floor` elements are needed.
pub(super) fn hitting_set_between<B: Bits>(n: usize, sets: Vec<B>, floor: usize, known: B) -> B {
    let test = sets.clone();
    let mut fail = |s: B| test.iter().find(|&&t| t & s == B::ZERO).map(|&t| B::first(n) & !t);
    smallest(n, sets, floor, Twins::none(n), Some(known), &mut fail)
}

/// A smallest subset of `0..n` that meets every given set (a minimum transversal of the
/// hypergraph), or `None` if one of them is empty.
pub fn smallest_hitting_set(sets: &[Vec<usize>], n: usize) -> Option<Vec<usize>> {
    if sets.iter().any(Vec::is_empty) {
        return None;
    }
    // Elements in no set are never needed, so the width depends only on the others.
    let mut used: Vec<usize> = sets.iter().flatten().copied().collect();
    used.sort_unstable();
    used.dedup();
    debug_assert!(used.last().is_none_or(|&v| v < n));
    let at = |v: &usize| used.partition_point(|u| u < v);
    Some(with_set_type!(used.len(), B => {
        let sets = sets.iter().map(|s| s.iter().fold(B::ZERO, |acc, v| acc | B::bit(at(v)))).collect();
        members(hitting_set::<B>(used.len(), sets, Twins::none(used.len()))).map(|i| used[i]).collect()
    }))
}

pub(super) fn rows<B: Bits>(s: &Structure) -> Vec<B> {
    s.neighbors().iter().map(|row| row.iter().fold(B::ZERO, |acc, &v| acc | B::bit(v))).collect()
}

/// Apply `$f::<B>` to the neighbor sets of every component and add up the results, which are
/// `None` if they need too much memory.
macro_rules! sum_over_components {
    ($s:expr, $f:ident) => {{
        let mut total = 0;
        for comp in $s.components() {
            if comp.len() > MAX_CAPACITY {
                return Value::TooLarge;
            }
            let part = $s.induced(&comp);
            let value: Option<usize> = with_set_type!(part.n, B => $f::<B>(&rows::<B>(&part)));
            match value {
                Some(x) => total += x,
                None => return Value::TooLarge,
            }
        }
        Value::Num(total as f64)
    }};
}

/// The set that `blue` spreads to if a blue vertex with one white neighbor colors it blue.
fn force<B: Bits>(adj: &[B], mut blue: B) -> B {
    // Vertices that may be able to act since something near them changed.
    let mut check = blue;
    while check != B::ZERO {
        let v = check.trailing_zeros() as usize;
        check.clear_lowest();
        let white = adj[v] & !blue;
        if white != B::ZERO && white.without_lowest() == B::ZERO {
            blue |= white;
            check |= white | (adj[white.trailing_zeros() as usize] & blue);
        }
    }
    blue
}

fn unless_all<B: Bits>(n: usize, set: B) -> Option<B> {
    (set != B::first(n)).then_some(set)
}

fn zero_forcing<B: Bits>(adj: &[B]) -> Option<usize> {
    let n = adj.len();
    // The first vertex to force has all but one of its neighbors in the set, and itself.
    let floor = adj.iter().map(|row| row.count_ones() as usize).min().unwrap_or(0).max(1);
    // If two twins are white, no vertex ever sees just one of them.
    let twins = Twins::of(adj);
    let set = smallest(n, twins.all_but_last(), floor, twins, None, &mut |s| unless_all(n, force(adj, s)));
    Some(set.count_ones() as usize)
}

fn power_domination<B: Bits>(adj: &[B]) -> Option<usize> {
    let n = adj.len();
    let spread = |s: B| force(adj, members(s).fold(s, |acc, v| acc | adj[v]));
    // If `s` spreads to `blue` only, then so do all vertices together that see nothing else.
    let mut fail = |s: B| {
        let white = B::first(n) & !spread(s);
        let blind = (0..n).filter(|&v| !white.has(v) && adj[v] & white == B::ZERO);
        (white != B::ZERO).then(|| blind.fold(B::ZERO, |acc, v| acc | B::bit(v)))
    };
    Some(smallest(n, Vec::new(), 1, Twins::of(adj), None, &mut fail).count_ones() as usize)
}

/// All distances in a connected graph.
fn distances<B: Bits>(adj: &[B]) -> Vec<Vec<u32>> {
    (0..adj.len())
        .map(|v| {
            let mut row = vec![0; adj.len()];
            let (mut seen, mut layer) = (B::bit(v), B::bit(v));
            let mut d = 0;
            while layer != B::ZERO {
                d += 1;
                layer = members(layer).fold(B::ZERO, |acc, u| acc | adj[u]) & !seen;
                seen |= layer;
                members(layer).for_each(|u| row[u] = d);
            }
            row
        })
        .collect()
}

/// For every two vertices, `u * n + v`, the vertices on shortest paths between them.
fn intervals<B: Bits>(adj: &[B]) -> Option<Vec<B>> {
    let n = adj.len();
    if n * n > MAX_TABLE / std::mem::size_of::<B>() {
        return None;
    }
    let dist = distances(adj);
    let mut out = vec![B::ZERO; n * n];
    for u in 0..n {
        for v in 0..n {
            for w in 0..n {
                if dist[u][w] + dist[w][v] == dist[u][v] {
                    out[u * n + v] |= B::bit(w);
                }
            }
        }
    }
    Some(out)
}

/// Vertices whose neighbors are all joined. They lie on shortest paths only as ends, so without one
/// of them the rest is convex.
fn never_between<B: Bits>(adj: &[B]) -> Vec<B> {
    let joined = |v: usize| members(adj[v]).all(|u| adj[v] & !adj[u] == B::bit(u));
    (0..adj.len()).filter(|&v| joined(v)).map(B::bit).collect()
}

fn geodetic<B: Bits>(adj: &[B]) -> Option<usize> {
    let n = adj.len();
    let between = intervals(adj)?;
    let covers = |s: B| {
        let mut covered = s;
        for u in members(s) {
            for v in members(s & B::at_least(u + 1)) {
                covered |= between[u * n + v];
            }
            if covered == B::first(n) {
                return true;
            }
        }
        covered == B::first(n)
    };
    let mut fail = |s: B| (!covers(s)).then_some(s);
    Some(smallest(n, never_between(adj), n.min(2), Twins::of(adj), None, &mut fail).count_ones() as usize)
}

fn hull<B: Bits>(adj: &[B]) -> Option<usize> {
    let n = adj.len();
    let between = intervals(adj)?;
    let convex = |s: B| {
        let (mut done, mut set) = (B::ZERO, s);
        while set & !done != B::ZERO && set != B::first(n) {
            let v = (set & !done).trailing_zeros() as usize;
            set |= members(done).fold(B::ZERO, |acc, u| acc | between[u * n + v]);
            done |= B::bit(v);
        }
        set
    };
    let set = smallest(n, never_between(adj), n.min(2), Twins::of(adj), None, &mut |s| unless_all(n, convex(s)));
    Some(set.count_ones() as usize)
}

fn landmarks<B: Bits>(adj: &[B]) -> Option<usize> {
    let n = adj.len();
    if n * n / 2 > MAX_TABLE / std::mem::size_of::<B>() {
        return None;
    }
    let dist = distances(adj);
    // Only twins themselves tell each other apart.
    let twins = Twins::of(adj);
    let mut sets = twins.all_but_last();
    for u in 0..n {
        for v in u + 1..n {
            let tell_apart = (0..n).filter(|&w| dist[u][w] != dist[v][w]);
            sets.push(tell_apart.fold(B::ZERO, |acc, w| acc | B::bit(w)));
        }
    }
    Some(hitting_set(n, sets, twins).count_ones() as usize)
}

/// A landmark must be one of `u`, `v` exactly if no neighbor of either is farther from the other.
/// So the answer is a vertex cover of the graph of those pairs (Oellermann and Peters-Fransen).
fn strong_landmarks<B: Bits>(adj: &[B]) -> Option<usize> {
    let n = adj.len();
    let dist = distances(adj);
    let farthest = |u: usize, v: usize| members(adj[v]).all(|w| dist[u][w] <= dist[u][v]);
    let pairs: Vec<B> = (0..n)
        .map(|u| (0..n).filter(|&v| u != v && farthest(u, v) && farthest(v, u)).fold(B::ZERO, |acc, v| acc | B::bit(v)))
        .collect();
    let outside = heaviest_independent(&pairs, &vec![1; n], 0, &mut { u64::MAX })??.0;
    Some(n - outside as usize)
}

fn if_connected(s: &Structure, f: impl Fn() -> Value) -> Value {
    if s.components().len() > 1 { Value::Undefined } else { f() }
}

/// Fewest edges that must go to leave a planar graph. The obstacles are the edge sets of minimal
/// nonplanar subgraphs, the subdivisions of `K5` and `K3,3`.
fn skewness(s: &Structure, _: &[Arg]) -> Value {
    sum_over_components!(s, skewness_of)
}

fn skewness_of<V: Bits>(adj: &[V]) -> Option<usize> {
    let g = without_leaves(adj);
    if crate::props::topology::is_planar(&g) {
        return Some(0);
    }
    if g.m() > MAX_CAPACITY {
        return None;
    }
    // Euler: every face of what is left has at least `girth` sides.
    let n = g.degrees().iter().filter(|&&d| d > 0).count();
    let girth = g.girth()?;
    let floor = g.m().saturating_sub(girth * (n - 2) / (girth - 2)).max(1);
    let edges = g.edge_list();
    with_set_type!(edges.len(), E => {
        let mut kept = Graph::<V>::empty(g.n());
        let mut now = E::ZERO;
        // Only the edges that differ from the last question are touched.
        let mut planar = |set: E| {
            for i in members((now & !set) | (set & !now)) {
                let (u, v) = edges[i];
                if set.has(i) { kept.add_edge(u, v) } else { kept.remove_edge(u, v) };
            }
            now = set;
            crate::props::topology::is_planar(&kept)
        };
        let m = edges.len();
        let all = E::first(m);
        let known = all & !largest_planar(m, m - floor, &mut planar);
        let mut fail = |gone: E| (!planar(all & !gone)).then_some(gone);
        let gone = smallest(m, Vec::new(), floor, Twins::none(m), Some(known), &mut fail);
        Some(gone.count_ones() as usize)
    })
}

/// Vertices of degree 1 do not matter for planarity, and neither do their edges.
fn without_leaves<B: Bits>(adj: &[B]) -> Graph<B> {
    let mut g: Graph<B> = Graph::empty(adj.len());
    for (u, &row) in adj.iter().enumerate() {
        members(row & B::at_least(u)).for_each(|v| {
            g.add_edge(u, v);
        });
    }
    let mut stack: Vec<usize> = (0..adj.len()).collect();
    while let Some(v) = stack.pop() {
        if g.degree(v) == 1 {
            let u = g.row(v).trailing_zeros() as usize;
            g.remove_edge(u, v);
            stack.push(u);
        }
    }
    g
}

/// A large set of edges that passes the test, found by dropping a few edges and filling up again.
/// Stops at `target`, or when nothing better has turned up for a while.
fn largest_planar<E: Bits>(m: usize, target: usize, planar: &mut impl FnMut(E) -> bool) -> E {
    /// Dense graphs almost always reach `target`, but it can take a while.
    const PATIENCE: usize = 2000;
    let mut rng = Rng::new(1);
    let mut order: Vec<usize> = (0..m).collect();
    let mut set = E::ZERO;
    let mut best = set;
    let mut round = 0;
    let mut last_progress = 0;
    while (best.count_ones() as usize) < target && round < last_progress + PATIENCE {
        let mut next = set;
        if round > 0 {
            for _ in 0..2 + round % 5 {
                next &= !E::bit(order[rng.next_usize(m)]);
            }
        }
        shuffle(&mut order, &mut rng);
        for &e in &order {
            // An edge that was just dropped comes back only if nothing else took its place.
            if !set.has(e) && !next.has(e) && planar(next | E::bit(e)) {
                next |= E::bit(e);
            }
        }
        for e in members(set & !next) {
            if planar(next | E::bit(e)) {
                next |= E::bit(e);
            }
        }
        if next.count_ones() >= set.count_ones() {
            set = next;
        }
        if set.count_ones() > best.count_ones() {
            best = set;
            last_progress = round;
        }
        round += 1;
    }
    best
}

/// Least `b` such that balls of radius `0, 1, ..., b - 1` around some vertices cover the graph.
fn burning(s: &Structure, _: &[Arg]) -> Value {
    if s.n > MAX_CAPACITY {
        return Value::TooLarge;
    }
    with_set_type!(s.n, B => burn::<B>(&rows::<B>(s))).map_or(Value::TooLarge, |b| Value::Num(b as f64))
}

fn burn<B: Bits>(adj: &[B]) -> Option<usize> {
    let n = adj.len();
    // Balls of each radius around each vertex, up to the radius from which on nothing changes.
    let mut balls: Vec<Vec<B>> = vec![(0..n).map(B::bit).collect()];
    loop {
        let last = &balls[balls.len() - 1];
        let next: Vec<B> = last.iter().map(|&b| members(b).fold(b, |acc, v| acc | adj[v])).collect();
        if next == *last {
            break;
        }
        if (balls.len() + 1) * n > MAX_TABLE / std::mem::size_of::<B>() {
            return None;
        }
        balls.push(next);
    }
    // How many balls of each radius there are; the last entry stands for all larger ones too.
    let mut left = vec![0; balls.len()];
    for b in 0.. {
        if can_burn(&balls, &left, B::first(n)) {
            return Some(b);
        }
        left[b.min(balls.len() - 1)] += 1;
    }
    None
}

/// Whether `left[r]` balls of each radius `r` can cover `all`.
fn can_burn<B: Bits>(balls: &[Vec<B>], left: &[usize], all: B) -> bool {
    struct Level<B> {
        uncovered: B,
        left: Vec<usize>,
        /// Radius of the next ball, and the vertices it covers.
        options: Vec<(usize, B)>,
    }
    let mut stack: Vec<Level<B>> = Vec::new();
    let mut failed: HashSet<(Vec<usize>, Vec<usize>)> = HashSet::new();
    let (mut uncovered, mut left) = (all, left.to_vec());
    loop {
        if uncovered == B::ZERO {
            return true;
        }
        let reach: usize = (0..balls.len())
            .filter(|&r| left[r] > 0)
            .map(|r| left[r] * balls[r].iter().map(|&b| (b & uncovered).count_ones()).max().unwrap_or(0) as usize)
            .sum();
        if reach >= uncovered.count_ones() as usize && failed.insert((left.clone(), members(uncovered).collect())) {
            // Some ball covers the vertex that the largest one has most trouble to reach.
            let widest = left.iter().rposition(|&k| k > 0).unwrap_or(0);
            let hard = members(uncovered).min_by_key(|&v| balls[widest][v].count_ones()).unwrap_or(0);
            let mut options: Vec<(usize, B)> = Vec::new();
            for r in (0..=widest).filter(|&r| left[r] > 0) {
                options.extend(members(balls[r][hard]).map(|c| (r, balls[r][c] & uncovered)));
            }
            options.sort_by_key(|(_, b)| b.count_ones());
            options.dedup();
            stack.push(Level { uncovered, left: left.clone(), options });
        }
        loop {
            let Some(level) = stack.last_mut() else { return false };
            if let Some((r, ball)) = level.options.pop() {
                uncovered = level.uncovered & !ball;
                left.clone_from(&level.left);
                left[r] -= 1;
                break;
            }
            stack.pop();
        }
    }
}

/// Most disjoint dominating sets.
fn domatic(s: &Structure, _: &[Arg]) -> Value {
    if s.n > MAX_CAPACITY {
        return Value::TooLarge;
    }
    if s.n == 0 {
        return Value::Num(0.0);
    }
    let parts = with_set_type!(s.n, B => {
        let adj = rows::<B>(s);
        let closed: Vec<B> = adj.iter().enumerate().map(|(v, &row)| row | B::bit(v)).collect();
        let degree = closed.iter().map(|row| row.count_ones() as usize).min().unwrap_or(1);
        let smallest = hitting_set(s.n, closed.clone(), Twins::of(&adj)).count_ones() as usize;
        let most = if degree <= 2 {
            degree // A graph without isolated vertices has two disjoint dominating sets (Ore).
        } else {
            degree.min(most_by_size(&closed, smallest))
        };
        (3..=most).rev().find(|&k| has_disjoint_dominating_sets(&closed, k, smallest)).unwrap_or(most.min(2))
    });
    Value::Num(parts as f64)
}

/// A bound on the number of disjoint dominating sets that comes from their sizes.
fn most_by_size<B: Bits>(closed: &[B], smallest: usize) -> usize {
    let n = closed.len();
    if smallest > 2 {
        return n / smallest;
    }
    // Disjoint dominating pairs are a matching, and all sets but those and the single vertices
    // that dominate have at least three members.
    let all = B::first(n);
    let single = (0..n).filter(|&v| closed[v] == all).count();
    let mut pairs = Graph::<B>::empty(n);
    for u in (0..n).filter(|&u| closed[u] != all) {
        for v in (u + 1..n).filter(|&v| closed[v] != all && closed[u] | closed[v] == all) {
            pairs.add_edge(u, v);
        }
    }
    let double = crate::props::invariants::max_matching_size(&pairs);
    single + double + (n - single - 2 * double) / 3
}

/// All minimal dominating sets with at most `size` members, or `None` if there are too many to be
/// useful.
fn dominating_sets<B: Bits>(closed: &[B], size: usize) -> Option<Vec<B>> {
    const MOST: usize = 20_000;
    let all = B::first(closed.len());
    let mut out = Vec::new();
    // Chosen vertices, those ruled out, and those dominated.
    let mut stack = vec![(B::ZERO, B::ZERO, B::ZERO)];
    let mut steps = 0;
    while let Some((chosen, excluded, covered)) = stack.pop() {
        steps += 1;
        if steps > 10 * MOST || out.len() > MOST {
            return None;
        }
        if covered == all {
            let others = |v: usize| members(chosen & !B::bit(v)).fold(B::ZERO, |acc, u| acc | closed[u]);
            if members(chosen).all(|v| others(v) != all) {
                out.push(chosen);
            }
            continue;
        }
        if chosen.count_ones() as usize == size {
            continue;
        }
        let ways = members(all & !covered).map(|w| closed[w] & !excluded).min_by_key(|x| x.count_ones());
        let mut excluded = excluded;
        for v in members(ways.unwrap_or(B::ZERO)) {
            stack.push((chosen | B::bit(v), excluded, covered | closed[v]));
            excluded |= B::bit(v);
        }
    }
    Some(out)
}

/// Whether there are `k` disjoint dominating sets, all of which have `smallest` members or more.
///
/// Filling up `k` classes vertex by vertex is fast on sparse graphs, and picking whole sets is fast
/// on dense ones, where hardly any vertex can stay unused. The two searches take turns.
fn has_disjoint_dominating_sets<B: Bits>(closed: &[B], k: usize, smallest: usize) -> bool {
    let n = closed.len();
    let mut classes = vec![Classes::new(n, k)];
    let spare = n - k * smallest;
    let mut packings =
        dominating_sets(closed, smallest + spare).map(|sets| vec![Packing { free: B::first(n), sets, k, spare }]);
    let mut seen = HashSet::new();
    let mut work = 1_000;
    loop {
        if let Some(found) = fill_classes(closed, &mut classes, work) {
            return found;
        }
        if let Some(found) = packings.as_mut().and_then(|stack| pick_sets(n, smallest, stack, &mut seen, 100 * work)) {
            return found;
        }
        work *= 2;
    }
}

/// A partial choice of disjoint sets.
struct Packing<B> {
    free: B,
    /// The sets that can still be picked.
    sets: Vec<B>,
    /// How many are still to be picked.
    k: usize,
    /// How many members the rest may have in excess of `k` smallest sets, plus unused vertices.
    spare: usize,
}

/// Search on from the states in `stack`. `None` if the work runs out first. Different choices often
/// use up the same vertices, so `seen` holds what was left over before.
fn pick_sets<B: Bits>(
    n: usize,
    smallest: usize,
    stack: &mut Vec<Packing<B>>,
    seen: &mut HashSet<(Vec<u16>, usize)>,
    mut work: usize,
) -> Option<bool> {
    let extra = |s: B| s.count_ones() as usize - smallest;
    while let Some(Packing { free, sets, k, spare }) = stack.pop() {
        if k == 0 {
            return Some(true);
        }
        let cost = 1 + sets.len();
        if work < cost {
            stack.push(Packing { free, sets, k, spare });
            return None;
        }
        work -= cost;
        if !seen.insert((members(free).map(|v| v as u16).collect(), k)) {
            continue;
        }
        if smallest == 2 && k > spare {
            // All but `spare` of the sets must be pairs, which then are a matching.
            let mut pairs = Graph::<B>::empty(n);
            for s in sets.iter().filter(|&&s| extra(s) == 0) {
                pairs.add_edge(s.trailing_zeros() as usize, s.without_lowest().trailing_zeros() as usize);
            }
            if crate::props::invariants::max_matching_size(&pairs) < k - spare {
                continue;
            }
        }
        // Decide about the vertex in the fewest sets: one of them, or it stays unused.
        let Some(v) = members(free).min_by_key(|&v| sets.iter().filter(|s| s.has(v)).count()) else { continue };
        let rest = |used: B, k: usize, spare: usize| Packing {
            free: free & !used,
            sets: sets.iter().copied().filter(|&s| s & used == B::ZERO && extra(s) <= spare).collect(),
            k,
            spare,
        };
        if spare > 0 {
            stack.push(rest(B::bit(v), k, spare - 1));
        }
        for &s in sets.iter().filter(|s| s.has(v)) {
            stack.push(rest(s, k - 1, spare - extra(s)));
        }
    }
    Some(false)
}

/// A partial choice of disjoint dominating sets.
#[derive(Clone)]
struct Classes<B> {
    /// Vertices in no class yet.
    free: B,
    /// For each class, the vertices that it dominates and the free vertices that may join it.
    covered: Vec<B>,
    allowed: Vec<B>,
}

impl<B: Bits> Classes<B> {
    fn new(n: usize, k: usize) -> Self {
        Classes { free: B::first(n), covered: vec![B::ZERO; k], allowed: vec![B::first(n); k] }
    }

    fn join(&mut self, v: usize, class: usize, closed: &[B]) {
        self.free &= !B::bit(v);
        self.allowed.iter_mut().for_each(|a| *a &= !B::bit(v));
        self.covered[class] |= closed[v];
    }

    /// Follow all forced choices. Returns `None` if there is no solution, and otherwise the class
    /// and vertex with the fewest ways left for the class to dominate the vertex, if any.
    fn settle(&mut self, closed: &[B]) -> Option<Option<(usize, usize)>> {
        loop {
            let mut changed = false;
            for (w, &near) in closed.iter().enumerate() {
                let missing = self.covered.iter().filter(|c| !c.has(w)).count();
                let free = (near & self.free).count_ones() as usize;
                if free < missing {
                    return None;
                }
                if free == missing && free > 0 {
                    // All free vertices here must go to classes that still miss `w`.
                    for (allowed, covered) in self.allowed.iter_mut().zip(&self.covered) {
                        if covered.has(w) && *allowed & near != B::ZERO {
                            *allowed &= !near;
                            changed = true;
                        }
                    }
                }
            }
            let mut tightest = None;
            let mut fewest = u32::MAX;
            for class in 0..self.covered.len() {
                for (w, &near) in closed.iter().enumerate() {
                    if self.covered[class].has(w) {
                        continue;
                    }
                    let ways = near & self.allowed[class];
                    if ways == B::ZERO {
                        return None;
                    }
                    if ways.without_lowest() == B::ZERO {
                        self.join(ways.trailing_zeros() as usize, class, closed);
                        changed = true;
                    } else if ways.count_ones() < fewest {
                        fewest = ways.count_ones();
                        tightest = Some((class, w));
                    }
                }
            }
            if !changed {
                let enough = self.needed(closed) <= self.free.count_ones() as usize;
                return enough.then_some(tightest);
            }
        }
    }

    /// A lower bound on the number of vertices that must still join.
    fn needed(&self, closed: &[B]) -> usize {
        let all = B::first(closed.len());
        let mut total = 0;
        let mut previous: Option<(B, B, usize)> = None;
        for (&covered, &allowed) in self.covered.iter().zip(&self.allowed) {
            let open = all & !covered;
            if open == B::ZERO {
                continue;
            }
            let need = match previous {
                Some((o, a, need)) if (o, a) == (open, allowed) => need,
                _ => {
                    let size = open.count_ones() as usize;
                    let gains: Vec<B> = members(allowed).map(|v| closed[v] & open).collect();
                    let most = gains.iter().map(|g| g.count_ones() as usize).max().unwrap_or(0).max(1);
                    let need = size.div_ceil(most);
                    let pair = |(i, &a): (usize, &B)| gains[i + 1..].iter().any(|&b| a | b == open);
                    if need == 2 && !gains.iter().enumerate().any(pair) { 3 } else { need }
                }
            };
            previous = Some((open, allowed, need));
            total += need;
        }
        total
    }
}

/// Search on from the states in `stack`. `None` if the steps run out first.
fn fill_classes<B: Bits>(closed: &[B], stack: &mut Vec<Classes<B>>, mut steps: usize) -> Option<bool> {
    while let Some(mut state) = stack.pop() {
        if steps == 0 {
            stack.push(state);
            return None;
        }
        steps -= 1;
        let Some(tightest) = state.settle(closed) else { continue };
        let Some((class, w)) = tightest else { return Some(true) };
        let ways = state.allowed[class] & closed[w];
        let gain = |v: usize| (closed[v] & !state.covered[class]).count_ones();
        let Some(v) = members(ways).max_by_key(|&v| gain(v)) else { continue };
        if state.covered[class] != B::ZERO {
            let mut without = state.clone();
            without.allowed[class] &= !B::bit(v);
            stack.push(without);
            state.join(v, class, closed);
            stack.push(state);
            continue;
        }
        // Classes that are still empty are alike, so `v` may as well join the first of them.
        let mut without = state.clone();
        without.allowed.iter_mut().for_each(|a| *a &= !B::bit(v));
        stack.push(without);
        let mut tried_empty = false;
        for c in 0..state.covered.len() {
            let empty = state.covered[c] == B::ZERO;
            if state.allowed[c].has(v) && !(empty && tried_empty) {
                tried_empty |= empty;
                let mut with = state.clone();
                with.join(v, c, closed);
                stack.push(with);
            }
        }
    }
    Some(false)
}

/// Fewest cops that always catch the robber. The robber picks a component after the cops are
/// placed, so every component needs enough cops of its own.
fn cops(s: &Structure, _: &[Arg]) -> Value {
    sum_over_components!(s, cops_needed)
}

fn cops_needed<B: Bits>(adj: &[B]) -> Option<usize> {
    let n = adj.len();
    // A vertex whose closed neighborhood lies in that of another one does not help the robber.
    let mut alive = B::first(n);
    let mut changed = true;
    while changed {
        changed = false;
        for u in members(alive) {
            let near = (adj[u] | B::bit(u)) & alive;
            if members(near & !B::bit(u)).any(|v| near & !(adj[v] | B::bit(v)) == B::ZERO) {
                alive &= !B::bit(u);
                changed = true;
            }
        }
    }
    let kept: Vec<usize> = members(alive).collect();
    if kept.len() == 1 {
        return Some(1);
    }
    let closed: Vec<B> = kept
        .iter()
        .map(|&u| (0..kept.len()).filter(|&j| kept[j] == u || adj[u].has(kept[j])).fold(B::ZERO, |a, j| a | B::bit(j)))
        .collect();
    // A dominating set of cops wins at once.
    let enough = hitting_set(kept.len(), closed.clone(), Twins::none(kept.len())).count_ones() as usize;
    for k in 2..enough {
        if cops_win(&closed, k)? {
            return Some(k);
        }
    }
    Some(enough)
}

/// Whether `k` cops win on a connected graph.
///
/// For each placement of the cops, on their turn, take the set of vertices where the robber can
/// hold out for ever. These sets are the greatest fixed point of "however the cops move, the robber
/// has an answer that leads to such a vertex again", reached from above. The cops win if and only if one
/// of them is empty, since on a connected graph the cops can walk to that placement first.
fn cops_win<B: Bits>(closed: &[B], k: usize) -> Option<bool> {
    let n = closed.len();
    let size = u32::try_from(k).ok().and_then(|k| n.checked_pow(k))?;
    if size > MAX_TABLE / std::mem::size_of::<B>() / 3 {
        return None;
    }
    let strides: Vec<usize> = (0..k).scan(1, |x, _| Some(std::mem::replace(x, *x * n))).collect();
    let near: Vec<Vec<usize>> = closed.iter().map(|&row| members(row).collect()).collect();
    let occupied = |i: usize| strides.iter().fold(B::ZERO, |acc, &x| acc | B::bit(i / x % n));
    let mut safe: Vec<B> = (0..size).map(|i| B::first(n) & !occupied(i)).collect();
    let mut table = vec![B::ZERO; size];
    let mut next = table.clone();
    loop {
        // Where the robber can stand when the cops have just arrived.
        for i in 0..size {
            table[i] = members(safe[i]).fold(B::ZERO, |acc, v| acc | closed[v]) & !occupied(i);
        }
        // The cops move one after the other.
        for &x in &strides {
            for i in 0..size {
                let v = i / x % n;
                next[i] = near[v].iter().fold(B::first(n), |acc, &u| acc & table[i - v * x + u * x]);
            }
            std::mem::swap(&mut table, &mut next);
        }
        let mut changed = false;
        for (old, &new) in safe.iter_mut().zip(&table) {
            let kept = *old & new;
            if kept == B::ZERO {
                return Some(true);
            }
            changed |= kept != *old;
            *old = kept;
        }
        if !changed {
            return Some(false);
        }
    }
}

fn zero_forcing_number(s: &Structure, _: &[Arg]) -> Value {
    sum_over_components!(s, zero_forcing)
}

fn power_domination_number(s: &Structure, _: &[Arg]) -> Value {
    sum_over_components!(s, power_domination)
}

fn geodetic_number(s: &Structure, _: &[Arg]) -> Value {
    sum_over_components!(s, geodetic)
}

fn hull_number(s: &Structure, _: &[Arg]) -> Value {
    sum_over_components!(s, hull)
}

fn metric_dimension(s: &Structure, _: &[Arg]) -> Value {
    if_connected(s, || sum_over_components!(s, landmarks))
}

fn strong_metric_dimension(s: &Structure, _: &[Arg]) -> Value {
    if_connected(s, || sum_over_components!(s, strong_landmarks))
}

pub(super) const fn entry(
    name: &'static str,
    number: u16,
    label: &'static str,
    group: &'static str,
    cost: Cost,
    eval: fn(&Structure, &[Arg]) -> Value,
    description: &'static str,
) -> Parameter {
    Parameter {
        name,
        number,
        kind: Kind::Simple,
        label,
        group,
        description,
        accepts: &[],
        example: "",
        boolean: false,
        cost,
        eval,
    }
}

pub const PARAMETERS: &[Parameter] = &[
    entry(
        "zero_forcing_number",
        90,
        "Zero Forcing Number",
        "Forcing and Games",
        Cost::High,
        zero_forcing_number,
        "Fewest vertices to color so that all get colored, when a colored vertex colors its only uncolored neighbor.",
    ),
    entry(
        "power_domination_number",
        278,
        "Power Domination Number",
        "Domination",
        Cost::Low,
        power_domination_number,
        "Fewest vertices that, with their neighbors, color everything by the zero forcing rule.",
    ),
    entry(
        "domatic_number",
        89,
        "Domatic Number",
        "Domination",
        Cost::High,
        domatic,
        "Most disjoint dominating sets.",
    ),
    entry(
        "geodetic_number",
        48,
        "Geodetic Number",
        "Distance",
        Cost::Low,
        geodetic_number,
        "Fewest vertices whose shortest paths cover every vertex; added up over components.",
    ),
    entry(
        "hull_number",
        49,
        "Hull Number",
        "Distance",
        Cost::Low,
        hull_number,
        "Fewest vertices from which adding shortest paths again and again reaches everything; added up over components.",
    ),
    entry(
        "metric_dimension",
        46,
        "Metric Dimension",
        "Distance",
        Cost::High,
        metric_dimension,
        "Fewest landmarks whose distances identify every vertex; undefined if disconnected.",
    ),
    entry(
        "strong_metric_dimension",
        47,
        "Strong Metric Dimension",
        "Distance",
        Cost::Low,
        strong_metric_dimension,
        "Fewest landmarks such that some shortest path to a landmark contains any two given vertices; undefined if disconnected.",
    ),
    entry(
        "burning_number",
        91,
        "Burning Number",
        "Forcing and Games",
        Cost::Low,
        burning,
        "Fewest rounds to burn the graph, when fire spreads to all neighbors and one new vertex is lit each round.",
    ),
    entry(
        "cop_number",
        92,
        "Cop Number",
        "Forcing and Games",
        Cost::Low,
        cops,
        "Fewest cops that always catch a robber when both sides move along edges in turn; added up over components.",
    ),
    entry(
        "skewness",
        135,
        "Skewness",
        "Planarity",
        Cost::High,
        skewness,
        "Fewest edges whose removal leaves a planar graph.",
    ),
];

#[cfg(test)]
pub(super) mod tests {
    use super::super::functor::named_graph;
    use super::*;

    pub fn value(g: &str, f: fn(&Structure, &[Arg]) -> Value) -> Value {
        f(&named_graph(g).unwrap(), &[])
    }

    /// Graphs with `n` vertices from sparse to dense.
    pub fn random_graphs(n: usize, count: usize) -> Vec<Structure> {
        let mut rng = Rng::new(7);
        (0..count)
            .map(|i| {
                let p = (i + 1) as f64 / (count + 1) as f64;
                let pairs = (0..n).flat_map(|u| (u + 1..n).map(move |v| (u, v)));
                Structure::simple(n, pairs.filter(|_| rng.next_f64() < p).collect::<Vec<_>>())
            })
            .collect()
    }

    /// Size of a smallest subset of `0..n` that passes, by trying all of them.
    fn smallest_by_force(n: usize, test: impl Fn(u128) -> bool) -> Value {
        let size = (0..1u128 << n).filter(|&s| test(s)).map(|s| s.count_ones()).min();
        size.map_or(Value::Undefined, |k| Value::Num(f64::from(k)))
    }

    #[test]
    fn smallest_sets_match_brute_force() {
        for g in random_graphs(9, 18) {
            let n = g.n;
            let adj = rows::<u128>(&g);
            let all = (1u128 << n) - 1;
            let forced = |mut s: u128| {
                while let Some(v) = members(s).find(|&v| (adj[v] & !s).count_ones() == 1) {
                    s |= adj[v];
                }
                s == all
            };
            assert_eq!(zero_forcing_number(&g, &[]), smallest_by_force(n, forced), "{g:?}");
            let power = |s: u128| forced(members(s).fold(s, |acc, v| acc | adj[v]));
            assert_eq!(power_domination_number(&g, &[]), smallest_by_force(n, power), "{g:?}");

            let far = 1000u32;
            let mut dist: Vec<Vec<u32>> = (0..n)
                .map(|u| (0..n).map(|v| if u == v { 0 } else if adj[u] >> v & 1 == 1 { 1 } else { far }).collect())
                .collect();
            for w in 0..n {
                for u in 0..n {
                    for v in 0..n {
                        dist[u][v] = dist[u][v].min(dist[u][w] + dist[w][v]);
                    }
                }
            }
            let on_path = |u: usize, w: usize, v: usize| dist[u][v] < far && dist[u][w] + dist[w][v] == dist[u][v];
            let step = |s: u128| {
                (0..n).filter(|&w| members(s).any(|u| members(s).any(|v| on_path(u, w, v)))).fold(0, |a, w| a | 1u128 << w)
            };
            let hull = |mut s: u128| {
                while step(s) != s {
                    s = step(s);
                }
                s == all
            };
            assert_eq!(geodetic_number(&g, &[]), smallest_by_force(n, |s| step(s) == all), "{g:?}");
            assert_eq!(hull_number(&g, &[]), smallest_by_force(n, hull), "{g:?}");

            let connected = dist[0].iter().all(|&d| d < far);
            let pairs = |ok: &dyn Fn(usize, usize) -> bool| (0..n).all(|u| (0..u).all(|v| ok(u, v)));
            let resolves = |s: u128| connected && pairs(&|u, v| members(s).any(|w| dist[u][w] != dist[v][w]));
            let strongly =
                |s: u128| connected && pairs(&|u, v| members(s).any(|w| on_path(u, v, w) || on_path(v, u, w)));
            assert_eq!(metric_dimension(&g, &[]), smallest_by_force(n, resolves), "{g:?}");
            assert_eq!(strong_metric_dimension(&g, &[]), smallest_by_force(n, strongly), "{g:?}");
        }
    }

    #[test]
    fn burning_and_domatic_numbers_match_brute_force() {
        fn covers(balls: &[Vec<u128>], covered: u128, all: u128) -> bool {
            match balls.split_last() {
                _ if covered == all => true,
                None => false,
                Some((largest, rest)) => largest.iter().any(|b| covers(rest, covered | b, all)),
            }
        }
        fn split(v: usize, classes: &mut [u128], closed: &[u128]) -> bool {
            if v == closed.len() {
                return classes.iter().all(|&c| closed.iter().all(|&near| near & c != 0));
            }
            (0..classes.len()).any(|c| {
                if c > 0 && classes[c - 1] == 0 {
                    return false;
                }
                classes[c] |= 1 << v;
                let done = split(v + 1, classes, closed);
                classes[c] &= !(1 << v);
                done
            })
        }
        for g in random_graphs(8, 24) {
            let adj = rows::<u128>(&g);
            let all = (1u128 << g.n) - 1;
            let mut balls: Vec<Vec<u128>> = vec![(0..g.n).map(|v| 1 << v).collect()];
            while !covers(&balls, 0, all) {
                let next = balls[balls.len() - 1].iter().map(|&b| members(b).fold(b, |acc, v| acc | adj[v])).collect();
                balls.push(next);
            }
            assert_eq!(burning(&g, &[]), Value::Num(balls.len() as f64), "{g:?}");
            let closed: Vec<u128> = adj.iter().enumerate().map(|(v, row)| row | 1 << v).collect();
            let most = (1..=g.n).rev().find(|&k| split(0, &mut vec![0; k], &closed)).unwrap();
            assert_eq!(domatic(&g, &[]), Value::Num(most as f64), "{g:?}");
        }
    }

    #[test]
    fn hitting_sets_match_brute_force() {
        let mut rng = Rng::new(3);
        for round in 0..60 {
            let sets: Vec<Vec<usize>> = (0..3 + round / 3)
                .map(|_| {
                    let set: Vec<usize> = (0..11).filter(|_| rng.next_f64() < 0.3).collect();
                    if set.is_empty() { vec![rng.next_usize(11)] } else { set }
                })
                .collect();
            let masks: Vec<u128> = sets.iter().map(|s| s.iter().fold(0, |acc, v| acc | 1 << v)).collect();
            let found = smallest_hitting_set(&sets, 11).unwrap();
            assert!(sets.iter().all(|s| s.iter().any(|v| found.contains(v))));
            assert_eq!(smallest_by_force(11, |s| masks.iter().all(|m| m & s != 0)), Value::Num(found.len() as f64));
            // The same answer when the obstacles have to be discovered.
            let discovered = smallest_with(11, |s| sets.iter().all(|t| t.iter().any(|v| s.contains(v)))).unwrap();
            assert_eq!(discovered.len(), found.len());
        }
        assert_eq!(smallest_hitting_set(&[vec![1], vec![]], 3), None);
        assert_eq!(smallest_hitting_set(&[], 3), Some(vec![]));
        assert_eq!(smallest_with(3, |_| false), None);
        assert_eq!(smallest_with(0, |_| true), Some(vec![]));
        // More elements than one machine word.
        let pairs: Vec<Vec<usize>> = (0..300).step_by(2).map(|i| vec![i, i + 1]).collect();
        assert_eq!(smallest_hitting_set(&pairs, 300).unwrap().len(), 150);
    }

    #[test]
    fn skewness_matches_brute_force() {
        for g in random_graphs(8, 14).into_iter().filter(|g| g.cells.len() <= 20) {
            let edges: Vec<(usize, usize)> = g.cells.iter().map(|c| (c.ends[0] as usize, c.ends[1] as usize)).collect();
            let least = (0..1u32 << edges.len())
                .filter(|gone| gone.count_ones() <= 2)
                .filter(|gone| {
                    let kept = edges.iter().enumerate().filter(|(i, _)| gone >> i & 1 == 0).map(|(_, &e)| e);
                    crate::props::topology::is_planar(&Structure::simple(8, kept).to_graph::<u128>())
                })
                .map(u32::count_ones)
                .min();
            let found = skewness(&g, &[]);
            match least {
                Some(k) => assert_eq!(found, Value::Num(f64::from(k)), "{g:?}"),
                None => assert!(matches!(found, Value::Num(x) if x > 2.0), "{g:?}"),
            }
        }
    }

    #[test]
    fn known_values() {
        let mut square = named_graph("P2").unwrap();
        for _ in 0..3 {
            square = super::super::functor::Functor::Prism.apply(&square).unwrap();
        }
        // The hypercube with 16 vertices.
        assert_eq!(zero_forcing_number(&square, &[]), Value::Num(8.0));
        assert_eq!(metric_dimension(&square, &[]), Value::Num(4.0));
        assert_eq!(cops(&square, &[]), Value::Num(3.0));
        assert_eq!(skewness(&square, &[]), Value::Num(4.0));
        type Row = (&'static str, fn(&Structure, &[Arg]) -> Value, u32);
        let rows: &[Row] = &[
            ("Petersen", zero_forcing_number, 5),
            ("Petersen", power_domination_number, 2),
            ("Petersen", geodetic_number, 4),
            ("Petersen", hull_number, 3),
            ("Petersen", metric_dimension, 3),
            ("Petersen", strong_metric_dimension, 8),
            ("Petersen", burning, 3),
            ("Petersen", cops, 3),
            ("Petersen", domatic, 2),
            ("Petersen", skewness, 2),
            ("P1", cops, 1),
            ("P1", metric_dimension, 0),
            ("P30", burning, 6),
            ("C9", cops, 2),
            ("K9", skewness, 15),
            ("K4_6", skewness, 8),
            ("K20", zero_forcing_number, 19),
            ("K20", domatic, 20),
            ("K12_12", domatic, 12),
            ("K12_12", metric_dimension, 22),
        ];
        for &(g, f, expected) in rows {
            assert_eq!(value(g, f), Value::Num(f64::from(expected)), "{g} {expected}");
        }
        let two = Structure::simple(6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)]);
        assert_eq!(cops(&two, &[]), Value::Num(2.0));
        assert_eq!(geodetic_number(&two, &[]), Value::Num(6.0));
        assert_eq!(metric_dimension(&two, &[]), Value::Undefined);
    }

    #[test]
    fn cop_numbers_match_a_search_of_all_positions() {
        /// Whether `k` cops can catch the robber: marks positions as lost until nothing changes.
        fn win(adj: &[u128], k: usize) -> bool {
            let n = adj.len();
            let closed: Vec<u128> = adj.iter().enumerate().map(|(v, row)| row | 1 << v).collect();
            let size = n.pow(k as u32);
            let place = |mut c: usize| (0..k).map(|_| (c % n, c /= n).0).collect::<Vec<_>>();
            let places: Vec<Vec<usize>> = (0..size).map(place).collect();
            let reach = |a: usize, b: usize| places[a].iter().zip(&places[b]).all(|(&x, &y)| closed[x] >> y & 1 == 1);
            // Robber positions lost with the cops to move, and with the robber to move.
            let on = |c: usize| places[c].iter().fold(0u128, |acc, &v| acc | 1 << v);
            let mut cops: Vec<u128> = (0..size).map(on).collect();
            let mut robber = cops.clone();
            loop {
                let mut changed = false;
                for c in 0..size {
                    for r in 0..n {
                        if cops[c] >> r & 1 == 0 && (0..size).any(|d| reach(c, d) && robber[d] >> r & 1 == 1) {
                            cops[c] |= 1 << r;
                            changed = true;
                        }
                        if robber[c] >> r & 1 == 0 && closed[r] & !cops[c] == 0 {
                            robber[c] |= 1 << r;
                            changed = true;
                        }
                    }
                }
                if !changed {
                    return cops.iter().any(|&lost| lost == (1 << n) - 1);
                }
            }
        }
        for g in random_graphs(7, 14).iter().filter(|g| g.components().len() == 1) {
            let adj = rows::<u128>(g);
            let least = (1..).find(|&k| win(&adj, k)).unwrap();
            assert_eq!(cops(g, &[]), Value::Num(least as f64), "{g:?}");
        }
    }
}
