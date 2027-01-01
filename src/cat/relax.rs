//! Colorings of constructions of the graph, and values between the independence and the chromatic
//! number that relax one of them.
//!
//! A coloring covers the vertices with independent sets. Allowing fractions of sets gives a linear
//! program, whose value is the fractional chromatic number. It serves twice: as a parameter, and as
//! the lower bound that makes [`chromatic`] exact on the dense graphs that constructions produce.
//! Its solver works in floating point, but nothing is concluded from a rounded number: every bound
//! comes from integer weights whose heaviest independent set is computed exactly.

use super::functor::Functor;
use super::minimum::{entry, members, rows, with_set_type};
use super::parameter::{Arg, Cost, Parameter, Value};
use super::structure::Structure;
use crate::graph::bits::{Bits, MAX_CAPACITY};
use crate::graph::builders::Rng;
use crate::graph::Graph;

/// An independent set of the largest weight above `floor`, or `None` if none is heavier. The outer
/// `None` means that the steps ran out.
pub(super) fn heaviest_independent<B: Bits>(
    adj: &[B],
    weight: &[u64],
    floor: u64,
    steps: &mut u64,
) -> Option<Option<(u64, B)>> {
    struct Level<B> {
        chosen: B,
        weight: u64,
        candidates: B,
        /// Candidates in order, each with a bound on what it and those before it can add.
        order: Vec<(usize, u64)>,
    }
    // Renumbering by weight makes the first vertex of a set its heaviest.
    let mut heavy: Vec<usize> = (0..adj.len()).filter(|&v| weight[v] > 0).collect();
    heavy.sort_by_key(|&v| std::cmp::Reverse(weight[v]));
    let mut at = vec![usize::MAX; adj.len()];
    heavy.iter().enumerate().for_each(|(i, &v)| at[v] = i);
    let near: Vec<B> = heavy
        .iter()
        .map(|&v| members(adj[v]).filter(|&u| at[u] != usize::MAX).fold(B::ZERO, |acc, u| acc | B::bit(at[u])))
        .collect();
    let level = |chosen: B, sum: u64, candidates: B| {
        // Cover the candidates with cliques: an independent set has at most one vertex of each.
        let mut order = Vec::with_capacity(candidates.count_ones() as usize);
        let (mut rest, mut bound) = (candidates, 0);
        while rest != B::ZERO {
            let mut clique = rest;
            bound += weight[heavy[rest.trailing_zeros() as usize]];
            while clique != B::ZERO {
                let v = clique.trailing_zeros() as usize;
                order.push((v, bound));
                rest &= !B::bit(v);
                clique &= near[v];
            }
        }
        Level { chosen, weight: sum, candidates, order }
    };
    let mut best = None;
    let mut most = floor;
    let mut stack = vec![level(B::ZERO, 0, B::first(heavy.len()))];
    while let Some(top) = stack.last_mut() {
        let Some(&(v, bound)) = top.order.last() else {
            stack.pop();
            continue;
        };
        if top.weight + bound <= most {
            stack.pop();
            continue;
        }
        if *steps == 0 {
            return None;
        }
        *steps -= 1;
        top.order.pop();
        top.candidates &= !B::bit(v);
        let chosen = top.chosen | B::bit(v);
        let sum = top.weight + weight[heavy[v]];
        let candidates = top.candidates & !near[v];
        if sum > most {
            most = sum;
            best = Some((sum, members(chosen).fold(B::ZERO, |acc, i| acc | B::bit(heavy[i]))));
        }
        if candidates != B::ZERO {
            stack.push(level(chosen, sum, candidates));
        }
    }
    Some(best)
}

/// The linear program behind the fractional chromatic number: least total weight of independent
/// sets that covers every vertex with weight 1. Solved by the simplex method, with the sets found
/// when they are needed.
struct Cover<'a, B> {
    adj: &'a [B],
    /// One column per vertex: an independent set, or the excess cover of one vertex.
    basis: Vec<Column<B>>,
    /// Inverse of the matrix of basis columns, by rows.
    inverse: Vec<Vec<f64>>,
    /// Weights of the basis columns, for slightly different demands per vertex. Without that,
    /// ties can make the method go in circles.
    level: Vec<f64>,
    pool: Vec<B>,
}

#[derive(Clone, Copy)]
enum Column<B> {
    Set(B),
    Excess(usize),
}

/// Vertex weights are multiples of `1 / UNIT`.
const UNIT: f64 = (1u64 << 40) as f64;

enum Bound {
    /// Every coloring needs at least this many colors.
    AtLeast(usize),
    Optimal(usize),
    OutOfSteps,
}

impl<'a, B: Bits> Cover<'a, B> {
    fn new(adj: &'a [B], pool: Vec<B>) -> Self {
        let n = adj.len();
        let unit = |i: usize| (0..n).map(|j| if i == j { 1.0 } else { 0.0 }).collect();
        let mut rng = Rng::new(1);
        Cover {
            adj,
            basis: (0..n).map(|v| Column::Set(B::bit(v))).collect(),
            inverse: (0..n).map(unit).collect(),
            level: (0..n).map(|_| 1.0 + 1e-6 * rng.next_f64()).collect(),
            pool,
        }
    }

    /// Dual values: what covering each vertex is worth.
    fn prices(&self) -> Vec<f64> {
        let mut y = vec![0.0; self.adj.len()];
        for (row, column) in self.inverse.iter().zip(&self.basis) {
            if let Column::Set(_) = column {
                y.iter_mut().zip(row).for_each(|(a, b)| *a += b);
            }
        }
        y
    }

    fn enter(&mut self, column: Column<B>) -> bool {
        let n = self.adj.len();
        let direction: Vec<f64> = self
            .inverse
            .iter()
            .map(|row| match column {
                Column::Set(s) => members(s).map(|v| row[v]).sum(),
                Column::Excess(v) => -row[v],
            })
            .collect();
        let ratio = |i: usize| self.level[i].max(0.0) / direction[i];
        let Some(out) = (0..n).filter(|&i| direction[i] > 1e-9).min_by(|&i, &j| ratio(i).total_cmp(&ratio(j))) else {
            return false;
        };
        let pivot = direction[out];
        let step = self.level[out] / pivot;
        let row: Vec<f64> = self.inverse[out].iter().map(|x| x / pivot).collect();
        for i in 0..n {
            if i != out && direction[i] != 0.0 {
                self.level[i] -= step * direction[i];
                self.inverse[i].iter_mut().zip(&row).for_each(|(a, b)| *a -= direction[i] * b);
            }
        }
        self.level[out] = step;
        self.inverse[out] = row;
        self.basis[out] = column;
        true
    }

    /// Improve the solution until it is optimal or shows that `target` colors are needed.
    fn solve(&mut self, target: usize, steps: &mut u64) -> Bound {
        let mut proved = 0;
        loop {
            let y = self.prices();
            let low = (0..y.len()).min_by(|&a, &b| y[a].total_cmp(&y[b]));
            if let Some(v) = low.filter(|&v| y[v] < -1e-9) {
                if !self.enter(Column::Excess(v)) {
                    return Bound::OutOfSteps;
                }
                continue;
            }
            let worth = |s: B| members(s).map(|v| y[v]).sum::<f64>();
            let ready = self.pool.iter().copied().max_by(|&a, &b| worth(a).total_cmp(&worth(b)));
            if let Some(s) = ready.filter(|&s| worth(s) > 1.0 + 1e-7) {
                if !self.enter(Column::Set(s)) {
                    return Bound::OutOfSteps;
                }
                continue;
            }
            let weight: Vec<u64> = y.iter().map(|&x| (x.max(0.0) * UNIT) as u64).collect();
            let total: u128 = weight.iter().map(|&w| u128::from(w)).sum();
            let one = (UNIT * (1.0 + 1e-9)) as u64;
            let Some(found) = heaviest_independent(self.adj, &weight, one, steps) else {
                return Bound::OutOfSteps;
            };
            // Every color class has weight at most `heaviest`.
            let heaviest = found.map_or(one, |(w, _)| w);
            proved = proved.max(total.div_ceil(u128::from(heaviest)) as usize);
            if proved >= target {
                return Bound::AtLeast(proved);
            }
            let Some((_, set)) = found else { return Bound::Optimal(proved) };
            // More vertices in a set never hurt.
            let set = extend(self.adj, set);
            self.pool.push(set);
            if !self.enter(Column::Set(set)) {
                return Bound::OutOfSteps;
            }
            if *steps == 0 {
                return Bound::OutOfSteps;
            }
            *steps -= 1;
        }
    }
}

/// A maximal independent set around an independent one.
fn extend<B: Bits>(adj: &[B], mut set: B) -> B {
    let mut free = members(set).fold(B::first(adj.len()) & !set, |acc, v| acc & !adj[v]);
    while free != B::ZERO {
        let v = free.trailing_zeros() as usize;
        set |= B::bit(v);
        free &= !adj[v] & !B::bit(v);
    }
    set
}

/// Color the vertex with the fewest colors left first, and take the first free color.
fn greedy_coloring<B: Bits>(adj: &[B]) -> Vec<usize> {
    let n = adj.len();
    let mut colors = vec![usize::MAX; n];
    let mut seen = vec![B::ZERO; n];
    let mut rest = B::first(n);
    while rest != B::ZERO {
        let v = members(rest).max_by_key(|&v| (seen[v].count_ones(), (adj[v] & rest).count_ones())).unwrap_or(0);
        colors[v] = (!seen[v]).trailing_zeros() as usize;
        rest &= !B::bit(v);
        members(adj[v] & rest).for_each(|u| seen[u] |= B::bit(colors[v]));
    }
    colors
}

/// Look for a coloring with `k` colors by repairing a wrong one (tabu search).
fn repair_coloring<B: Bits>(adj: &[B], k: usize, moves: usize, rng: &mut Rng) -> Option<Vec<usize>> {
    let n = adj.len();
    let mut colors = greedy_coloring(adj);
    colors.iter_mut().filter(|c| **c >= k).for_each(|c| *c = rng.next_usize(k));
    // Neighbors of each vertex in each color.
    let mut near = vec![0i32; n * k];
    for v in 0..n {
        members(adj[v]).for_each(|u| near[v * k + colors[u]] += 1);
    }
    let mut wrong: i32 = (0..n).map(|v| near[v * k + colors[v]]).sum::<i32>() / 2;
    let mut best = wrong;
    let mut barred = vec![0usize; n * k];
    for time in 1..=moves {
        if wrong == 0 {
            return Some(colors);
        }
        let mut pick = (i32::MAX, 0, 0);
        let mut ties = 0;
        let mut conflicts = 0;
        for v in 0..n {
            let now = near[v * k + colors[v]];
            if now == 0 {
                continue;
            }
            conflicts += 1;
            for c in (0..k).filter(|&c| c != colors[v]) {
                let gain = near[v * k + c] - now;
                if gain > pick.0 || (barred[v * k + c] > time && wrong + gain >= best) {
                    continue;
                }
                ties = if gain < pick.0 { 1 } else { ties + 1 };
                if rng.next_usize(ties) == 0 {
                    pick = (gain, v, c);
                }
            }
        }
        let (gain, v, c) = pick;
        if gain == i32::MAX {
            continue;
        }
        let old = colors[v];
        barred[v * k + old] = time + conflicts * 6 / 10 + 1 + rng.next_usize(10);
        colors[v] = c;
        wrong += gain;
        best = best.min(wrong);
        members(adj[v]).for_each(|u| {
            near[u * k + old] -= 1;
            near[u * k + c] += 1;
        });
    }
    (wrong == 0).then_some(colors)
}

/// Whether there is a coloring with `k` colors, by exhaustive search. `None` if the steps run out.
fn search_coloring<B: Bits>(adj: &[B], k: usize, steps: &mut u64) -> Option<bool> {
    struct Level<B> {
        v: usize,
        todo: B,
        /// Colors in use before `v`.
        used: usize,
        /// Neighbors that lost the current color of `v`.
        lost: B,
        color: usize,
    }
    let n = adj.len();
    let mut left = vec![B::first(k); n];
    let mut rest = B::first(n);
    let mut used = 0;
    let mut stack: Vec<Level<B>> = Vec::new();
    loop {
        // The vertex with the fewest choices, and among those the one that limits most others.
        let hardest = members(rest).min_by_key(|&v| (left[v].count_ones(), !(adj[v] & rest).count_ones()));
        let Some(v) = hardest else { return Some(true) };
        if *steps == 0 {
            return None;
        }
        *steps -= 1;
        rest &= !B::bit(v);
        // Unused colors are alike, so one of them is enough.
        stack.push(Level { v, todo: left[v] & B::first((used + 1).min(k)), used, lost: B::ZERO, color: 0 });
        loop {
            let Some(top) = stack.last_mut() else { return Some(false) };
            let old = B::bit(top.color);
            members(top.lost).for_each(|u| left[u] |= old);
            top.lost = B::ZERO;
            if top.todo == B::ZERO {
                rest |= B::bit(top.v);
                stack.pop();
                continue;
            }
            top.color = top.todo.trailing_zeros() as usize;
            top.todo.clear_lowest();
            let bit = B::bit(top.color);
            let mut dead = false;
            for u in members(adj[top.v] & rest) {
                if left[u].has(top.color) {
                    left[u] &= !bit;
                    top.lost |= B::bit(u);
                    dead |= left[u] == B::ZERO;
                }
            }
            used = top.used.max(top.color + 1);
            if !dead {
                break;
            }
        }
    }
}

/// Size of a large clique. Stops looking at `enough`.
fn large_clique<B: Bits>(adj: &[B], enough: usize) -> usize {
    let grow = |v: usize| {
        let (mut size, mut common) = (1, adj[v]);
        while let Some(u) = members(common).max_by_key(|&u| (adj[u] & common).count_ones()) {
            size += 1;
            common &= adj[u];
        }
        size
    };
    let mut best = 0;
    for v in 0..adj.len() {
        best = best.max(grow(v));
        if best >= enough {
            break;
        }
    }
    best
}

/// The graph left for coloring with `k` colors: vertices with fewer than `k` neighbors, and those
/// whose neighbors are all neighbors of one other vertex, can be colored last.
fn core<B: Bits>(adj: &[B], k: usize) -> Vec<B> {
    let mut alive = B::first(adj.len());
    let mut changed = true;
    while changed {
        changed = false;
        for v in members(alive) {
            let near = adj[v] & alive;
            let covered = || {
                let Some(w) = members(near).next() else { return false };
                members(adj[w] & alive & !B::bit(v)).any(|u| near & !adj[u] == B::ZERO)
            };
            if (near.count_ones() as usize) < k || covered() {
                alive &= !B::bit(v);
                changed = true;
            }
        }
    }
    induced(adj, alive)
}

/// The subgraph on `set`, renumbered.
fn induced<B: Bits>(adj: &[B], set: B) -> Vec<B> {
    let kept: Vec<usize> = members(set).collect();
    let mut at = vec![0; adj.len()];
    kept.iter().enumerate().for_each(|(i, &v)| at[v] = i);
    kept.iter().map(|&v| members(adj[v] & set).fold(B::ZERO, |acc, u| acc | B::bit(at[u]))).collect()
}

/// The chromatic number of a connected graph, given a number of colors that every coloring needs
/// and one that is known to be enough.
///
/// Three methods take turns with growing effort: repairing wrong colorings lowers the upper
/// bound, the linear program raises the lower one, and exhaustive search does either.
fn chromatic<B: Bits>(adj: &[B], needed: usize, enough: usize) -> usize {
    let mut coloring = greedy_coloring(adj);
    let count = |colors: &[usize]| colors.iter().max().map_or(0, |c| c + 1);
    let mut high = count(&coloring).min(enough);
    let mut low = large_clique(adj, high).max(needed);
    let mut rng = Rng::new(1);
    let mut effort = 1u64;
    while low < high {
        let k = high - 1;
        let hard = core(adj, k);
        if hard.is_empty() {
            high = k;
            continue;
        }
        if let Some(better) = repair_coloring(&hard, k, 500 * effort as usize, &mut rng) {
            coloring = better;
            high = k;
            continue;
        }
        match search_coloring(&hard, k, &mut (1000 * effort)) {
            Some(true) => {
                high = k;
                continue;
            }
            Some(false) => return high,
            None => {}
        }
        let classes = (0..count(&coloring))
            .map(|c| (0..coloring.len()).filter(|&v| coloring[v] == c).fold(B::ZERO, |acc, v| acc | B::bit(v)));
        let pool = if coloring.len() == hard.len() { classes.map(|s| extend(&hard, s)).collect() } else { Vec::new() };
        match Cover::new(&hard, pool).solve(high, &mut (3000 * effort)) {
            Bound::AtLeast(k) | Bound::Optimal(k) => low = low.max(k),
            Bound::OutOfSteps => {}
        }
        effort *= 4;
    }
    high
}

/// Largest value over the components, whose neighbor sets `f` gets.
macro_rules! most_over_components {
    ($s:expr, $f:expr) => {{
        let s: &Structure = $s;
        let mut most = 0;
        for comp in s.components() {
            if comp.len() > MAX_CAPACITY {
                return Value::TooLarge;
            }
            let part = s.induced(&comp);
            most = most.max(with_set_type!(part.n, B => $f(&rows::<B>(&part))));
        }
        Value::Num(most as f64)
    }};
}

fn chromatic_number_of(g: Option<Structure>) -> Value {
    match g {
        Some(g) => most_over_components!(&g, |adj: &[_]| chromatic(adj, 1, adj.len())),
        None => Value::TooLarge,
    }
}

fn square_chromatic_number(s: &Structure, _: &[Arg]) -> Value {
    chromatic_number_of(Functor::Square.apply(s))
}

fn strong_chromatic_index(s: &Structure, _: &[Arg]) -> Value {
    chromatic_number_of(Functor::Line.apply(s).and_then(|line| Functor::Square.apply(&line)))
}

fn total_chromatic_number(s: &Structure, _: &[Arg]) -> Value {
    let mut most = 0;
    for comp in s.components() {
        let part = s.induced(&comp);
        let Some(total) = Functor::Total.apply(&part).filter(|t| t.n <= MAX_CAPACITY) else {
            return Value::TooLarge;
        };
        let (needed, enough) = with_set_type!(part.n, B => total_color_range(&rows::<B>(&part)));
        most = most.max(with_set_type!(total.n, B => chromatic(&rows::<B>(&total), needed, enough)));
    }
    Value::Num(most as f64)
}

/// Bounds on the total chromatic number of a connected graph.
///
/// The edges of one color cover at most the vertices without that color, and leave out one more if
/// their number is odd. For even `n`, a color without such a loss is on an even number of
/// vertices, which are then pairs that are not joined; so at least `n - 2p` vertices are lost over
/// all colors, where `p` is the most disjoint pairs of that sort. In a bipartite graph with equal
/// sides a color loses nothing only if it is on equally many vertices of both sides, so there only
/// pairs across the sides count.
fn total_color_range<B: Bits>(adj: &[B]) -> (usize, usize) {
    let n = adj.len();
    let degrees = || adj.iter().map(|row| row.count_ones() as usize);
    let (sum, most) = (degrees().sum::<usize>(), degrees().max().unwrap_or(0));
    let side = sides(adj);
    // For odd `n`, color vertex `i` with `2i` and edge `ij` with `i + j` modulo `n`. A bipartite graph
    // needs one color per edge at a vertex, and two more for the vertices.
    let enough = if side.is_some() { (n | 1).min(most + 2) } else { n | 1 };
    let balanced = side.filter(|s| 2 * s.count_ones() as usize == n);
    let mut lost = 0;
    if n.is_multiple_of(2) {
        let mut apart = Graph::<B>::empty(n);
        for (u, &row) in adj.iter().enumerate() {
            let others = balanced.map_or(B::first(n), |s| if s.has(u) { B::first(n) & !s } else { s });
            members(others & !row & B::at_least(u + 1)).for_each(|v| {
                apart.add_edge(u, v);
            });
        }
        lost = n - 2 * crate::props::invariants::max_matching_size(&apart);
    }
    ((sum + n + lost).div_ceil(n), enough)
}

/// One side of a connected bipartite graph.
fn sides<B: Bits>(adj: &[B]) -> Option<B> {
    let (mut layer, mut other) = (B::bit(0), B::ZERO);
    loop {
        let next = members(layer).fold(other, |acc, v| acc | adj[v]);
        if next & layer != B::ZERO {
            return None;
        }
        if next == other {
            return Some(layer);
        }
        (layer, other) = (next, layer);
    }
}

/// A nonnegative rational number.
type Ratio = (u64, u64);

fn below(a: Ratio, b: Ratio) -> bool {
    u128::from(a.0) * u128::from(b.1) < u128::from(b.0) * u128::from(a.1)
}

/// The fractional chromatic number of a graph with an edge.
///
/// The linear program gives weights of independent sets and prices of vertices in floating point.
/// Both are turned into fractions with one denominator, and then checked in integers: the sets
/// cover every vertex, no independent set is worth more than 1, and both sides add up to the same.
/// By duality that proves the value. `None` if the fractions could not be recovered.
fn fractional<B: Bits>(adj: &[B]) -> Option<Ratio> {
    let n = adj.len();
    let mut cover = Cover::new(adj, Vec::new());
    let Bound::Optimal(_) = cover.solve(usize::MAX, &mut { u64::MAX }) else { return None };
    let share: Vec<f64> = cover.inverse.iter().map(|row| row.iter().sum()).collect();
    let price = cover.prices();
    let scale = common_denominator(share.iter().chain(&price).copied())?;
    let whole = |x: &f64| (x * scale as f64).round();
    if share.iter().chain(&price).any(|x| whole(x) < 0.0) {
        return None;
    }
    let share: Vec<u64> = share.iter().map(|x| whole(x) as u64).collect();
    let price: Vec<u64> = price.iter().map(|x| whole(x) as u64).collect();
    let sets = || {
        cover.basis.iter().zip(&share).filter_map(|(c, &x)| match c {
            Column::Set(s) => Some((*s, x)),
            Column::Excess(_) => None,
        })
    };
    let total: u64 = sets().map(|(_, x)| x).sum();
    let covered = (0..n).all(|v| sets().filter(|(s, _)| s.has(v)).map(|(_, x)| x).sum::<u64>() >= scale);
    let fair = heaviest_independent(adj, &price, scale, &mut { u64::MAX })?.is_none();
    (covered && fair && total == price.iter().sum()).then_some((total, scale))
}

/// Least whole number that turns all these into whole numbers, up to rounding errors.
fn common_denominator(values: impl Iterator<Item = f64>) -> Option<u64> {
    /// Larger products of whole numbers and rounded ones have too few correct digits.
    const MOST: f64 = 1e9;
    let mut scale = 1.0;
    for x in values {
        // Continued fraction of the scaled value, until its denominator fits.
        let target = x * scale;
        let (mut q, mut previous, mut rest) = (1.0, 0.0, target);
        while (target * q - (target * q).round()).abs() > 1e-6 {
            rest = 1.0 / (rest - rest.floor());
            (q, previous) = (rest.floor() * q + previous, q);
            if (q * scale).is_nan() || q * scale > MOST {
                return None;
            }
        }
        scale *= q;
    }
    Some(scale as u64)
}

/// Largest of the fractions that `f` gives for the components, zero for no vertices.
fn largest_ratio(s: &Structure, f: impl Fn(&Structure) -> Option<Ratio>) -> Value {
    let mut most = (0, 1);
    for comp in s.components() {
        if comp.len() > MAX_CAPACITY {
            return Value::TooLarge;
        }
        let Some(x) = f(&s.induced(&comp)) else { return Value::TooLarge };
        if below(most, x) {
            most = x;
        }
    }
    Value::Num(most.0 as f64 / most.1 as f64)
}

fn fractional_chromatic_number(s: &Structure, _: &[Arg]) -> Value {
    largest_ratio(s, |part| with_set_type!(part.n, B => fractional(&core(&rows::<B>(part), 0))))
}

fn circular_chromatic_number(s: &Structure, _: &[Arg]) -> Value {
    largest_ratio(s, |part| with_set_type!(part.n, B => circular(&core(&rows::<B>(part), 0))))
}

/// The circular chromatic number of a connected graph.
///
/// It is a fraction `p / q` with `p` at most the number of vertices and `q` at most the
/// independence number, lies above `k - 1` and not above `k` for the chromatic number `k`, and is
/// not below the fractional one. If the graph has a circular coloring for one fraction, it has one for all
/// larger ones.
fn circular<B: Bits>(adj: &[B]) -> Option<Ratio> {
    let n = adj.len();
    let k = chromatic(adj, 1, n) as u64;
    let whole = (k, 1);
    if k <= 2 {
        return Some(whole);
    }
    let least = fractional(adj).unwrap_or((k - 1, 1));
    let widest = heaviest_independent(adj, &vec![1; n], 0, &mut { u64::MAX })??.0;
    let mut fractions: Vec<Ratio> = (2..=widest)
        .flat_map(|q| ((k - 1) * q + 1..(k * q).min(n as u64 + 1)).map(move |p| (p, q)))
        .filter(|&(p, q)| gcd(p, q) == 1 && !below((p, q), least))
        .collect();
    fractions.sort_by(|&(a, b), &(c, d)| (a * d).cmp(&(c * b)));
    // Usually none below `k` works, and then the largest shows it at once.
    let works = |&(p, q): &Ratio| has_circular_coloring(adj, p as usize, q as usize);
    if !fractions.last().is_some_and(works) {
        return Some(whole);
    }
    let (mut low, mut high) = (0, fractions.len() - 1);
    while low < high {
        let middle = (low + high) / 2;
        if works(&fractions[middle]) { high = middle } else { low = middle + 1 }
    }
    Some(fractions[low])
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// Whether the vertices can get places on a circle of `p` places such that neighbors are at least
/// `q` apart. `p` is at most the number of vertices.
fn has_circular_coloring<B: Bits>(adj: &[B], p: usize, q: usize) -> bool {
    let far: Vec<B> =
        (0..p).map(|x| (q..=p - q).fold(B::ZERO, |acc, d| acc | B::bit((x + d) % p))).collect();
    let mut places = vec![B::first(p); adj.len()];
    // Turning the circle puts any one vertex anywhere, and turning it over puts another one in
    // the first half.
    let mut order: Vec<usize> = (0..adj.len()).collect();
    order.sort_by_key(|&v| std::cmp::Reverse(adj[v].count_ones()));
    places[order[0]] = B::bit(0);
    places[order[1]] = B::first(p / 2 + 1);
    let mut stack = vec![(places, B::first(adj.len()))];
    while let Some((mut places, mut rest)) = stack.pop() {
        if !spread(adj, &far, &mut places) {
            continue;
        }
        members(rest).filter(|&v| places[v].count_ones() == 1).for_each(|v| rest &= !B::bit(v));
        let hardest = members(rest).min_by_key(|&v| (places[v].count_ones(), !(adj[v] & rest).count_ones()));
        let Some(v) = hardest else { return true };
        for x in members(places[v]) {
            let mut next = places.clone();
            next[v] = B::bit(x);
            stack.push((next, rest));
        }
    }
    false
}

/// Drop every place of a vertex for which some neighbor has no place left. False if none remain.
fn spread<B: Bits>(adj: &[B], far: &[B], places: &mut [B]) -> bool {
    let mut open = B::first(adj.len());
    while open != B::ZERO {
        let v = open.trailing_zeros() as usize;
        open.clear_lowest();
        // Many places leave room everywhere: only an arc shorter than `q` rules something out.
        let reach = members(places[v]).fold(B::ZERO, |acc, x| acc | far[x]);
        for u in members(adj[v]) {
            let left = places[u] & reach;
            if left != places[u] {
                if left == B::ZERO {
                    return false;
                }
                places[u] = left;
                open |= B::bit(u);
            }
        }
    }
    true
}

fn acyclic_chromatic_number(s: &Structure, _: &[Arg]) -> Value {
    most_over_components!(s, acyclic)
}

/// Least number of colors in a proper coloring of a connected graph where any two colors induce a
/// forest.
fn acyclic<B: Bits>(adj: &[B]) -> usize {
    // A vertex whose neighbors are all joined lies on no two-colored cycle, so it can be colored
    // last if there is a color more than it has neighbors.
    let mut alive = B::first(adj.len());
    let mut low = 1;
    while let Some(v) = members(alive).find(|&v| {
        let near = adj[v] & alive;
        members(near).all(|u| near & !adj[u] == B::bit(u))
    }) {
        low = low.max((adj[v] & alive).count_ones() as usize + 1);
        alive &= !B::bit(v);
    }
    let adj = induced(adj, alive);
    let n = adj.len();
    if n == 0 {
        return low;
    }
    let edges = adj.iter().map(|row| row.count_ones() as usize).sum::<usize>() / 2;
    // Two classes with `a` and `b` vertices have at most `a + b - 1` edges between them.
    low = low.max(large_clique(&adj, n));
    while low < n && (low - 1) * n < edges + low * (low - 1) / 2 {
        low += 1;
    }
    (low..n).find(|&k| has_acyclic_coloring(&adj, k)).unwrap_or(n.max(low))
}

fn has_acyclic_coloring<B: Bits>(adj: &[B], k: usize) -> bool {
    let n = adj.len();
    let mut stack = vec![(Vec::<B>::new(), B::first(n))];
    while let Some((classes, rest)) = stack.pop() {
        // Whether `v` can join a class: no path in two colors joins two of its neighbors.
        let fits = |v: usize, c: usize| {
            adj[v] & classes[c] == B::ZERO
                && classes.iter().enumerate().all(|(d, &other)| {
                    let mut near = adj[v] & other;
                    if d == c || near == B::ZERO {
                        return true;
                    }
                    let pair = classes[c] | other;
                    while near.without_lowest() != B::ZERO {
                        let mut reached = B::bit(near.trailing_zeros() as usize);
                        let mut layer = reached;
                        near.clear_lowest();
                        while layer != B::ZERO {
                            layer = members(layer).fold(B::ZERO, |acc, u| acc | adj[u]) & pair & !reached;
                            reached |= layer;
                            if reached & near != B::ZERO {
                                return false;
                            }
                        }
                    }
                    true
                })
        };
        let mut hardest: Option<(usize, usize, usize, Vec<usize>)> = None;
        for v in members(rest) {
            let ways: Vec<usize> = (0..classes.len()).filter(|&c| fits(v, c)).collect();
            let count = ways.len() + usize::from(classes.len() < k);
            let degree = (adj[v] & rest).count_ones() as usize;
            if hardest.as_ref().is_none_or(|h| (count, n - degree) < (h.0, h.1)) {
                hardest = Some((count, n - degree, v, ways));
            }
            if count == 0 {
                break;
            }
        }
        let Some((_, _, v, ways)) = hardest else { return true };
        let rest = rest & !B::bit(v);
        if classes.len() < k {
            let mut next = classes.clone();
            next.push(B::bit(v));
            stack.push((next, rest));
        }
        for c in ways {
            let mut next = classes.clone();
            next[c] |= B::bit(v);
            stack.push((next, rest));
        }
    }
    false
}

fn labeling_span(s: &Structure, _: &[Arg]) -> Value {
    most_over_components!(s, span)
}

/// Least largest label from 0 on when neighbors get labels at least 2 apart and vertices at
/// distance 2 different ones, for a connected graph.
///
/// Take the sets of vertices with equal labels, which are pairwise at distance 3 or more, in the
/// order of their labels. A step between two sets with an edge between them skips a label. So `k`
/// sets need `k + c - 2` if `c` is the least number of paths that cover them all and step only
/// between sets without an edge. The span is the least such number over all partitions into sets of that kind.
/// Dense graphs have few of these partitions, and for others a search by labels is faster.
fn span<B: Bits>(adj: &[B]) -> usize {
    const FEW: usize = 200;
    let n = adj.len();
    if n == 1 {
        return 0;
    }
    let near: Vec<B> = adj.iter().map(|&row| members(row).fold(row, |acc, u| acc | adj[u])).collect();
    let second: Vec<B> = (0..n).map(|v| near[v] & !adj[v] & !B::bit(v)).collect();
    // All labels different.
    let paths = fewest_paths_in_complement(adj);
    let mut best = n + paths - 2;
    // If one path is not enough, equal labels cannot do better (Georges, Mauro and Whittlesey).
    if paths >= 2 {
        return best;
    }
    if let Some(partitions) = far_partitions(&near, FEW) {
        for sets in partitions {
            if sets.len() <= best {
                let touches = |a: B, b: B| members(a).any(|v| adj[v] & b != B::ZERO);
                let touched = |a: B| (0..sets.len()).filter(|&j| touches(a, sets[j])).fold(B::ZERO, |acc, j| acc | B::bit(j));
                let quotient: Vec<B> = sets.iter().map(|&a| touched(a)).collect();
                best = best.min(sets.len() + fewest_paths_in_complement(&quotient) - 2);
            }
        }
        return best;
    }
    let square: Vec<B> = (0..n).map(|v| near[v] & !B::bit(v)).collect();
    let most = adj.iter().map(|row| row.count_ones() as usize).max().unwrap_or(0);
    // A clique needs labels two apart.
    let low = (chromatic(&square, 1, n) - 1).max(most + 1).max(2 * (large_clique(adj, n) - 1));
    (low..best).find(|&top| has_labeling(adj, &second, top)).unwrap_or(best)
}

/// All partitions of the vertices into sets without two members that are `near`, or `None` if
/// there are more than `most`.
fn far_partitions<B: Bits>(near: &[B], most: usize) -> Option<Vec<Vec<B>>> {
    let mut out: Vec<Vec<B>> = vec![Vec::new()];
    for (v, &row) in near.iter().enumerate() {
        for i in 0..out.len() {
            for c in (0..out[i].len()).filter(|&c| out[i][c] & row == B::ZERO).collect::<Vec<_>>() {
                let mut with = out[i].clone();
                with[c] |= B::bit(v);
                out.push(with);
            }
            out[i].push(B::bit(v));
        }
        if out.len() > most {
            return None;
        }
    }
    Some(out)
}

/// Fewest disjoint paths that cover all vertices of the complement.
fn fewest_paths_in_complement<B: Bits>(adj: &[B]) -> usize {
    let n = adj.len();
    let other: Vec<B> = (0..n).map(|v| B::first(n) & !adj[v] & !B::bit(v)).collect();
    let mut rest = B::first(n);
    let mut total = 0;
    while rest != B::ZERO {
        let mut part = B::bit(rest.trailing_zeros() as usize);
        let mut layer = part;
        while layer != B::ZERO {
            layer = members(layer).fold(B::ZERO, |acc, v| acc | other[v]) & !part;
            part |= layer;
        }
        rest &= !part;
        let piece = induced(&other, part);
        // Vertices with one neighbor are ends of paths.
        let ends = piece.iter().filter(|row| row.count_ones() == 1).count();
        // Pairwise unjoined vertices follow each other on a path only with another vertex between.
        let apart: Vec<B> = (0..piece.len()).map(|v| B::first(piece.len()) & !piece[v] & !B::bit(v)).collect();
        let unjoined = (2 * large_clique(&apart, piece.len())).saturating_sub(piece.len());
        // `c` paths become one cycle through `c` new vertices that are joined to everything.
        let joined = |c: usize| {
            let size = piece.len() + c;
            with_set_type!(size, W => {
                let mut g = Graph::<W>::empty(size);
                for v in 0..size {
                    for u in v + 1..size {
                        if u >= piece.len() || piece[v].has(u) {
                            g.add_edge(v, u);
                        }
                    }
                }
                crate::props::topology::is_hamiltonian(&g).is_some()
            })
        };
        total += (ends.div_ceil(2).max(unjoined).max(1)..piece.len()).find(|&c| joined(c)).unwrap_or(piece.len());
    }
    total
}

fn has_labeling<B: Bits>(adj: &[B], second: &[B], top: usize) -> bool {
    let n = adj.len();
    let all = B::first(top + 1);
    let around = |x: usize| (x.saturating_sub(1)..=(x + 1).min(top)).fold(B::ZERO, |acc, y| acc | B::bit(y));
    let far: Vec<B> = (0..=top).map(|x| all & !around(x)).collect();
    let mut labels = vec![all; n];
    // Turning all labels around gives a labeling again.
    let first = (0..n).max_by_key(|&v| adj[v].count_ones()).unwrap_or(0);
    labels[first] = B::first(top / 2 + 1);
    let mut stack = vec![(labels, B::first(n))];
    'next: while let Some((mut labels, mut rest)) = stack.pop() {
        loop {
            if !spread(adj, &far, &mut labels) {
                continue 'next;
            }
            let Some(v) = members(rest).find(|&v| labels[v].count_ones() == 1) else { break };
            rest &= !B::bit(v);
            let label = labels[v];
            for u in members(second[v]) {
                labels[u] &= !label;
                if labels[u] == B::ZERO {
                    continue 'next;
                }
            }
        }
        let hardest = members(rest).min_by_key(|&v| (labels[v].count_ones(), !(second[v] & rest).count_ones()));
        let Some(v) = hardest else { return true };
        // Labels at the ends rule out fewer others, so they are tried first.
        let mut order: Vec<usize> = members(labels[v]).collect();
        order.sort_by_key(|&x| x.min(top - x));
        for x in order.into_iter().rev() {
            let mut next = labels.clone();
            next[v] = B::bit(x);
            stack.push((next, rest));
        }
    }
    false
}

/// The Lovász number. On bipartite graphs it is the independence number; on others it is found
/// numerically between two proved bounds.
fn lovasz_theta(s: &Structure, _: &[Arg]) -> Value {
    let (mut low, mut high) = (0.0, 0.0);
    for comp in s.components() {
        let part = s.induced(&comp);
        if part.n <= MAX_CAPACITY {
            let exact = with_set_type!(part.n, B => {
                let g = part.to_graph::<B>();
                g.is_bipartite().then(|| part.n - crate::props::invariants::max_matching_size(&g))
            });
            if let Some(x) = exact {
                low += x as f64;
                high += x as f64;
                continue;
            }
        }
        let edges: Vec<(usize, usize)> =
            part.cells.iter().map(|c| (c.ends[0] as usize, c.ends[1] as usize)).collect();
        if part.n + edges.len() > 10_000 {
            return Value::TooLarge;
        }
        // Going fast sometimes ends in rounding errors near the boundary; then slower steps help.
        let (mut a, mut b) = (0.0f64, f64::INFINITY);
        for speed in [4.0, 1.5, 1.0] {
            if b - a > 1e-8 {
                let (x, y) = theta_bounds(part.n, &edges, speed);
                (a, b) = (a.max(x), b.min(y));
            }
        }
        low += a;
        high += b;
    }
    if high - low > 1e-7 * f64::max(1.0, high) {
        return Value::TooLarge;
    }
    // A whole number in reach is as good as any other value, and usually the right one.
    let middle: f64 = (low + high) / 2.0;
    Value::Num(if (middle.round() - middle).abs() <= high - low { middle.round() } else { middle })
}

type Matrix = Vec<Vec<f64>>;

/// Lower triangle `L` with `L * L^T = a`, or `None` if `a` is not positive definite.
fn cholesky(a: &Matrix) -> Option<Matrix> {
    let mut l: Matrix = Vec::with_capacity(a.len());
    for (i, row) in a.iter().enumerate() {
        let mut new = vec![0.0; a.len()];
        for j in 0..=i {
            let below = if j < i { &l[j] } else { &new };
            let x = row[j] - new[..j].iter().zip(&below[..j]).map(|(a, b)| a * b).sum::<f64>();
            if i == j {
                if x <= 0.0 || x.is_nan() {
                    return None;
                }
                new[i] = x.sqrt();
            } else {
                new[j] = x / l[j][j];
            }
        }
        l.push(new);
    }
    Some(l)
}

fn solve(l: &Matrix, b: &[f64]) -> Vec<f64> {
    let n = b.len();
    let mut x = b.to_vec();
    for i in 0..n {
        x[i] = (x[i] - l[i][..i].iter().zip(&x).map(|(a, b)| a * b).sum::<f64>()) / l[i][i];
    }
    for i in (0..n).rev() {
        x[i] /= l[i][i];
        let xi = x[i];
        x[..i].iter_mut().zip(&l[i]).for_each(|(a, b)| *a -= b * xi);
    }
    x
}

fn inverse(l: &Matrix) -> Matrix {
    let n = l.len();
    (0..n).map(|i| solve(l, &(0..n).map(|j| f64::from(i == j)).collect::<Vec<_>>())).collect()
}

/// `a * b` for symmetric `b`.
fn product(a: &Matrix, b: &Matrix) -> Matrix {
    let dot = |x: &Vec<f64>, y: &Vec<f64>| x.iter().zip(y).map(|(a, b)| a * b).sum();
    a.iter().map(|x| b.iter().map(|y| dot(x, y)).collect()).collect()
}

/// `x + step * d` for the largest step that keeps the matrix safely positive definite.
fn advance(x: &Matrix, d: &Matrix) -> (f64, Matrix) {
    let mut step = 1.0;
    loop {
        let at = |t: f64| -> Matrix {
            x.iter().zip(d).map(|(a, b)| a.iter().zip(b).map(|(a, b)| a + t * b).collect()).collect()
        };
        if step < 1e-9 {
            return (0.0, x.clone());
        }
        if cholesky(&at(step)).is_some() {
            // A full step inside needs no distance from the boundary.
            let safe = if step == 1.0 && cholesky(&at(1.05)).is_some() { 1.0 } else { 0.95 * step };
            return (safe, at(safe));
        }
        step *= 0.8;
    }
}

/// Remove what rounding errors left at the edges, and scale the trace to 1.
fn with_exact_constraints(x: &Matrix, edges: &[(usize, usize)]) -> Matrix {
    let trace: f64 = (0..x.len()).map(|i| x[i][i]).sum();
    let mut out: Matrix = x.iter().map(|row| row.iter().map(|w| w / trace).collect()).collect();
    for &(a, b) in edges {
        out[a][b] = 0.0;
        out[b][a] = 0.0;
    }
    out
}

/// Lower and upper bounds on the Lovász number of a connected graph, normally very close.
///
/// It is the largest sum of entries of a positive semidefinite matrix `X` with trace 1 and zeros at
/// the edges, and also the least `t` for which `t I + Y - J` is positive semidefinite for some `Y`
/// that is zero outside the edges. An interior point method finds both matrices. The bounds then come
/// from repairing them: what is wrong with `X` is fixed by adding a multiple of the identity, and
/// `t` is computed from `Y` as an eigenvalue. Larger `speed` aims farther ahead in each step.
fn theta_bounds(n: usize, edges: &[(usize, usize)], speed: f64) -> (f64, f64) {
    let m = edges.len();
    if m == n * (n - 1) / 2 {
        return (1.0, 1.0);
    }
    let size = n as f64;
    let (mut low, mut high) = (0.0f64, size);
    let mut x: Matrix = (0..n).map(|i| (0..n).map(|j| if i == j { 1.0 / size } else { 0.0 }).collect()).collect();
    let mut t = 1.1 * size + 1.0;
    let mut y = vec![0.0; m];
    let slack = |t: f64, y: &[f64], j: f64| {
        let mut z: Matrix = (0..n).map(|a| (0..n).map(|b| if a == b { t - j } else { -j }).collect()).collect();
        for (&(a, b), w) in edges.iter().zip(y) {
            z[a][b] += w;
            z[b][a] += w;
        }
        z
    };
    let mut z = slack(t, &y, 1.0);
    let inner = |a: &Matrix, b: &Matrix| -> f64 { a.iter().flatten().zip(b.iter().flatten()).map(|(a, b)| a * b).sum() };
    let mut mu = inner(&x, &z) / (2.0 * size);
    for _ in 0..100 {
        let gap = inner(&x, &z);
        if gap < 1e-5 * t {
            // The last steps gain little or do harm, so the best bounds of all are kept.
            let negative: Matrix = slack(0.0, &y, 1.0).iter().map(|row| row.iter().map(|w| -w).collect()).collect();
            let (a, b) = proved_bounds(&x, &negative, edges);
            (low, high) = (low.max(a), high.min(b));
            if gap < 1e-11 * t || high - low < 1e-9 {
                break;
            }
        }
        let Some(l) = cholesky(&z) else { break };
        let zi = inverse(&l);
        let zx = product(&zi, &x);
        // The equations for the change of `t` and `y` that keeps the constraints on `X`.
        let mut system = vec![vec![0.0; m + 1]; m + 1];
        system[0][0] = (0..n).map(|i| zx[i][i]).sum();
        for (e, &(a, b)) in edges.iter().enumerate() {
            system[e + 1][0] = zx[a][b] + zx[b][a];
            for (f, &(c, d)) in edges[..=e].iter().enumerate() {
                system[e + 1][f + 1] = zi[b][c] * x[d][a] + zi[b][d] * x[c][a] + zi[a][c] * x[d][b] + zi[a][d] * x[c][b];
            }
        }
        let trace: f64 = (0..n).map(|i| zi[i][i]).sum();
        let mut right = vec![mu * trace - 1.0];
        right.extend(edges.iter().map(|&(a, b)| 2.0 * mu * zi[a][b]));
        // Close to the end the equations are nearly dependent, so the solution needs polish.
        let Some(l) = cholesky(&system).or_else(|| {
            (0..=m).for_each(|i| system[i][i] *= 1.0 + 1e-13);
            cholesky(&system)
        }) else {
            break;
        };
        let mut change = solve(&l, &right);
        for _ in 0..2 {
            let mut error = right.clone();
            for i in 0..=m {
                for j in 0..i {
                    error[i] -= system[i][j] * change[j];
                    error[j] -= system[i][j] * change[i];
                }
                error[i] -= system[i][i] * change[i];
            }
            change.iter_mut().zip(solve(&l, &error)).for_each(|(a, b)| *a += b);
        }
        let dz = slack(change[0], &change[1..], 0.0);
        let bend = product(&product(&zi, &dz), &x);
        let dx: Matrix = (0..n)
            .map(|i| (0..n).map(|j| mu * zi[i][j] - x[i][j] - (bend[i][j] + bend[j][i]) / 2.0).collect())
            .collect();
        let (step_x, next_x) = advance(&x, &dx);
        let (step_z, _) = advance(&z, &dz);
        if step_x == 0.0 && step_z == 0.0 {
            break;
        }
        x = next_x;
        let exact = with_exact_constraints(&x, edges);
        if cholesky(&exact).is_some() {
            x = exact;
        }
        t += step_z * change[0];
        y.iter_mut().zip(&change[1..]).for_each(|(a, b)| *a += step_z * b);
        z = slack(t, &y, 1.0);
        mu = inner(&x, &z) / (2.0 * size);
        if step_x + step_z > 1.8 {
            mu /= speed;
        }
    }
    (low, high)
}

/// The two bounds that `x` and `y` prove.
fn proved_bounds(x: &Matrix, y: &Matrix, edges: &[(usize, usize)]) -> (f64, f64) {
    let n = x.len();
    let size = n as f64;
    // Eigenvalues are off by a few units in the last place of the largest one.
    let doubt = |scale: f64| scale * size * 1e-15;
    let spectrum = crate::props::spectral::symmetric_eigenvalues(y);
    let high = spectrum[0] + doubt(spectrum[0].abs().max(spectrum[n - 1].abs()));
    let x = with_exact_constraints(x, edges);
    let least = crate::props::spectral::symmetric_eigenvalues(&x)[n - 1];
    let shift = (doubt(1.0) - least).max(0.0);
    let sum: f64 = x.iter().flatten().sum::<f64>() + shift * size;
    let trace: f64 = (0..n).map(|i| x[i][i]).sum::<f64>() + shift * size;
    (sum / trace, high)
}

/// Best excess of edges inside groups over what the degrees predict, over all partitions.
///
/// With `m` edges, putting `u` and `v` in one group is worth `2m A(u,v) - d(u) d(v)`, a whole
/// number, and the best sum of these gives the modularity.
fn max_modularity(s: &Structure, _: &[Arg]) -> Value {
    let twice = 2 * s.cells.len() as i64;
    if twice == 0 {
        return Value::Undefined;
    }
    let nbrs = s.neighbors();
    // Isolated vertices are worth nothing anywhere. Each of the others comes right before those
    // that it has most edges to, so that the bounds see its choices early.
    let mut placed = vec![false; s.n];
    let mut order = Vec::new();
    let mut ties = vec![0; s.n];
    while let Some(v) = (0..s.n).filter(|&v| !placed[v] && !nbrs[v].is_empty()).max_by_key(|&v| (ties[v], nbrs[v].len())) {
        placed[v] = true;
        order.push(v);
        nbrs[v].iter().for_each(|&u| ties[u] += 1);
    }
    order.reverse();
    let worth: Vec<Vec<i64>> = order
        .iter()
        .map(|&u| {
            let mut row: Vec<i64> = order.iter().map(|&v| -((nbrs[u].len() * nbrs[v].len()) as i64)).collect();
            row.iter_mut().zip(&order).filter(|(_, v)| nbrs[u].binary_search(v).is_ok()).for_each(|(x, _)| *x += twice);
            row
        })
        .collect();
    let squares: i64 = nbrs.iter().map(|row| (row.len() * row.len()) as i64).sum();
    Value::Num((2 * best_partition(&worth) - squares) as f64 / (twice as f64 * twice as f64))
}

/// Largest sum of `worth[u][v]` over the pairs in one group, over all partitions.
///
/// Solves the problem for the last vertices first, one more each time. The earlier answers say what
/// the vertices without a group can still gain among themselves.
fn best_partition(worth: &[Vec<i64>]) -> i64 {
    struct Level {
        /// Groups to try for this vertex, from the back. The number of groups means a new one.
        todo: Vec<usize>,
        groups: usize,
        sum: i64,
        current: Option<usize>,
    }
    let n = worth.len();
    // Two vertices with the same worth to all others can swap, so the later one never needs to
    // be in an earlier group.
    let alike = |u: usize, v: usize| (0..n).all(|w| w == u || w == v || worth[u][w] == worth[v][w]);
    let twin: Vec<Option<usize>> = (0..n).map(|v| (0..v).rev().find(|&u| alike(u, v))).collect();
    let mut rest = vec![0i64; n + 1];
    // What each vertex is worth to each group.
    let mut gain = vec![vec![0i64; n]; n + 1];
    for start in (0..n).rev() {
        let mut best = rest[start + 1];
        let mut stack = vec![Level { todo: vec![0], groups: 0, sum: 0, current: None }];
        while !stack.is_empty() {
            let depth = start + stack.len() - 1;
            let level = &mut stack[depth - start];
            if let Some(c) = level.current.take() {
                gain[c].iter_mut().zip(&worth[depth]).for_each(|(g, w)| *g -= w);
            }
            let Some(c) = level.todo.pop() else {
                stack.pop();
                continue;
            };
            let sum = level.sum + gain[c][depth];
            let groups = level.groups.max(c + 1);
            best = best.max(sum);
            let next = depth + 1;
            if next == n {
                continue;
            }
            level.current = Some(c);
            gain[c].iter_mut().zip(&worth[depth]).for_each(|(g, w)| *g += w);
            let most = |u: usize| gain[..groups].iter().map(|g| g[u]).max().unwrap_or(0).max(0);
            // Only the subproblem from `start` is new; `rest` covers all later ones.
            let bound = sum + rest[next] + (next..n).map(most).sum::<i64>();
            let first = twin[next].filter(|&u| u >= start).and_then(|u| stack[u - start].current).unwrap_or(0);
            let mut todo: Vec<usize> = if bound > best { (first..=groups).collect() } else { Vec::new() };
            todo.sort_by_key(|&c| gain[c][next]);
            stack.push(Level { todo, groups, sum, current: None });
        }
        rest[start] = best;
    }
    rest[0]
}

pub const PARAMETERS: &[Parameter] = &[
    entry(
        "square_chromatic_number",
        109,
        "Square Chromatic Number",
        "Coloring",
        Cost::Low,
        square_chromatic_number,
        "Fewest colors such that vertices at distance 1 or 2 differ.",
    ),
    entry(
        "strong_chromatic_index",
        108,
        "Strong Chromatic Index",
        "Coloring",
        Cost::High,
        strong_chromatic_index,
        "Fewest edge colors such that two edges with the same color neither touch nor are joined by an edge.",
    ),
    entry(
        "total_chromatic_number",
        100,
        "Total Chromatic Number",
        "Coloring",
        Cost::High,
        total_chromatic_number,
        "Fewest colors for vertices and edges together such that adjacent or incident ones differ.",
    ),
    entry(
        "fractional_chromatic_number",
        104,
        "Fractional Chromatic Number",
        "Coloring",
        Cost::Low,
        fractional_chromatic_number,
        "Least total weight of independent sets that covers every vertex with weight 1.",
    ),
    entry(
        "circular_chromatic_number",
        106,
        "Circular Chromatic Number",
        "Coloring",
        Cost::High,
        circular_chromatic_number,
        "Length of the shortest circle on which adjacent vertices can stay at distance 1 or more.",
    ),
    entry(
        "acyclic_chromatic_number",
        107,
        "Acyclic Chromatic Number",
        "Coloring",
        Cost::High,
        acyclic_chromatic_number,
        "Fewest colors in a proper coloring where every cycle has three colors or more.",
    ),
    entry(
        "l21_labeling_span",
        113,
        "L(2,1)-Labeling Span",
        "Coloring",
        Cost::High,
        labeling_span,
        "Least largest label from 0 on when neighbors get labels 2 or more apart and vertices at distance 2 different ones.",
    ),
    entry(
        "lovasz_theta",
        67,
        "Lovász Theta",
        "Coloring",
        Cost::High,
        lovasz_theta,
        "Semidefinite bound between the independence number and the clique cover number, to about 7 digits.",
    ),
    entry(
        "max_modularity",
        207,
        "Maximum Modularity",
        "Structure",
        Cost::High,
        max_modularity,
        "Best excess of edges inside groups over chance, over all partitions into groups; undefined without edges.",
    ),
];

#[cfg(test)]
mod tests {
    use super::super::functor::named_graph;
    use super::super::minimum::tests::{random_graphs, value};
    use super::*;

    /// Whether some list of `n` numbers below `k`, where a new number is at most `fresh` above the
    /// largest before it, satisfies `ok` at every step.
    fn some_labels(n: usize, k: usize, fresh: usize, ok: &dyn Fn(&[usize]) -> bool) -> bool {
        fn go(list: &mut Vec<usize>, n: usize, k: usize, fresh: usize, ok: &dyn Fn(&[usize]) -> bool) -> bool {
            if list.len() == n {
                return true;
            }
            let end = list.iter().max().map_or(0, |m| m + 1) + fresh;
            for x in 0..end.min(k) {
                list.push(x);
                if ok(list) && go(list, n, k, fresh, ok) {
                    return true;
                }
                list.pop();
            }
            false
        }
        go(&mut Vec::new(), n, k, fresh, ok)
    }

    fn fewest(n: usize, ok: &dyn Fn(&[usize]) -> bool) -> Value {
        Value::Num((0..=n).find(|&k| some_labels(n, k, 1, ok)).unwrap() as f64)
    }

    #[test]
    fn colorings_match_plain_search() {
        for g in random_graphs(7, 14) {
            let square = Functor::Square.apply(&g).unwrap();
            let line = Functor::Square.apply(&Functor::Line.apply(&g).unwrap()).unwrap();
            let total = Functor::Total.apply(&g).unwrap();
            for (h, found) in [
                (&square, square_chromatic_number(&g, &[])),
                (&line, strong_chromatic_index(&g, &[])),
                (&total, total_chromatic_number(&g, &[])),
            ] {
                let plain = crate::props::cliques::chromatic_number(&h.to_graph::<u128>());
                assert_eq!(found, Value::Num(plain as f64), "{g:?}");
            }
        }
    }

    #[test]
    fn acyclic_colorings_and_labelings_match_plain_search() {
        for g in random_graphs(8, 14) {
            let adj = rows::<u128>(&g);
            let forest = |list: &[usize]| {
                let v = list.len() - 1;
                let near: Vec<usize> = members(adj[v]).filter(|&u| u < v).collect();
                near.iter().all(|&u| list[u] != list[v])
                    && (0..g.n).all(|c| {
                        // Remove vertices of degree 0 and 1 until none are left.
                        let mut set = (0..=v).filter(|&u| list[u] == c || list[u] == list[v]).fold(0, |a, u| a | 1u128 << u);
                        while let Some(u) = members(set).find(|&u| (adj[u] & set).count_ones() < 2) {
                            set &= !(1 << u);
                        }
                        set == 0
                    })
            };
            assert_eq!(acyclic_chromatic_number(&g, &[]), fewest(g.n, &forest), "{g:?}");
            let apart = |list: &[usize]| {
                let v = list.len() - 1;
                (0..v).all(|u| {
                    let need = if adj[v] >> u & 1 == 1 { 2 } else { usize::from(adj[u] & adj[v] != 0) };
                    list[u].abs_diff(list[v]) >= need
                })
            };
            let labels = (1..).find(|&k| some_labels(g.n, k, k, &apart)).unwrap();
            assert_eq!(labeling_span(&g, &[]), Value::Num(labels as f64 - 1.0), "{g:?}");
        }
    }

    #[test]
    fn a_large_clique_with_a_sparse_part() {
        // K7 and a 4-cycle sharing an edge: the clique goes first and leaves fewer than 7 vertices.
        let clique = |k: usize| (0..k).flat_map(move |u| (u + 1..k).map(move |v| (u, v)));
        let g = Structure::simple(9, clique(7).chain([(0, 7), (7, 8), (8, 1)]).collect::<Vec<_>>());
        assert_eq!(acyclic_chromatic_number(&g, &[]), Value::Num(7.0));
        // K9 with a path of 5 more vertices: the clique alone needs the labels 0, 2, ..., 16.
        let g = Structure::simple(14, clique(9).chain((8..13).map(|v| (v, v + 1))).collect::<Vec<_>>());
        assert_eq!(labeling_span(&g, &[]), Value::Num(16.0));
    }

    #[test]
    fn circular_and_fractional_colorings_match_the_definition() {
        for g in random_graphs(7, 16) {
            let adj = rows::<u128>(&g);
            let mut least = f64::INFINITY;
            for q in 1..=g.n {
                for p in 2 * q..=g.n {
                    let apart = |list: &[usize]| {
                        let v = list.len() - 1;
                        members(adj[v]).filter(|&u| u < v).all(|u| {
                            let d = list[u].abs_diff(list[v]);
                            d >= q && p - d >= q
                        })
                    };
                    if (p as f64 / q as f64) < least && some_labels(g.n, p, p, &apart) {
                        least = p as f64 / q as f64;
                    }
                }
            }
            let least = if g.cells.is_empty() { 1.0 } else { least };
            assert_eq!(circular_chromatic_number(&g, &[]), Value::Num(least), "{g:?}");
        }
        let mycielskian = |g: &Structure| Functor::Mycielskian.apply(g).unwrap();
        let grotzsch = mycielskian(&named_graph("C5").unwrap());
        assert_eq!(fractional_chromatic_number(&grotzsch, &[]), Value::Num(29.0 / 10.0));
        assert_eq!(fractional_chromatic_number(&mycielskian(&grotzsch), &[]), Value::Num(941.0 / 290.0));
        let kneser = Functor::Complement.apply(&Functor::Line.apply(&named_graph("K7").unwrap()).unwrap()).unwrap();
        assert_eq!(fractional_chromatic_number(&kneser, &[]), Value::Num(3.5));
        assert_eq!(value("C9", circular_chromatic_number), Value::Num(9.0 / 4.0));
        assert_eq!(value("Petersen", circular_chromatic_number), Value::Num(3.0));
        assert_eq!(value("Petersen", fractional_chromatic_number), Value::Num(2.5));
    }

    #[test]
    fn known_colorings() {
        // Complete and complete bipartite graphs, where parity decides.
        for (g, total) in [("K1", 1), ("K2", 3), ("K9", 9), ("K10", 11), ("K6_6", 8), ("K5_6", 7), ("C6", 3), ("C7", 4)] {
            assert_eq!(value(g, total_chromatic_number), Value::Num(f64::from(total)), "{g}");
        }
        assert_eq!(value("Petersen", strong_chromatic_index), Value::Num(5.0));
        assert_eq!(value("K4_5", strong_chromatic_index), Value::Num(20.0));
        assert_eq!(value("P1", strong_chromatic_index), Value::Num(0.0));
        assert_eq!(value("K4_4", acyclic_chromatic_number), Value::Num(5.0));
        assert_eq!(value("K5", labeling_span), Value::Num(8.0));
        assert_eq!(value("K3_4", labeling_span), Value::Num(7.0));
        assert_eq!(value("Petersen", labeling_span), Value::Num(9.0));
    }

    #[test]
    fn theta_lies_between_its_neighbors() {
        let near = |v: Value, x: f64| matches!(v, Value::Num(y) if (x - y).abs() < 1e-7);
        assert!(near(value("C5", lovasz_theta), 5f64.sqrt()));
        let angle = std::f64::consts::PI / 9.0;
        assert!(near(value("C9", lovasz_theta), 9.0 * angle.cos() / (1.0 + angle.cos())));
        assert_eq!(value("Petersen", lovasz_theta), Value::Num(4.0));
        assert_eq!(value("K3_4", lovasz_theta), Value::Num(4.0));
        for g in random_graphs(10, 8) {
            let other = Functor::Complement.apply(&g).unwrap();
            let (Value::Num(a), Value::Num(b)) = (lovasz_theta(&g, &[]), lovasz_theta(&other, &[])) else {
                panic!("no value for {g:?}");
            };
            let most = crate::props::cliques::independence_number(&g.to_graph::<u128>()) as f64;
            let Value::Num(cover) = fractional_chromatic_number(&other, &[]) else { panic!() };
            assert!(a >= most - 1e-7 && a <= cover + 1e-7 && a * b >= g.n as f64 - 1e-6, "{g:?}");
        }
    }

    #[test]
    fn modularity_matches_all_partitions() {
        for g in random_graphs(8, 10) {
            let m = g.cells.len() as f64;
            let degree: Vec<f64> = g.neighbors().iter().map(|row| row.len() as f64).collect();
            let best = std::cell::Cell::new(f64::NEG_INFINITY);
            some_labels(g.n, g.n, 1, &|list| {
                if list.len() == g.n {
                    let inside = g.cells.iter().filter(|c| list[c.ends[0] as usize] == list[c.ends[1] as usize]).count();
                    let chance: f64 = (0..g.n)
                        .map(|c| (0..g.n).filter(|&v| list[v] == c).map(|v| degree[v]).sum::<f64>() / (2.0 * m))
                        .map(|x| x * x)
                        .sum();
                    best.set(best.get().max(inside as f64 / m - chance));
                }
                list.len() < g.n
            });
            match max_modularity(&g, &[]) {
                Value::Num(x) => assert!((x - best.get()).abs() < 1e-12, "{g:?}"),
                other => assert!(other == Value::Undefined && g.cells.is_empty()),
            }
        }
    }
}
