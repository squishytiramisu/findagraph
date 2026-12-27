//! The shortest cycle through every vertex.

use super::super::fold::{Algebra, State};
use super::super::local::optimum_on;
use super::super::parameter::{Arg, Value};
use super::super::semiring::Minimize;
use super::super::structure::Structure;
use super::{narrow, pair, square_fits};

/// Cycles through every vertex. The cost is the total weight.
///
/// The chosen edges form paths. A slot is untouched (0), inside a path, or the end of one, and the
/// two ends of a path share a block.
pub struct Tour;

const INSIDE: u16 = 1 << 8;

impl Algebra for Tour {
    const BLOCKS: bool = true;
    const BRANCHING: bool = true;

    fn vertex<const W: usize>(&self, s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        // `extra` is 1 once the cycle is closed.
        if s.extra == 0 {
            emit(s, 0, 0);
        }
    }
    fn cell<const W: usize>(&self, mut s: State<W>, slots: &[u8], label: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
        let (a, b) = (slots[0] as usize, slots[1] as usize);
        let (x, y) = (s.get(a), s.get(b));
        if x == INSIDE || y == INSIDE {
            return;
        }
        match (x, y) {
            (0, 0) => {
                let path = u16::from(s.fresh_block());
                s.set(a, path);
                s.set(b, path);
            }
            (0, path) => {
                s.set(a, path);
                s.set(b, INSIDE);
            }
            (path, 0) => {
                s.set(b, path);
                s.set(a, INSIDE);
            }
            _ => {
                s.set(a, INSIDE);
                s.set(b, INSIDE);
                if x != y {
                    s.union(x as u8, y as u8);
                } else if s.slots().iter().all(|&z| z == INSIDE) {
                    s.extra = 1;
                } else {
                    return;
                }
            }
        }
        emit(s, label, 1);
    }
    fn forget<const W: usize>(&self, s: State<W>, slot: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        if s.get(slot) == INSIDE {
            emit(s, 0, 0);
        }
    }
}

pub fn shortest_hamiltonian_cycle(s: &Structure, _: &[Arg]) -> Value {
    if s.n < 3 || s.components().len() > 1 {
        return Value::Undefined;
    }
    if let Some(term) = narrow(s, 9) {
        return optimum_on(&Tour, &Minimize, s, &term, |x| x.0);
    }
    if !square_fits::<(i64, i64)>(s.n) {
        return Value::TooLarge;
    }
    TourSearch::new(s).solve().map_or(Value::Undefined, |x| Value::Num(x as f64))
}

/// Held and Karp's branch and bound for the cheapest Hamiltonian cycle.
///
/// A cycle through every vertex is a spanning tree of the vertices other than 0, plus two edges at
/// 0, in which every degree is 2. Dropping the last condition gives a bound that is quick to
/// compute, and a price per vertex on degrees above 2 makes it nearly tight. All numbers are
/// whole, so no rounding can cut off the best cycle.
pub struct TourSearch {
    n: usize,
    /// Scaled weights, all at least 0; `NONE` where there is no edge.
    cost: Vec<i64>,
    /// Subtracted from the weight of every edge.
    shift: i64,
    /// Scaled weight of the best cycle so far. Before there is one, more than any cycle can weigh,
    /// so that a bound above it proves that there is none.
    best: i64,
    found: bool,
}

const NONE: i64 = i64::MAX;
/// Scale of the prices, so that they can be finer than the weights.
const SCALE: i64 = 256;
/// Weight reduction that puts an edge before all others.
const FORCED: i64 = 1 << 60;

/// A part of the search: edges that must or must not be used, and the prices found so far.
struct Branch {
    fixed: Vec<(usize, usize, bool)>,
    price: Vec<i64>,
}

#[derive(Clone, Copy, PartialEq)]
enum Use {
    Open,
    Must,
    Never,
}

impl TourSearch {
    pub fn new(s: &Structure) -> Self {
        let n = s.n;
        let shift = s.cells.iter().map(|c| c.label).min().unwrap_or(0);
        let mut cost = vec![NONE; n * n];
        for c in &s.cells {
            let (u, v) = pair(c);
            cost[u * n + v] = (c.label - shift) * SCALE;
            cost[v * n + u] = cost[u * n + v];
        }
        let largest = cost.iter().filter(|&&c| c != NONE).max().map_or(0, |&c| c);
        TourSearch { n, cost, shift, best: largest * n as i64 + SCALE, found: false }
    }

    pub fn solve(mut self) -> Option<i64> {
        self.guess();
        let mut stack = vec![Branch { fixed: Vec::new(), price: vec![0; self.n] }];
        while let Some(branch) = stack.pop() {
            self.explore(branch, &mut stack);
        }
        self.found.then(|| self.best / SCALE + self.shift * self.n as i64)
    }

    /// Improve nearest-neighbor tours by reversing stretches, for a first good cycle.
    fn guess(&mut self) {
        let n = self.n;
        // Missing edges are allowed at a price that a good cycle avoids.
        let missing = self.cost.iter().filter(|&&c| c != NONE).max().map_or(1, |&c| c * 4 + SCALE);
        let at = |u: usize, v: usize| if self.cost[u * n + v] == NONE { missing } else { self.cost[u * n + v] };
        let mut best = None;
        for start in 0..n.min(8) {
            let mut tour = vec![start];
            let mut left: Vec<usize> = (0..n).filter(|&v| v != start).collect();
            while !left.is_empty() {
                let u = tour[tour.len() - 1];
                let i = (0..left.len()).min_by_key(|&i| at(u, left[i])).unwrap_or(0);
                tour.push(left.swap_remove(i));
            }
            let mut improved = true;
            while improved {
                improved = false;
                for i in 0..n - 1 {
                    for j in i + 2..n {
                        let (a, b, c, d) = (tour[i], tour[i + 1], tour[j], tour[(j + 1) % n]);
                        if a != d && at(a, c) + at(b, d) < at(a, b) + at(c, d) {
                            tour[i + 1..=j].reverse();
                            improved = true;
                        }
                    }
                }
            }
            let edges = || (0..n).map(|i| (tour[i], tour[(i + 1) % n]));
            if edges().all(|(u, v)| self.cost[u * n + v] != NONE) {
                let length = edges().map(|(u, v)| at(u, v)).sum();
                best = Some(best.map_or(length, |b: i64| b.min(length)));
            }
        }
        if let Some(best) = best {
            self.best = best;
            self.found = true;
        }
    }

    /// What the fixed edges imply for the others: two edges per vertex, no more and no less.
    fn propagate(&self, fixed: &[(usize, usize, bool)]) -> Option<Vec<Use>> {
        let n = self.n;
        let mut state: Vec<Use> =
            self.cost.iter().map(|&c| if c == NONE { Use::Never } else { Use::Open }).collect();
        for &(u, v, used) in fixed {
            let to = if used { Use::Must } else { Use::Never };
            state[u * n + v] = to;
            state[v * n + u] = to;
        }
        let mut todo: Vec<usize> = (0..n).collect();
        while let Some(u) = todo.pop() {
            let row = &state[u * n..(u + 1) * n];
            let must = row.iter().filter(|&&x| x == Use::Must).count();
            let open = row.iter().filter(|&&x| x == Use::Open).count();
            if must > 2 || must + open < 2 {
                return None;
            }
            let to = match (must, must + open) {
                (_, _) if open == 0 => continue,
                (2, _) => Use::Never,
                (_, 2) => Use::Must,
                _ => continue,
            };
            for v in 0..n {
                if state[u * n + v] == Use::Open {
                    state[u * n + v] = to;
                    state[v * n + u] = to;
                    todo.push(v);
                }
            }
        }
        Some(state)
    }

    /// Whether no cycle of scaled weight at least `bound` beats the best one.
    fn hopeless(&self, bound: i64) -> bool {
        bound > self.best - SCALE
    }

    fn explore(&mut self, branch: Branch, stack: &mut Vec<Branch>) {
        let n = self.n;
        let Some(state) = self.propagate(&branch.fixed) else { return };
        let required = state.iter().filter(|&&x| x == Use::Must).count() / 2;
        let mut price = branch.price;
        // The best bound, with its prices and tree.
        let mut top = (i64::MIN, Vec::new(), Vec::new());
        let rounds = if branch.fixed.is_empty() { 40 + 4 * n } else { 12 + n / 2 };
        for round in 0..rounds {
            let Some(tree) = self.one_tree(&state, &price) else { return };
            if tree.iter().filter(|&&(u, v)| state[u * n + v] == Use::Must).count() < required {
                // The required edges close a cycle too early.
                return;
            }
            let mut degree = vec![0i64; n];
            tree.iter().for_each(|&(u, v)| {
                degree[u] += 1;
                degree[v] += 1;
            });
            let real: i64 = tree.iter().map(|&(u, v)| self.cost[u * n + v]).sum();
            let bound = real + (0..n).map(|v| price[v] * (degree[v] - 2)).sum::<i64>();
            if self.hopeless(bound) {
                return;
            }
            let excess: i64 = degree.iter().map(|d| (d - 2) * (d - 2)).sum();
            if excess == 0 {
                self.best = real;
                self.found = true;
                return;
            }
            let gap = (self.best - bound) as f64;
            let step = 2.0 * (1.0 - round as f64 / rounds as f64) * gap / excess as f64;
            if bound > top.0 {
                top = (bound, price.clone(), tree);
            }
            let step = step as i64;
            if step == 0 {
                break;
            }
            for v in 0..n {
                price[v] = (price[v] + step * (degree[v] - 2)).clamp(-(1 << 48), 1 << 48);
            }
        }
        let (_, price, tree) = top;
        let mut degree = vec![0usize; n];
        tree.iter().for_each(|&(u, v)| {
            degree[u] += 1;
            degree[v] += 1;
        });
        // Some vertex has degree 3 or more. At most one of its tree edges is required, or the
        // others would be ruled out.
        let Some(v) = (0..n).filter(|&v| degree[v] > 2).min_by_key(|&v| degree[v]) else { return };
        let mut open = tree.iter().copied().filter(|&(a, b)| (a == v || b == v) && state[a * n + b] == Use::Open);
        let (Some(e), Some(f)) = (open.next(), open.next()) else { return };
        for choice in [vec![(e, false)], vec![(e, true), (f, false)], vec![(e, true), (f, true)]] {
            let mut fixed = branch.fixed.clone();
            fixed.extend(choice.into_iter().map(|((a, b), used)| (a, b, used)));
            stack.push(Branch { fixed, price: price.clone() });
        }
    }

    /// The cheapest spanning tree on the vertices other than 0, and the two cheapest edges at 0.
    fn one_tree(&self, state: &[Use], price: &[i64]) -> Option<Vec<(usize, usize)>> {
        let n = self.n;
        let key = |u: usize, v: usize| match state[u * n + v] {
            Use::Never => NONE,
            Use::Open => self.cost[u * n + v] + price[u] + price[v],
            Use::Must => self.cost[u * n + v] + price[u] + price[v] - FORCED,
        };
        let mut near = vec![(NONE, 0usize); n];
        let mut left: Vec<usize> = (2..n).collect();
        let mut tree = Vec::with_capacity(n);
        let mut last = 1;
        while !left.is_empty() {
            let mut pick = 0;
            for (i, &v) in left.iter().enumerate() {
                let k = key(last, v);
                if k < near[v].0 {
                    near[v] = (k, last);
                }
                if near[v].0 < near[left[pick]].0 {
                    pick = i;
                }
            }
            last = left.swap_remove(pick);
            if near[last].0 == NONE {
                return None;
            }
            tree.push((near[last].1, last));
        }
        let mut ends: Vec<(i64, usize)> = (1..n).map(|v| (key(0, v), v)).filter(|x| x.0 != NONE).collect();
        ends.sort_unstable();
        tree.extend([(0, ends.first()?.1), (0, ends.get(1)?.1)]);
        Some(tree)
    }
}
