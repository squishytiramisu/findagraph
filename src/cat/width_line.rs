//! Linear layouts: the vertices one after another.

use super::set::{earlier_twins, neighborhood, Seen, Set, SetMap, MAX_BYTES};
use std::collections::BinaryHeap;

/// Why a search ended without an answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    /// The budget is used up. The search can be repeated with a larger one.
    Budget,
    Memory,
}

pub enum Next {
    /// The vertices worth placing next are in the list, the most promising one last.
    Try,
    /// All other vertices fit, in any order.
    Done,
    /// No continuation fits.
    Dead,
}

/// The price of placing each vertex, given the set of those already placed.
pub trait Prices<const W: usize> {
    fn next(&mut self, placed: &Set<W>, limit: u32, out: &mut Vec<(u32, usize)>) -> Next;
}

/// A layout in which every vertex costs at most `limit`, or `None` if there is none.
///
/// Whether a layout can be completed depends only on the set placed so far, so each set is
/// visited once. `budget` is the number of sets that may be visited, and is counted down.
pub fn layout_within<const W: usize>(
    n: usize,
    prices: &mut impl Prices<W>,
    limit: u32,
    budget: &mut u64,
) -> Result<Option<Vec<usize>>, Stop> {
    let mut seen = Seen::<W>::new(n);
    let mut stack = vec![(Set::<W>::EMPTY, usize::MAX, 0usize)];
    let mut order: Vec<usize> = Vec::new();
    let mut out = Vec::new();
    while let Some((placed, last, depth)) = stack.pop() {
        order.truncate(depth.saturating_sub(1));
        if last != usize::MAX {
            order.push(last);
        }
        if !seen.insert(&placed) {
            continue;
        }
        if *budget == 0 {
            return Err(Stop::Budget);
        }
        *budget -= 1;
        if seen.is_full() {
            return Err(Stop::Memory);
        }
        out.clear();
        match prices.next(&placed, limit, &mut out) {
            Next::Dead => {}
            Next::Done => {
                order.extend((Set::first(n) - placed).iter());
                return Ok(Some(order));
            }
            Next::Try => stack.extend(out.iter().map(|&(_, v)| (placed.with(v), v, depth + 1))),
        }
    }
    Ok(None)
}

/// A function on vertex sets that prices the gap between a set and the rest of a layout.
pub trait Cut<const W: usize> {
    /// Whether `f(A | B) + f(A & B) <= f(A) + f(B)` for all sets.
    const SUBMODULAR: bool;

    /// Prepare for [`with`](Self::with) and return `f(placed)`.
    fn start(&mut self, placed: &Set<W>) -> u32;

    /// `f(placed + v)` for a vertex `v` that is not placed.
    fn with(&mut self, v: usize) -> u32;

    /// A bound on `f` of any larger set that leaves out at most `rest` vertices.
    fn at_most(&self, rest: usize) -> u32;

    /// Whether every way to go on from the placed set is known to exceed `limit`.
    fn hopeless(&mut self, _rest: &Set<W>, _limit: u32) -> bool {
        false
    }
}

/// Layouts priced by a cut function: placing `v` costs `f(placed + v)`.
pub struct CutPrices<'a, const W: usize, C> {
    pub cut: &'a mut C,
    n: usize,
    twins: Vec<Set<W>>,
}

impl<'a, const W: usize, C: Cut<W>> CutPrices<'a, W, C> {
    pub fn new(rows: &[Set<W>], cut: &'a mut C) -> Self {
        CutPrices { cut, n: rows.len(), twins: earlier_twins(rows) }
    }
}

impl<const W: usize, C: Cut<W>> Prices<W> for CutPrices<'_, W, C> {
    fn next(&mut self, placed: &Set<W>, limit: u32, out: &mut Vec<(u32, usize)>) -> Next {
        let rest = Set::first(self.n) - *placed;
        let now = self.cut.start(placed);
        if rest.is_empty() || self.cut.at_most(rest.len() - 1) <= limit {
            return Next::Done;
        }
        if self.cut.hopeless(&rest, limit) {
            return Next::Dead;
        }
        for v in rest.iter() {
            if !self.twins[v].within(placed) {
                continue;
            }
            let price = self.cut.with(v);
            // If f(S + v) <= f(S), moving v to the front of the rest of any layout does not raise
            // its cost: f(T + v) <= f(T) + f(S + v) - f(S) for every T that contains S.
            if C::SUBMODULAR && price <= now {
                out.clear();
                out.push((price, v));
                return Next::Try;
            }
            if price <= limit {
                out.push((price, v));
            }
        }
        out.sort_unstable_by(|a, b| b.cmp(a));
        Next::Try
    }
}

/// A cheap layout by always taking the cheapest next vertex, from each of the given starts until
/// one costs no more than `lower`.
pub fn greedy_layout<const W: usize, C: Cut<W>>(
    n: usize,
    cut: &mut C,
    lower: u32,
    starts: impl Iterator<Item = usize>,
) -> (u32, Vec<usize>) {
    let mut best = (u32::MAX, Vec::new());
    for start in starts {
        cut.start(&Set::EMPTY);
        let mut width = cut.with(start);
        let mut placed = Set::one(start);
        let mut order = vec![start];
        while order.len() < n && width < best.0 {
            cut.start(&placed);
            let Some(next) = (Set::first(n) - placed).iter().map(|v| (cut.with(v), v)).min() else { break };
            width = width.max(next.0);
            placed = placed.with(next.1);
            order.push(next.1);
        }
        if width < best.0 {
            best = (width, order);
        }
        if best.0 <= lower {
            break;
        }
    }
    best
}

/// The least possible largest price over all layouts, and a layout that attains it.
pub fn linear_width<const W: usize, C: Cut<W>>(
    rows: &[Set<W>],
    cut: &mut C,
    lower: u32,
) -> Result<(u32, Vec<usize>), Stop> {
    let n = rows.len();
    let starts = (0..n).step_by(n.div_ceil(48).max(1));
    let mut best = greedy_layout(n, cut, lower, starts);
    let mut prices = CutPrices::new(rows, cut);
    let mut lower = lower;
    let mut budget = 1000;
    while lower < best.0 {
        // A search just below the best known width often finds a layout or a proof soon. Refuting
        // limits from below is safer, but adds up when there are many. So the two take turns.
        match layout_within(n, &mut prices, best.0 - 1, &mut budget.clone()) {
            Ok(Some(order)) => {
                best = (best.0 - 1, order);
                continue;
            }
            Ok(None) => break,
            Err(Stop::Memory) => budget = u64::MAX,
            Err(Stop::Budget) => {}
        }
        let mut left = budget / 2;
        while lower < best.0 {
            match layout_within(n, &mut prices, lower, &mut left) {
                Ok(Some(order)) => return Ok((lower, order)),
                Ok(None) => lower += 1,
                Err(Stop::Memory) => return Err(Stop::Memory),
                Err(Stop::Budget) => break,
            }
        }
        budget = budget.saturating_mul(4);
    }
    Ok(best)
}

/// Number of vertices outside the set with a neighbor in it. Layouts give the pathwidth.
pub struct Border<'a, const W: usize> {
    pub rows: &'a [Set<W>],
    placed: Set<W>,
    border: Set<W>,
}

impl<'a, const W: usize> Border<'a, W> {
    pub fn new(rows: &'a [Set<W>]) -> Self {
        Border { rows, placed: Set::EMPTY, border: Set::EMPTY }
    }
}

impl<const W: usize> Cut<W> for Border<'_, W> {
    const SUBMODULAR: bool = true;

    fn start(&mut self, placed: &Set<W>) -> u32 {
        self.placed = *placed;
        self.border = neighborhood(self.rows, placed) - *placed;
        self.border.len() as u32
    }

    #[inline]
    fn with(&mut self, v: usize) -> u32 {
        ((self.border | self.rows[v]) - self.placed.with(v)).len() as u32
    }

    fn at_most(&self, rest: usize) -> u32 {
        rest as u32
    }
}

/// Number of edges between the set and the rest. Layouts give the cutwidth.
pub struct Crossing<'a, const W: usize> {
    rows: &'a [Set<W>],
    placed: Set<W>,
    now: u32,
    sums: Vec<i32>,
}

impl<'a, const W: usize> Crossing<'a, W> {
    pub fn new(rows: &'a [Set<W>]) -> Self {
        Crossing { rows, placed: Set::EMPTY, now: 0, sums: Vec::new() }
    }
}

impl<const W: usize> Cut<W> for Crossing<'_, W> {
    const SUBMODULAR: bool = true;

    fn start(&mut self, placed: &Set<W>) -> u32 {
        self.placed = *placed;
        self.now = placed.iter().map(|v| (self.rows[v] - *placed).len() as u32).sum();
        self.now
    }

    #[inline]
    fn with(&mut self, v: usize) -> u32 {
        self.now + self.rows[v].len() as u32 - 2 * (self.rows[v] & self.placed).len() as u32
    }

    fn at_most(&self, rest: usize) -> u32 {
        if rest == 0 {
            0
        } else {
            u32::MAX
        }
    }

    /// Adding a set `X` of `j` vertices changes the cut by the sum over `X` of (neighbors in the
    /// rest) - (placed neighbors) - (neighbors in `X`), and there are at most `j - 1` of the last.
    fn hopeless(&mut self, rest: &Set<W>, limit: u32) -> bool {
        let n = self.rows.len();
        if n > 64 {
            return false;
        }
        let r = rest.len();
        let mut gains = [(0i32, 0i32); 64];
        for (gain, v) in gains.iter_mut().zip(rest.iter()) {
            let ahead = (self.rows[v] & *rest).len() as i32;
            *gain = (ahead - (self.rows[v].len() as i32 - ahead), ahead);
        }
        let middle = (n / 2).saturating_sub(n - r).max(1);
        for j in [middle / 2, middle, middle + 1] {
            if j < 2 || j >= r {
                continue;
            }
            self.sums.clear();
            self.sums.extend(gains[..r].iter().map(|&(gain, ahead)| gain - ahead.min(j as i32 - 1)));
            self.sums.select_nth_unstable(j - 1);
            if self.now as i32 + self.sums[..j].iter().sum::<i32>() > limit as i32 {
                return true;
            }
        }
        false
    }
}

/// Rank over GF(2) of the adjacency matrix between the set and the rest. Layouts give the linear
/// rank-width.
pub struct CutRank<'a, const W: usize> {
    rows: &'a [Set<W>],
    rest: Set<W>,
    /// Row space of the matrix in reduced form: the pivot of each row is in no other row.
    basis: Vec<(usize, Set<W>)>,
}

impl<'a, const W: usize> CutRank<'a, W> {
    pub fn new(rows: &'a [Set<W>]) -> Self {
        CutRank { rows, rest: Set::EMPTY, basis: Vec::new() }
    }
}

#[inline]
fn xor<const W: usize>(mut a: Set<W>, b: &Set<W>) -> Set<W> {
    a.0.iter_mut().zip(&b.0).for_each(|(a, b)| *a ^= b);
    a
}

impl<const W: usize> Cut<W> for CutRank<'_, W> {
    const SUBMODULAR: bool = true;

    fn start(&mut self, placed: &Set<W>) -> u32 {
        self.rest = Set::first(self.rows.len()) - *placed;
        self.basis.clear();
        for v in placed.iter() {
            let mut row = self.rows[v] & self.rest;
            for (pivot, b) in &self.basis {
                if row.has(*pivot) {
                    row = xor(row, b);
                }
            }
            let Some(pivot) = row.min() else { continue };
            for (_, b) in &mut self.basis {
                if b.has(pivot) {
                    *b = xor(*b, &row);
                }
            }
            self.basis.push((pivot, row));
        }
        self.basis.len() as u32
    }

    /// Placing `v` deletes a column and adds a row.
    fn with(&mut self, v: usize) -> u32 {
        let mut row = self.rows[v] & self.rest;
        let mut own = Set::EMPTY;
        for (pivot, b) in &self.basis {
            if *pivot == v {
                own = b.without(v);
            } else if row.has(*pivot) {
                row = xor(row, b);
            }
        }
        let row = row.without(v);
        let has_pivot = self.basis.iter().any(|&(pivot, _)| pivot == v);
        let kept = self.basis.len() as u32 - u32::from(has_pivot && own.is_empty());
        kept + u32::from(!row.is_empty() && row != own)
    }

    fn at_most(&self, rest: usize) -> u32 {
        rest as u32
    }
}

/// The least total price over all orders of `0..n`, and an order that attains it, where placing
/// `v` after the set `placed` costs `price(placed, v)`:
///
/// `best(S + v) = min over v of best(S) + price(S, v)`.
///
/// `ahead(rest)` is a lower bound on the price of placing the set `rest` after all others; it may
/// not drop by more than the price of the vertex placed, and `|_| 0` is always right. The better
/// the bound, the fewer sets are visited. `None` if this takes too much memory.
pub fn cheapest_order(
    n: usize,
    price: impl Fn(u64, usize) -> u64,
    ahead: impl Fn(u64) -> u64,
) -> Option<(u64, Vec<usize>)> {
    assert!(n <= 64);
    let all = if n == 0 { 0 } else { !0 >> (64 - n) };
    let mut best: SetMap<u64, (u64, u8)> = SetMap::default();
    best.insert(0, (0, 0));
    // Sets with the least estimate come first, and among those the largest.
    let mut heap = BinaryHeap::from([(std::cmp::Reverse(ahead(all)), 0u32, 0u64, 0u64)]);
    while let Some((_, _, placed, cost)) = heap.pop() {
        if best[&placed].0 < cost {
            continue;
        }
        if placed == all {
            let mut order = Vec::with_capacity(n);
            let mut s = all;
            while s != 0 {
                let v = best[&s].1 as usize;
                order.push(v);
                s &= !(1 << v);
            }
            order.reverse();
            return Some((cost, order));
        }
        let mut rest = all & !placed;
        while rest != 0 {
            let v = rest.trailing_zeros() as usize;
            rest &= rest - 1;
            let next = placed | 1 << v;
            let total = cost + price(placed, v);
            let entry = best.entry(next).or_insert((u64::MAX, 0));
            if total < entry.0 {
                *entry = (total, v as u8);
                heap.push((std::cmp::Reverse(total + ahead(all & !next)), next.count_ones(), next, total));
            }
        }
        if (best.capacity() + heap.capacity()) * 32 > MAX_BYTES {
            return None;
        }
    }
    None
}
