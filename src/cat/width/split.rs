//! Tree layouts: the vertices at the leaves of a tree in which every inner node has degree 3.
//!
//! Each edge of the tree splits the vertices in two parts and pays a cut function `f` of either
//! one. Build the tree from its leaves: a set is good if `f` of it is within the limit and it is
//! a single vertex or a union of two good sets,
//!
//! `best(S) = max(f(S), min over S = A + B of max(best(A), best(B)))`.
//!
//! Some node of any such tree leaves three parts with at most half of the vertices each, so good
//! sets above that size are not needed.

use super::line::Stop;
use super::set::{induced, Set, SetMap, MAX_BYTES};

/// A symmetric submodular function on the subsets of a list of elements.
pub trait Split<const W: usize>: Sized {
    /// A partial choice of the elements in the set, made one element at a time.
    type Walk: Copy;

    fn len(&self) -> usize;

    fn price(&self, set: &Set<W>) -> u32;

    /// The function with the elements `a < b` replaced by one, which takes the place of `a`.
    fn merge(&mut self, a: usize, b: usize);

    fn walk(&self) -> Self::Walk;

    /// Decide that element `v` is in the set or not.
    fn step(&self, walk: &Self::Walk, v: usize, inside: bool) -> Self::Walk;

    /// The function values for the last element `v` outside and inside the set.
    fn last(&self, walk: &Self::Walk, v: usize) -> [u32; 2];
}

/// Most elements for which all subsets are tabulated.
const MAX_TABLE: usize = 27;

/// The least possible largest price of an edge over all tree layouts.
pub fn tree_width<const W: usize, S: Split<W>>(mut split: S) -> Result<u32, Stop> {
    let mut single: Vec<u32> = (0..split.len()).map(|v| split.price(&Set::one(v))).collect();
    let mut lower = single.iter().copied().max().unwrap_or(0);
    // If f(uv) <= f(u), some best tree has u and v at one node: move v next to u. Then
    // f(X + v) <= f(X) + f(uv) - f(u) <= f(X) for every part X with u and without v.
    let (mut a, mut unchanged) = (0, 0);
    while unchanged < split.len() {
        a = if a < split.len() { a } else { 0 };
        let partner = (0..split.len()).filter(|&b| b != a).find_map(|b| {
            let price = split.price(&Set::one(a).with(b));
            (price <= single[a].max(single[b])).then_some((b, price))
        });
        if let Some((b, price)) = partner {
            split.merge(a.min(b), a.max(b));
            single.remove(a.max(b));
            a = a.min(b);
            single[a] = price;
            unchanged = 0;
        } else {
            a += 1;
            unchanged += 1;
        }
    }
    let n = split.len();
    if n <= 3 {
        return Ok(lower);
    }
    let upper = greedy_tree(&split).max(lower);
    if upper == lower {
        return Ok(upper);
    }
    if n > MAX_TABLE {
        for limit in lower..upper {
            if grows_within(&split, limit)? {
                return Ok(limit);
            }
        }
        return Ok(upper);
    }
    let table = Table::new(&split);
    // Some edge of the tree has a third to a half of the elements on one side.
    let balanced = (0..1u32 << (n - 1)).filter(|s| table.size(*s) * 3 >= n).map(|s| table.price(s)).min();
    lower = lower.max(balanced.unwrap_or(0));
    Ok((lower..upper).find(|&limit| table.has_tree(limit)).unwrap_or(upper))
}

/// Price of the tree that always joins the two parts whose union is cheapest.
fn greedy_tree<const W: usize, S: Split<W>>(split: &S) -> u32 {
    let n = split.len();
    let mut parts: Vec<Set<W>> = (0..n).map(Set::one).collect();
    // For each part, the cheapest union with an earlier one.
    let cheapest =
        |parts: &[Set<W>], i: usize| (0..i).map(|j| (split.price(&(parts[i] | parts[j])), j)).min();
    let mut best: Vec<_> = (0..n).map(|i| cheapest(&parts, i)).collect();
    let mut price = 0;
    while parts.len() > 3 {
        let Some(((p, j), i)) = best.iter().enumerate().filter_map(|(i, b)| Some(((*b)?, i))).min() else {
            break;
        };
        price = price.max(p);
        let joined = parts[i] | parts[j];
        parts.remove(i);
        parts.remove(j);
        best.remove(i);
        best.remove(j);
        parts.push(joined);
        best.push(None);
        for at in 0..parts.len() {
            match &mut best[at] {
                Some((_, k)) if *k != j && *k != i => *k -= usize::from(*k > j) + usize::from(*k > i),
                b => *b = cheapest(&parts, at),
            }
        }
    }
    price
}

/// Decide the existence of a tree by joining good sets as long as new ones appear.
fn grows_within<const W: usize, S: Split<W>>(split: &S, limit: u32) -> Result<bool, Stop> {
    let n = split.len();
    let all = Set::<W>::first(n);
    let mut good: Vec<Set<W>> = (0..n).map(Set::one).collect();
    let mut known: SetMap<Set<W>, bool> = good.iter().map(|&s| (s, true)).collect();
    let mut at = 0;
    while at < good.len() {
        let set = good[at];
        for i in 0..at {
            let other = good[i];
            if set.meets(&other) {
                continue;
            }
            let joined = set | other;
            let rest = all - joined;
            if known.get(&rest) == Some(&true) {
                return Ok(true);
            }
            if 2 * joined.len() <= n && !known.contains_key(&joined) {
                let ok = split.price(&joined) <= limit;
                known.insert(joined, ok);
                if ok {
                    good.push(joined);
                }
            }
        }
        if known.capacity() * (8 * W + 2) + good.capacity() * 8 * W > MAX_BYTES {
            return Err(Stop::Memory);
        }
        at += 1;
    }
    Ok(false)
}

/// The function on all subsets, listed for those without the last element.
struct Table {
    n: usize,
    prices: Vec<u16>,
}

impl Table {
    fn new<const W: usize, S: Split<W>>(split: &S) -> Self {
        let n = split.len();
        let mut prices = Vec::with_capacity(1 << (n - 1));
        fill(split, &split.step(&split.walk(), n - 1, false), n - 2, &mut prices);
        Table { n, prices }
    }

    fn all(&self) -> u32 {
        !0 >> (32 - self.n)
    }

    #[inline]
    fn price(&self, set: u32) -> u32 {
        let set = if set >> (self.n - 1) & 1 == 1 { self.all() & !set } else { set };
        u32::from(self.prices[set as usize])
    }

    /// Size of the smaller part.
    #[inline]
    fn size(&self, set: u32) -> usize {
        let k = set.count_ones() as usize;
        k.min(self.n - k)
    }

    fn has_tree(&self, limit: u32) -> bool {
        let half = self.n / 2;
        let mut good = vec![0u64; (1usize << self.n).div_ceil(64)];
        let is_good = |good: &[u64], s: u32| good[(s >> 6) as usize] >> (s & 63) & 1 == 1;
        let splits = |good: &[u64], s: u32| {
            let low = s.isolate_lowest_one();
            let rest = s & !low;
            let mut part = rest;
            while part != 0 {
                part = (part - 1) & rest;
                if is_good(good, part | low) && is_good(good, s & !(part | low)) {
                    return true;
                }
            }
            false
        };
        // Increasing order visits the parts of a set before the set.
        for s in 1..self.all() {
            let size = s.count_ones() as usize;
            if size > half || self.price(s) > limit {
                continue;
            }
            let mut rest = s;
            let mut ok = size == 1;
            while rest != 0 && !ok {
                let v = rest.isolate_lowest_one();
                rest ^= v;
                ok = is_good(&good, s ^ v);
            }
            if ok || splits(&good, s) {
                good[(s >> 6) as usize] |= 1 << (s & 63);
            }
        }
        (1..self.all()).any(|s| {
            3 * s.count_ones() as usize >= self.n && is_good(&good, s) && splits(&good, self.all() & !s)
        })
    }
}

/// Append the prices of all choices of the elements up to `v`, in increasing order.
fn fill<const W: usize, S: Split<W>>(split: &S, walk: &S::Walk, v: usize, prices: &mut Vec<u16>) {
    if v == 0 {
        prices.extend(split.last(walk, 0).map(|price| price as u16));
        return;
    }
    fill(split, &split.step(walk, v, false), v - 1, prices);
    fill(split, &split.step(walk, v, true), v - 1, prices);
}

/// Number of edges between the parts. Trees give the carving width.
pub struct Edges {
    /// Number of edges between two elements, and from an element to all others.
    weights: Vec<Vec<u32>>,
    degrees: Vec<u32>,
}

impl Edges {
    pub fn new<const W: usize>(rows: &[Set<W>]) -> Self {
        let weights = rows.iter().map(|r| (0..rows.len()).map(|u| u32::from(r.has(u))).collect()).collect();
        Edges { weights, degrees: rows.iter().map(|r| r.len() as u32).collect() }
    }
}

#[derive(Clone, Copy)]
pub struct EdgeWalk {
    now: u16,
    /// Number of edges from each element to the chosen ones.
    chosen: [u16; MAX_TABLE],
}

impl<const W: usize> Split<W> for Edges {
    type Walk = EdgeWalk;

    fn len(&self) -> usize {
        self.degrees.len()
    }

    fn price(&self, set: &Set<W>) -> u32 {
        let inside = |v: usize| set.iter().map(|u| self.weights[v][u]).sum::<u32>();
        set.iter().map(|v| self.degrees[v] - inside(v)).sum()
    }

    fn merge(&mut self, a: usize, b: usize) {
        let row = self.weights.remove(b);
        self.degrees[a] = self.degrees[a] + self.degrees[b] - 2 * row[a];
        self.degrees.remove(b);
        self.weights.iter_mut().for_each(|r| {
            let w = r.remove(b);
            r[a] += w;
        });
        for (u, &w) in row.iter().enumerate().filter(|&(u, _)| u != b) {
            self.weights[a][u - usize::from(u > b)] += w;
        }
        self.weights[a][a] = 0;
    }

    fn walk(&self) -> EdgeWalk {
        EdgeWalk { now: 0, chosen: [0; MAX_TABLE] }
    }

    #[inline]
    fn step(&self, walk: &EdgeWalk, v: usize, inside: bool) -> EdgeWalk {
        let mut out = *walk;
        if inside {
            out.now = out.now + self.degrees[v] as u16 - 2 * out.chosen[v];
            for (c, &w) in out.chosen.iter_mut().zip(&self.weights[v]) {
                *c += w as u16;
            }
        }
        out
    }

    #[inline]
    fn last(&self, walk: &EdgeWalk, v: usize) -> [u32; 2] {
        [u32::from(walk.now), u32::from(walk.now) + self.degrees[v] - 2 * u32::from(walk.chosen[v])]
    }
}

/// Rank over GF(2) of the adjacency matrix between the parts. Trees give the rank-width.
pub struct Rank<const W: usize> {
    rows: Vec<Set<W>>,
}

impl<const W: usize> Rank<W> {
    pub fn new(rows: &[Set<W>]) -> Self {
        Rank { rows: rows.to_vec() }
    }
}

/// The adjacency matrix after elimination on the pivots found so far, which leaves it zero
/// between the elements decided to be inside (as rows) and those decided to be outside.
#[derive(Clone, Copy)]
pub struct RankWalk {
    rows: [u32; 32],
    inside: u32,
    outside: u32,
    rank: u32,
}

impl RankWalk {
    fn pivot(&mut self, row: usize, column: usize) {
        let pivot = self.rows[row];
        for r in &mut self.rows {
            *r ^= pivot & (*r >> column & 1).wrapping_neg();
        }
        self.rank += 1;
    }

    /// An inside row that is not zero in this column.
    #[inline]
    fn row_with(&self, column: usize) -> Option<usize> {
        let mut rest = self.inside;
        while rest != 0 {
            let v = rest.trailing_zeros() as usize;
            if self.rows[v] >> column & 1 == 1 {
                return Some(v);
            }
            rest &= rest - 1;
        }
        None
    }
}

impl<const W: usize> Split<W> for Rank<W> {
    type Walk = RankWalk;

    fn len(&self) -> usize {
        self.rows.len()
    }

    fn price(&self, set: &Set<W>) -> u32 {
        let mut basis: Vec<(usize, Set<W>)> = Vec::new();
        for v in set.iter() {
            let mut row = self.rows[v] - *set;
            for (pivot, b) in &basis {
                if row.has(*pivot) {
                    row.0.iter_mut().zip(&b.0).for_each(|(x, y)| *x ^= y);
                }
            }
            if let Some(pivot) = row.min() {
                basis.push((pivot, row));
            }
        }
        basis.len() as u32
    }

    /// Two vertices together have rank 1 only if they are twins or one is a leaf on the other.
    /// Then the graph without one of them has the same ranks.
    fn merge(&mut self, a: usize, b: usize) {
        let keep = if self.rows[a].without(b).is_empty() { b } else { a };
        let names: Vec<usize> =
            (0..self.rows.len()).filter(|&v| v != b).map(|v| if v == a { keep } else { v }).collect();
        self.rows = induced(&self.rows, &names);
    }

    fn walk(&self) -> RankWalk {
        let mut rows = [0; 32];
        rows.iter_mut().zip(&self.rows).for_each(|(r, row)| *r = row.0[0] as u32);
        RankWalk { rows, inside: 0, outside: 0, rank: 0 }
    }

    fn step(&self, walk: &RankWalk, v: usize, inside: bool) -> RankWalk {
        let mut out = *walk;
        if inside {
            let row = out.rows[v] & out.outside;
            if row != 0 {
                out.pivot(v, row.trailing_zeros() as usize);
            }
            out.inside |= 1 << v;
        } else {
            if let Some(row) = out.row_with(v) {
                out.pivot(row, v);
            }
            out.outside |= 1 << v;
        }
        out
    }

    #[inline]
    fn last(&self, walk: &RankWalk, v: usize) -> [u32; 2] {
        [
            walk.rank + u32::from(walk.row_with(v).is_some()),
            walk.rank + u32::from(walk.rows[v] & walk.outside != 0),
        ]
    }
}
