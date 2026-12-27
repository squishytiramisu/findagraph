//! Vertex sets of a fixed number of words, as keys of hash tables.

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::ops::{BitAnd, BitOr, Sub};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Set<const W: usize>(pub [u64; W]);

impl<const W: usize> Set<W> {
    pub const EMPTY: Self = Set([0; W]);

    #[inline]
    pub fn one(v: usize) -> Self {
        Self::EMPTY.with(v)
    }

    /// The set `0..n`.
    pub fn first(n: usize) -> Self {
        let mut out = Self::EMPTY;
        for (i, w) in out.0.iter_mut().enumerate() {
            *w = match n.saturating_sub(64 * i) {
                0 => 0,
                k @ 1..=63 => (1 << k) - 1,
                _ => !0,
            };
        }
        out
    }

    #[inline]
    pub fn has(&self, v: usize) -> bool {
        self.0[v / 64] >> (v % 64) & 1 == 1
    }

    #[inline]
    pub fn with(mut self, v: usize) -> Self {
        self.0[v / 64] |= 1 << (v % 64);
        self
    }

    #[inline]
    pub fn without(mut self, v: usize) -> Self {
        self.0[v / 64] &= !(1 << (v % 64));
        self
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.0.iter().map(|w| w.count_ones() as usize).sum()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.iter().all(|&w| w == 0)
    }

    #[inline]
    pub fn meets(&self, other: &Self) -> bool {
        self.0.iter().zip(&other.0).any(|(a, b)| a & b != 0)
    }

    #[inline]
    pub fn within(&self, other: &Self) -> bool {
        self.0.iter().zip(&other.0).all(|(a, b)| a & !b == 0)
    }

    #[inline]
    pub fn min(&self) -> Option<usize> {
        self.0.iter().position(|&w| w != 0).map(|i| 64 * i + self.0[i].trailing_zeros() as usize)
    }

    #[inline]
    pub fn iter(self) -> impl Iterator<Item = usize> {
        self.0.into_iter().enumerate().flat_map(|(i, mut w)| {
            std::iter::from_fn(move || {
                (w != 0).then(|| {
                    let v = w.trailing_zeros() as usize;
                    w &= w - 1;
                    64 * i + v
                })
            })
        })
    }
}

impl<const W: usize> FromIterator<usize> for Set<W> {
    fn from_iter<I: IntoIterator<Item = usize>>(iter: I) -> Self {
        iter.into_iter().fold(Self::EMPTY, Self::with)
    }
}

impl<const W: usize> BitOr for Set<W> {
    type Output = Self;
    #[inline]
    fn bitor(mut self, other: Self) -> Self {
        self.0.iter_mut().zip(&other.0).for_each(|(a, b)| *a |= b);
        self
    }
}

impl<const W: usize> BitAnd for Set<W> {
    type Output = Self;
    #[inline]
    fn bitand(mut self, other: Self) -> Self {
        self.0.iter_mut().zip(&other.0).for_each(|(a, b)| *a &= b);
        self
    }
}

impl<const W: usize> Sub for Set<W> {
    type Output = Self;
    #[inline]
    fn sub(mut self, other: Self) -> Self {
        self.0.iter_mut().zip(&other.0).for_each(|(a, b)| *a &= !b);
        self
    }
}

impl<const W: usize> Hash for Set<W> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.iter().for_each(|&w| state.write_u64(w));
    }
}

/// A fast hash for sets, which need no protection against chosen keys.
#[derive(Clone, Copy, Default)]
pub struct Mix(u64);

impl Hasher for Mix {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|&b| self.write_u64(u64::from(b)));
    }
    #[inline]
    fn write_u64(&mut self, x: u64) {
        let y = (self.0.rotate_left(23) ^ x).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        self.0 = y ^ y >> 29;
    }
}

pub type SetMap<K, V> = HashMap<K, V, BuildHasherDefault<Mix>>;
pub type SetOf<K> = HashSet<K, BuildHasherDefault<Mix>>;

/// Most memory that one search may use for the sets it has seen.
pub const MAX_BYTES: usize = 1 << 30;

/// Vertex subsets that a search has been to. Few sets are hashed; once they are many and the
/// graph is small, one bit for every subset is smaller and faster.
pub enum Seen<const W: usize> {
    Few(SetOf<Set<W>>, usize),
    Table(Vec<u64>),
}

impl<const W: usize> Seen<W> {
    pub fn new(n: usize) -> Self {
        Seen::Few(SetOf::default(), n)
    }

    /// Whether the set is new.
    #[inline]
    pub fn insert(&mut self, s: &Set<W>) -> bool {
        match self {
            Seen::Table(bits) => {
                let (word, bit) = ((s.0[0] >> 6) as usize, 1 << (s.0[0] & 63));
                let new = bits[word] & bit == 0;
                bits[word] |= bit;
                new
            }
            Seen::Few(sets, n) => {
                let new = sets.insert(*s);
                if *n <= 28 && sets.len() > (1 << *n) / 512 {
                    let mut bits = vec![0u64; (1usize << *n).div_ceil(64)];
                    sets.iter().for_each(|s| bits[(s.0[0] >> 6) as usize] |= 1 << (s.0[0] & 63));
                    *self = Seen::Table(bits);
                }
                new
            }
        }
    }

    pub fn is_full(&self) -> bool {
        matches!(self, Seen::Few(sets, _) if sets.len() > MAX_BYTES / (8 * W + 1) / 2)
    }
}

/// The component of `start` in the subgraph on `inside`.
pub fn component<const W: usize>(rows: &[Set<W>], inside: &Set<W>, start: usize) -> Set<W> {
    let mut found = Set::one(start);
    let mut fresh = found;
    while !fresh.is_empty() {
        let reached = neighborhood(rows, &fresh);
        fresh = (reached & *inside) - found;
        found = found | fresh;
    }
    found
}

/// Components of the subgraph on `inside`.
pub fn components<const W: usize>(rows: &[Set<W>], inside: Set<W>) -> impl Iterator<Item = Set<W>> + '_ {
    let mut rest = inside;
    std::iter::from_fn(move || {
        let c = component(rows, &rest, rest.min()?);
        rest = rest - c;
        Some(c)
    })
}

/// Union of the rows of the members of `s`.
#[inline]
pub fn neighborhood<const W: usize>(rows: &[Set<W>], s: &Set<W>) -> Set<W> {
    s.iter().fold(Set::EMPTY, |acc, v| acc | rows[v])
}

pub fn is_clique<const W: usize>(rows: &[Set<W>], s: &Set<W>) -> bool {
    s.iter().all(|v| s.without(v).within(&rows[v]))
}

pub fn largest_clique<const W: usize>(rows: &[Set<W>]) -> Set<W> {
    // Beyond this many steps the largest clique found so far is good enough for all uses here.
    let most = 500_000 / rows.len().max(1);
    let mut best = Set::EMPTY;
    let mut best_len = 0;
    let mut stack = vec![(Set::<W>::first(rows.len()), Set::EMPTY, 0)];
    let mut steps = 0;
    while let Some((candidates, clique, len)) = stack.pop() {
        if len > best_len {
            (best, best_len) = (clique, len);
        }
        steps += 1;
        if len + candidates.len() <= best_len || steps > most {
            continue;
        }
        let Some(v) = candidates.iter().max_by_key(|&v| (rows[v] & candidates).len()) else { continue };
        stack.push((candidates.without(v), clique, len));
        stack.push((candidates & rows[v], clique.with(v), len + 1));
    }
    best
}

/// For each vertex, the earlier vertices that it can be swapped with without changing the graph.
/// A layout need only consider placing a vertex after all of these.
pub fn earlier_twins<const W: usize>(rows: &[Set<W>]) -> Vec<Set<W>> {
    let mut groups: SetMap<(bool, Set<W>), Set<W>> = SetMap::default();
    (0..rows.len())
        .map(|v| {
            [(false, rows[v]), (true, rows[v].with(v))].into_iter().fold(Set::EMPTY, |acc, key| {
                let group = groups.entry(key).or_insert(Set::EMPTY);
                let earlier = *group;
                *group = group.with(v);
                acc | earlier
            })
        })
        .collect()
}

/// The subgraph on `vertices`, renumbered in that order.
pub fn induced<const W: usize>(rows: &[Set<W>], vertices: &[usize]) -> Vec<Set<W>> {
    let mut new = vec![usize::MAX; rows.len()];
    vertices.iter().enumerate().for_each(|(i, &v)| new[v] = i);
    vertices.iter().map(|&v| rows[v].iter().map(|u| new[u]).filter(|&i| i != usize::MAX).collect()).collect()
}

/// The subgraph on `keep`, renumbered in increasing order, with the old names of its vertices.
pub fn restrict<const W: usize>(rows: &[Set<W>], keep: &Set<W>) -> (Vec<Set<W>>, Vec<usize>) {
    let names: Vec<usize> = keep.iter().collect();
    (induced(rows, &names), names)
}

/// Rows of a graph given by sorted neighbor lists.
pub fn rows_of<const W: usize>(nbrs: &[Vec<usize>]) -> Vec<Set<W>> {
    nbrs.iter().map(|row| row.iter().copied().collect()).collect()
}

/// Evaluate an expression with `W` bound to enough words for `n` vertices.
macro_rules! with_words {
    ($n:expr, $W:ident => $body:expr) => {
        match $n {
            0..=64 => {
                const $W: usize = 1;
                $body
            }
            65..=128 => {
                const $W: usize = 2;
                $body
            }
            129..=1024 => {
                const $W: usize = 16;
                $body
            }
            _ => {
                const $W: usize = 256;
                $body
            }
        }
    };
}
pub(super) use with_words;
