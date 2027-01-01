//! Fixed-width vertex sets, the building block of every graph algorithm in this crate.
//!
//! Algorithms are generic over [`Bits`], so graphs with `n <= 128` keep using a plain `u128`
//! while larger ones use [`Wide`]. [`with_row_type!`](crate::with_row_type) picks the narrowest
//! type for a given vertex count.

use std::fmt::Debug;
use std::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign, BitXorAssign, Not};

/// A set of vertices `0..CAPACITY` stored as a fixed number of bits.
pub trait Bits:
    Copy
    + Eq
    + Debug
    + Send
    + Sync
    + 'static
    + BitAnd<Output = Self>
    + BitOr<Output = Self>
    + Not<Output = Self>
    + BitAndAssign
    + BitOrAssign
    + BitXorAssign
{
    /// A type with room for more vertices, for algorithms that add one to a full graph.
    type Wider: Bits;

    /// Number of vertices the set can hold.
    const CAPACITY: usize;
    /// The empty set.
    const ZERO: Self;

    /// The set `{i}`.
    fn bit(i: usize) -> Self;
    /// The set `0..n`.
    fn first(n: usize) -> Self;
    /// Whether `i` is in the set.
    fn has(&self, i: usize) -> bool;
    /// Number of elements.
    fn count_ones(&self) -> u32;
    /// Smallest element, or `CAPACITY` if the set is empty.
    fn trailing_zeros(&self) -> u32;
    /// Remove the smallest element. The set must not be empty.
    fn clear_lowest(&mut self);

    /// The set minus its smallest element. The set must not be empty.
    #[inline]
    fn without_lowest(mut self) -> Self {
        self.clear_lowest();
        self
    }

    /// Every element `>= i` (the empty set if `i >= CAPACITY`).
    #[inline]
    fn at_least(i: usize) -> Self {
        !Self::first(i)
    }
}

impl Bits for u128 {
    type Wider = Wide<4>;

    const CAPACITY: usize = 128;
    const ZERO: Self = 0;

    #[inline]
    fn bit(i: usize) -> Self {
        1u128 << i
    }
    #[inline]
    fn first(n: usize) -> Self {
        if n >= 128 {
            !0
        } else {
            (1u128 << n) - 1
        }
    }
    #[inline]
    fn has(&self, i: usize) -> bool {
        (*self >> i) & 1 == 1
    }
    #[inline]
    fn count_ones(&self) -> u32 {
        u128::count_ones(*self)
    }
    #[inline]
    fn trailing_zeros(&self) -> u32 {
        u128::trailing_zeros(*self)
    }
    #[inline]
    fn clear_lowest(&mut self) {
        *self &= *self - 1;
    }
}

/// A [`Bits`] set of `64 * W` vertices.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wide<const W: usize>([u64; W]);

impl<const W: usize> Bits for Wide<W> {
    type Wider = Wide<{ MAX_CAPACITY / 64 }>;

    const CAPACITY: usize = 64 * W;
    const ZERO: Self = Self([0; W]);

    #[inline]
    fn bit(i: usize) -> Self {
        let mut out = Self::ZERO;
        out.0[i / 64] = 1 << (i % 64);
        out
    }
    #[inline]
    fn first(n: usize) -> Self {
        let mut out = Self::ZERO;
        let full = (n / 64).min(W);
        out.0[..full].fill(!0);
        if full < W {
            out.0[full] = (1u64 << (n % 64)) - 1;
        }
        out
    }
    #[inline]
    fn has(&self, i: usize) -> bool {
        (self.0[i / 64] >> (i % 64)) & 1 == 1
    }
    #[inline]
    fn count_ones(&self) -> u32 {
        self.0.iter().map(|w| w.count_ones()).sum()
    }
    #[inline]
    fn trailing_zeros(&self) -> u32 {
        for (i, w) in self.0.iter().enumerate() {
            if *w != 0 {
                return i as u32 * 64 + w.trailing_zeros();
            }
        }
        Self::CAPACITY as u32
    }
    #[inline]
    fn clear_lowest(&mut self) {
        for w in &mut self.0 {
            if *w != 0 {
                *w &= *w - 1;
                return;
            }
        }
    }
}

impl<const W: usize> BitAnd for Wide<W> {
    type Output = Self;
    #[inline]
    fn bitand(mut self, rhs: Self) -> Self {
        self &= rhs;
        self
    }
}
impl<const W: usize> BitOr for Wide<W> {
    type Output = Self;
    #[inline]
    fn bitor(mut self, rhs: Self) -> Self {
        self |= rhs;
        self
    }
}
impl<const W: usize> Not for Wide<W> {
    type Output = Self;
    #[inline]
    fn not(mut self) -> Self {
        for w in &mut self.0 {
            *w = !*w;
        }
        self
    }
}
impl<const W: usize> BitAndAssign for Wide<W> {
    #[inline]
    fn bitand_assign(&mut self, rhs: Self) {
        for (a, b) in self.0.iter_mut().zip(&rhs.0) {
            *a &= b;
        }
    }
}
impl<const W: usize> BitOrAssign for Wide<W> {
    #[inline]
    fn bitor_assign(&mut self, rhs: Self) {
        for (a, b) in self.0.iter_mut().zip(&rhs.0) {
            *a |= b;
        }
    }
}
impl<const W: usize> BitXorAssign for Wide<W> {
    #[inline]
    fn bitxor_assign(&mut self, rhs: Self) {
        for (a, b) in self.0.iter_mut().zip(&rhs.0) {
            *a ^= b;
        }
    }
}

/// Capacity of the widest type [`with_row_type!`](crate::with_row_type) can pick.
pub const MAX_CAPACITY: usize = 16_384;

/// Evaluate an expression with a type alias bound to the narrowest [`Bits`] type that can hold
/// `n` vertices: `with_row_type!(n, B => solve::<B>(..))`.
///
/// Panics above 16,384 vertices; check with [`check_vertex_count`](crate::graph::check_vertex_count).
#[macro_export]
macro_rules! with_row_type {
    ($n:expr, $B:ident => $body:expr) => {{
        use $crate::graph::bits::Wide;
        match $n {
            0..=128 => { type $B = u128; $body }
            129..=256 => { type $B = Wide<4>; $body }
            257..=512 => { type $B = Wide<8>; $body }
            513..=1024 => { type $B = Wide<16>; $body }
            1025..=4096 => { type $B = Wide<64>; $body }
            4097..=16384 => { type $B = Wide<256>; $body }
            n => panic!("no row type holds {n} vertices"),
        }
    }};
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Check every operation on `B` against a plain `Vec<bool>`.
    fn check<B: Bits>() {
        let cap = B::CAPACITY;
        let to_vec = |b: B| (0..cap).map(|i| b.has(i)).collect::<Vec<_>>();
        let build = |step: usize| {
            let mut b = B::ZERO;
            (0..cap).step_by(step).for_each(|i| b |= B::bit(i));
            b
        };
        let (a, b) = (build(3), build(5));
        let zip = |f: fn(bool, bool) -> bool| -> Vec<bool> {
            to_vec(a).into_iter().zip(to_vec(b)).map(|(x, y)| f(x, y)).collect()
        };
        assert_eq!(to_vec(a & b), zip(|x, y| x && y));
        assert_eq!(to_vec(a | b), zip(|x, y| x || y));
        assert_eq!(to_vec(!a), zip(|x, _| !x));
        let mut x = a;
        x ^= b;
        assert_eq!(to_vec(x), zip(|x, y| x != y));

        let mut rest = a;
        let mut seen = Vec::new();
        while rest != B::ZERO {
            seen.push(rest.trailing_zeros() as usize);
            rest.clear_lowest();
        }
        assert_eq!(seen, (0..cap).step_by(3).collect::<Vec<_>>());
        assert_eq!(a.count_ones() as usize, seen.len());

        for n in [0, 1, 63, 64, 65, 127, 128, cap - 1, cap] {
            assert_eq!(to_vec(B::first(n)), (0..cap).map(|i| i < n).collect::<Vec<_>>());
            assert_eq!(to_vec(B::at_least(n)), (0..cap).map(|i| i >= n).collect::<Vec<_>>());
        }
    }

    #[test]
    fn every_width_matches_a_plain_bool_vector() {
        check::<u128>();
        check::<Wide<4>>();
        check::<Wide<8>>();
        check::<Wide<16>>();
        check::<Wide<64>>();
        check::<Wide<256>>();
    }

    #[test]
    fn row_type_is_wide_enough() {
        for n in [0, 128, 129, 256, 257, 512, 513, 1024, 1025, 4096, 4097, 16384] {
            assert!(with_row_type!(n, B => B::CAPACITY) >= n);
        }
    }
}
