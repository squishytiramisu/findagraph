//! Counting with all vertex subsets at once, for dense graphs.
//!
//! The [fold](super::fold) pays for the partitions of the open vertices, and their number grows
//! faster than `k^k` in the width `k`. On a dense graph nearly all vertices are open at once, and
//! then it is much cheaper to go through the `2^n` vertex sets.
//!
//! The Potts partition function sums over all ways to split the vertices into `q` classes, so it
//! is the coefficient at the full set of a `q`-th power in the algebra of disjoint unions. Three
//! facts turn that into arithmetic on short polynomials (Björklund, Husfeldt, Kaski and Koivisto,
//! *Fourier meets Möbius*, 2007):
//!
//! * a zeta transform that keeps the sizes apart turns disjoint unions into products of
//!   polynomials of degree below `n`, one for each vertex set;
//! * the power of one polynomial costs `n^2`, for **any** exponent. With one vertex as the root,
//!   the function divided by `q` is `f' f^(q - 1)`, so even `q = 0` is an ordinary case, and that
//!   is the one that gives reliability and all values `T(1, y)`;
//! * only the coefficient at the full set is wanted, so there is no transform back, just a sum
//!   with alternating signs.
//!
//! The signs would ruin floating point, so everything is done modulo primes, and the Chinese
//! remainder theorem puts the exact integer together.

use super::exact::Exact;
use super::structure::Structure;

/// Below `2^29.8`, so that a sum of [`MAX_VERTICES`] products fits in 64 bits.
const PRIMES: [u32; 16] = [
    929_999_971, 929_999_953, 929_999_947, 929_999_891, 929_999_887, 929_999_879, 929_999_867, 929_999_827,
    929_999_803, 929_999_797, 929_999_747, 929_999_737, 929_999_729, 929_999_711, 929_999_683, 929_999_647,
];

/// Whole bits that each prime adds to the range of the result.
const BITS_PER_PRIME: usize = 29;

/// Most vertices, which keeps the tables under 180 MB.
pub const MAX_VERTICES: usize = 21;

/// How many primes tell all integers of absolute value below `2^bits` apart. `None` if there are
/// not enough.
pub fn primes_for(bits: usize) -> Option<usize> {
    let count = (bits + 1).div_ceil(BITS_PER_PRIME);
    (count <= PRIMES.len()).then_some(count)
}

/// Arithmetic modulo a prime below `2^30`.
#[derive(Clone, Copy)]
struct Field {
    p: u64,
    /// `2^64 / p`, rounded down.
    inverse: u64,
}

impl Field {
    fn new(p: u32) -> Self {
        Field { p: u64::from(p), inverse: u64::MAX / u64::from(p) }
    }

    #[inline(always)]
    fn reduce(self, x: u64) -> u64 {
        let q = ((u128::from(x) * u128::from(self.inverse)) >> 64) as u64;
        let r = x - q * self.p;
        if r >= self.p { r - self.p } else { r }
    }

    #[inline(always)]
    fn mul(self, a: u64, b: u64) -> u64 {
        self.reduce(a * b)
    }

    fn of(self, x: i64) -> u64 {
        x.rem_euclid(self.p as i64) as u64
    }

    fn power(self, mut base: u64, mut e: u64) -> u64 {
        let mut out = 1;
        while e > 0 {
            if e & 1 == 1 {
                out = self.mul(out, base);
            }
            base = self.mul(base, base);
            e >>= 1;
        }
        out
    }

    fn invert(self, x: u64) -> u64 {
        self.power(x, self.p - 2)
    }
}

/// A sum over the ways to give each vertex one of `colors` colors.
///
/// Each way counts the product of `inside` for each edge with ends of one color and `across` for
/// each other edge. The value of [`Potts::sum`] is that sum divided by `colors`, as a polynomial in
/// `colors`, and then by `divisor^(n - 1)`. The caller knows that this is an integer.
#[derive(Clone, Copy, Debug)]
pub struct Potts {
    pub colors: i64,
    pub inside: i64,
    pub across: i64,
    pub divisor: i64,
}

impl Potts {
    /// The value for a simple graph with 1 to [`MAX_VERTICES`] vertices, if its absolute value is
    /// below `2^bits`. `None` if the graph or the number is too large, or if `across` or `divisor`
    /// is zero modulo one of the primes.
    pub fn sum(self, s: &Structure, bits: usize) -> Option<Exact> {
        if s.n == 0 || s.n > MAX_VERTICES {
            return None;
        }
        let primes = &PRIMES[..primes_for(bits)?];
        let mut nbrs = vec![0u32; s.n];
        for c in &s.cells {
            let (u, v) = (c.ends[0] as usize, c.ends[1] as usize);
            nbrs[u] |= 1 << v;
            nbrs[v] |= 1 << u;
        }
        let residues: Option<Vec<u64>> =
            primes.iter().map(|&p| self.modulo(Field::new(p), &nbrs, s.cells.len())).collect();
        Some(combine(&residues?, primes))
    }

    fn modulo(self, f: Field, nbrs: &[u32], m: usize) -> Option<u64> {
        let (across, divisor) = (f.of(self.across), f.of(self.divisor));
        if across == 0 || divisor == 0 {
            return None;
        }
        let ratio = f.mul(f.of(self.inside), f.invert(across));
        let sum = rooted_power(f, nbrs, f.of(self.colors), ratio);
        let unscaled = f.invert(f.power(divisor, nbrs.len() as u64 - 1));
        Some(f.mul(f.mul(sum, f.power(across, m as u64)), unscaled))
    }
}

/// The coefficient at the full set of `f' f^(q - 1)`, where `f(T)` is `ratio` to the number of
/// edges inside `T`, and `f'` is the same for `T` together with the last vertex.
fn rooted_power(f: Field, nbrs: &[u32], q: u64, ratio: u64) -> u64 {
    let n = nbrs.len() - 1;
    let ranks = n + 1;
    let powers: Vec<u64> = std::iter::successors(Some(1), |&x| Some(f.mul(x, ratio))).take(n + 1).collect();
    let weight = |v: usize, set: usize| powers[(nbrs[v] & set as u32).count_ones() as usize];

    // Row `set` holds the sums over the subsets of `set`, by size: `f`, then `f'`.
    let row = 2 * ranks;
    let mut table = vec![0u32; row << n];
    let mut inside = vec![1u32; 1 << n];
    for set in 0..1usize << n {
        if set > 0 {
            let v = set.trailing_zeros() as usize;
            let rest = set & (set - 1);
            inside[set] = f.mul(u64::from(inside[rest]), weight(v, rest)) as u32;
        }
        let size = set.count_ones() as usize;
        table[set * row + size] = inside[set];
        table[set * row + ranks + size] = f.mul(u64::from(inside[set]), weight(n, set)) as u32;
    }
    drop(inside);
    zeta(&mut table, row, f.p as u32);

    let inverses: Vec<u64> = (0..=n as u64).map(|k| f.invert(k.max(1))).collect();
    let mut total = 0;
    for (chunk, rows) in table.chunks(row * LANES).enumerate() {
        // Side by side, so that one instruction works on several sets.
        let mut plain = [[0u32; LANES]; MAX_VERTICES];
        let mut with_root = [[0u32; LANES]; MAX_VERTICES];
        for (lane, sums) in rows.chunks_exact(row).enumerate() {
            for k in 0..ranks {
                plain[k][lane] = sums[k];
                with_root[k][lane] = sums[ranks + k];
            }
        }
        let values = top_coefficients(f, &plain[..ranks], &with_root[..ranks], q, &inverses);
        for (lane, value) in values.into_iter().enumerate().take(rows.len() / row) {
            let missing = n - (chunk * LANES + lane).count_ones() as usize;
            total += if missing % 2 == 1 { f.p - value } else { value };
        }
    }
    f.reduce(total)
}

const LANES: usize = 8;
type Lanes = [u64; LANES];

#[inline(always)]
fn add_product(sum: &mut Lanes, a: &[u32; LANES], b: &[u32; LANES]) {
    for ((s, &a), &b) in sum.iter_mut().zip(a).zip(b) {
        *s += u64::from(a) * u64::from(b);
    }
}

/// The last coefficient of `f' f^(q - 1)`, for the polynomials `f` and `f'` in each lane.
fn top_coefficients(f: Field, plain: &[[u32; LANES]], with_root: &[[u32; LANES]], q: u64, inverses: &[u64]) -> Lanes {
    let n = plain.len() - 1;
    // For g = f^(q - 1), the rule f g' = (q - 1) f' g says that
    // k g[k] = sum over i of (q i - k) f[i] g[k - i], with i from 1 to k.
    let mut scaled = [[0u32; LANES]; MAX_VERTICES];
    if q != 0 {
        for i in 1..=n {
            let factor = f.mul(q, i as u64);
            scaled[i] = plain[i].map(|x| f.mul(factor, u64::from(x)) as u32);
        }
    }
    let mut power = [[0u32; LANES]; MAX_VERTICES];
    power[0] = [1; LANES];
    for k in 1..=n {
        let (mut gain, mut loss) = ([0; LANES], [0; LANES]);
        for i in 1..=k {
            add_product(&mut loss, &plain[i], &power[k - i]);
        }
        if q != 0 {
            for i in 1..=k {
                add_product(&mut gain, &scaled[i], &power[k - i]);
            }
        }
        for lane in 0..LANES {
            let gained = if q == 0 { 0 } else { f.mul(f.reduce(gain[lane]), inverses[k]) };
            power[k][lane] = f.reduce(gained + f.p - f.reduce(loss[lane])) as u32;
        }
    }
    let mut top = [0; LANES];
    for k in 0..=n {
        add_product(&mut top, &with_root[k], &power[n - k]);
    }
    top.map(|x| f.reduce(x))
}

/// Add to each row the rows of all proper subsets of its index. Halving the table keeps the work
/// inside the cache for all but the first few levels.
fn zeta(table: &mut [u32], row: usize, p: u32) {
    if table.len() == row {
        return;
    }
    let (without, with) = table.split_at_mut(table.len() / 2);
    zeta(without, row, p);
    zeta(with, row, p);
    for (x, &y) in with.iter_mut().zip(&*without) {
        let sum = *x + y;
        *x = sum.min(sum.wrapping_sub(p));
    }
}

/// The integer of least absolute value with these remainders.
fn combine(residues: &[u64], primes: &[u32]) -> Exact {
    // Garner: digits d with x = d0 + d1 p0 + d2 p0 p1 + ...
    let mut digits: Vec<u64> = Vec::with_capacity(primes.len());
    for (i, &p) in primes.iter().enumerate() {
        let f = Field::new(p);
        let (mut known, mut product) = (0, 1);
        for (&d, &before) in digits.iter().zip(primes) {
            known = f.reduce(known + f.mul(product, f.reduce(d)));
            product = f.mul(product, f.reduce(u64::from(before)));
        }
        digits.push(f.mul(f.reduce(residues[i] + f.p - known), f.invert(product)));
    }
    let (x, product) = digits.iter().zip(primes).fold((Exact::from(0), Exact::from(1)), |(sum, product), (&d, &p)| {
        (sum.plus(&product.times(&Exact::from(i128::from(d)))), product.times(&Exact::from(i128::from(p))))
    });
    // The largest digit decides the sign: the caller leaves more than a factor 2 of room.
    let last = primes.len() - 1;
    if digits[last] > u64::from(primes[last]) / 2 { x.plus(&product.negated()) } else { x }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::builders::{regular_circulant, Rng};
    use crate::graph::Graph;

    /// The sum over all maps, by the deletion of edges: `Z = across * Z(without) + (inside - across)
    /// * Z(ends merged)`, divided by the number of colors.
    fn plain(n: usize, edges: &[(usize, usize)], p: Potts) -> i128 {
        let Some((&(u, v), rest)) = edges.split_first() else {
            return i128::from(p.colors).pow(n as u32 - 1);
        };
        if u == v {
            return i128::from(p.inside) * plain(n, rest, p);
        }
        let to = |w: usize| if w == v { u } else { w };
        let merged: Vec<_> = rest.iter().map(|&(a, b)| (to(a), to(b))).collect();
        i128::from(p.across) * plain(n, rest, p) + i128::from(p.inside - p.across) * plain(n - 1, &merged, p)
    }

    #[test]
    fn sums_match_deletion_and_contraction() {
        let mut rng = Rng::new(11);
        for round in 0..60 {
            let n = 1 + round % 8;
            let mut g: Graph<u128> = Graph::empty(n);
            for u in 0..n {
                (u + 1..n).for_each(|v| {
                    if rng.next_usize(10) < 5 && g.m() < 14 {
                        g.add_edge(u, v);
                    }
                });
            }
            let s = Structure::from_graph(&g);
            for colors in [-3, -1, 0, 1, 2, 5] {
                for (inside, across) in [(0, 1), (2, 1), (-4, 1), (10, 3)] {
                    let p = Potts { colors, inside, across, divisor: 1 };
                    let want = plain(n, &g.edge_list(), p);
                    assert_eq!(p.sum(&s, 100), Some(Exact::from(want)), "{p:?} of {g:?}");
                }
            }
        }
    }

    #[test]
    fn large_values_use_as_many_primes_as_they_need() {
        // A cycle: the colorings are (k - 1)^n + (k - 1) for even n.
        let s = Structure::from_graph(&regular_circulant::<u128>(16, 2).unwrap());
        let k = 1_000_000i64;
        let sum = Potts { colors: k, inside: 0, across: 1, divisor: 1 }.sum(&s, 300).unwrap();
        let below = Exact::from(i128::from(k - 1));
        assert_eq!(sum.times(&Exact::from(i128::from(k))), below.power(16).plus(&below));
        assert_eq!(primes_for(16 * BITS_PER_PRIME), None);
    }
}
