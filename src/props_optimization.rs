//! Trees, covers and ratios: spanning trees, arboricity, binding number and fractional chromatic
//! index.
//!
//! All four are exact. The last three are optima of the form "best ratio over vertex sets". Each
//! starts from a cheap candidate, then looks for a better set by augmenting paths, takes over the
//! ratio of the set it finds, and repeats until there is none.

use crate::bits::Bits;
use crate::graph::Graph;
use std::cmp::Reverse;

/// Names of the properties in this module.
pub const OPTIMIZATION_PROPERTIES: &[&str] = &[
    "num_spanning_trees",
    "arboricity",
    "binding_number",
    "fractional_chromatic_index",
];

/// Evaluate a numeric property of this module. `None` if the name is unknown or the value is
/// undefined.
pub fn eval_optimization_num<B: Bits>(g: &Graph<B>, name: &str) -> Option<f64> {
    match name {
        "num_spanning_trees" => Some(num_spanning_trees(g)),
        "arboricity" => Some(arboricity(g) as f64),
        "binding_number" => binding_number(g).map(ratio),
        "fractional_chromatic_index" => Some(ratio(fractional_chromatic_index(g))),
        _ => None,
    }
}

/// Whether `a / b > c / d`. The products can pass 2^32, which is where `usize` ends in WebAssembly.
fn exceeds((a, b): (usize, usize), (c, d): (usize, usize)) -> bool {
    a as u64 * d as u64 > c as u64 * b as u64
}

/// Both parts are far below 2^53, so the single division rounds correctly.
fn ratio((p, q): (usize, usize)) -> f64 {
    p as f64 / q as f64
}

fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn reduced(p: usize, q: usize) -> (usize, usize) {
    let d = gcd(p, q);
    (p / d, q / d)
}

/// The elements of a set in ascending order.
fn elements<B: Bits>(mut set: B) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        (set != B::ZERO).then(|| {
            let v = set.trailing_zeros() as usize;
            set.clear_lowest();
            v
        })
    })
}

// ---------------------------------------------------------------------------------------------
// Spanning trees
// ---------------------------------------------------------------------------------------------

/// Number of spanning trees, rounded once from the exact integer.
///
/// Eliminating a vertex `v` with edge weights `w` and total `W = Σ w(v, i)` multiplies the count
/// by `W` and adds `w(v, i) w(v, j) / W` to every pair of its neighbors. Nothing is ever
/// subtracted, so floating point gives the count to within a provably tiny relative error. The
/// same elimination modulo enough primes to cover that error then singles out the exact integer.
fn num_spanning_trees<B: Bits>(g: &Graph<B>) -> f64 {
    let n = g.n();
    if n <= 1 {
        return n as f64;
    }
    match log2_trees_at_least(g) {
        None => return 0.0,
        // One bit of margin for the rounding of the logarithms.
        Some(bits) if bits > 1025.0 => return f64::INFINITY,
        Some(_) => {}
    }
    let plan = Elimination::new(g);
    // Weights fit a plain f64 unless the graph is very long and very large.
    let approx = plan
        .product_of_pivots(&PlainFloats)
        .or_else(|| plan.product_of_pivots(&ScaledFloats))
        .expect("scaled weights cannot underflow");
    exact_count(&plan, approx)
}

/// Lower bound on `log2` of the number of spanning trees, or `None` if there are none.
///
/// In breadth-first order from a root, giving every other vertex any one of its earlier neighbors
/// as parent makes a spanning tree, and different choices make different trees.
fn log2_trees_at_least<B: Bits>(g: &Graph<B>) -> Option<f64> {
    let mut reached = B::bit(0);
    let mut placed = B::ZERO;
    let mut queue = Vec::with_capacity(g.n());
    queue.push(0);
    let mut head = 0;
    let mut bits = 0.0;
    while head < queue.len() {
        let u = queue[head];
        head += 1;
        let earlier = (g.row(u) & placed).count_ones();
        if earlier > 1 {
            bits += f64::from(earlier).log2();
        }
        placed |= B::bit(u);
        queue.extend(elements(g.row(u) & !reached));
        reached |= g.row(u);
    }
    (queue.len() == g.n()).then_some(bits)
}

/// The integer number of trees, given its floating-point approximation, as the nearest `f64`.
///
/// Error of the approximation: with `r` vertices left, eliminating one of degree `d <= r` gives new
/// weights as if from an exact step on weights off by at most `d + 4` roundings, plus one for
/// each earlier contribution to the same weight: `n + 4` in all. The count is a polynomial of
/// degree `r - 1` in the weights with positive coefficients, so that step adds at most
/// `(r - 1)(n + 4)` roundings of 2^-53 each. Summed over `r`, with the final product, this stays
/// below `2 n^3` for every `n > 2`, and `n = 2` involves no rounding.
fn exact_count(plan: &Elimination, approx: Scaled) -> f64 {
    let n = plan.n() as f64;
    let error = 2.0 * n * n * n * power_of_two(-53);
    if approx.exponent >= 1025 {
        return f64::INFINITY;
    }
    // An integer `mantissa * 2^shift` at most the count, and `spread` with
    // `count - low < 2^spread`. Half of `error` is slack that absorbs the rounding done here.
    let mantissa = approx.mantissa * (1.0 - error);
    let (mantissa, shift) = if approx.exponent < 62 {
        ((mantissa * power_of_two(approx.exponent)).ceil() as u64, 0)
    } else {
        ((mantissa * power_of_two(52)) as u64, approx.exponent as u64 - 52)
    };
    let spread = approx.exponent as f64 + 1.0 + (3.0 * error).log2();

    // Mixed-radix digits of `count - low`: digit `i` counts multiples of the first `i` primes.
    let mut digits: Vec<(u64, u64)> = Vec::new();
    let mut covered = 0.0;
    let mut primes = PRIMES_BELOW_2_62.iter().map(|&gap| Modulus::new((1 << 62) - gap));
    while covered <= spread {
        let p = primes.next().expect("the count has at most 1025 bits, and spare primes are left");
        // Fails only if the prime divides a pivot; the next one takes over.
        let Some(count) = plan.product_of_pivots(&p) else { continue };
        let low = p.mul(p.residue(mantissa), p.pow(p.residue(2), shift));
        let (mut known, mut radix) = (0, p.one);
        for &(digit, prime) in &digits {
            known = p.add(known, p.mul(p.residue(digit), radix));
            radix = p.mul(radix, p.residue(prime));
        }
        let rest = p.sub(p.sub(count, low), known);
        let inverse = p.inverse(radix).expect("distinct primes are invertible");
        digits.push((p.reduce(u128::from(p.mul(rest, inverse))), p.p));
        covered += 61.9;
    }

    let mut limbs = Vec::new();
    for &(digit, prime) in digits.iter().rev() {
        multiply_add(&mut limbs, prime, digit);
    }
    add_shifted(&mut limbs, mantissa, shift as usize);
    nearest_f64(&limbs)
}

/// `2^k` for the exponents of normal numbers. The library functions need not be exact.
fn power_of_two(k: i64) -> f64 {
    f64::from_bits(((k + 1023) as u64) << 52)
}

/// `x = x * factor + term` on little-endian limbs.
fn multiply_add(x: &mut Vec<u64>, factor: u64, term: u64) {
    let mut carry = u128::from(term);
    for limb in x.iter_mut() {
        carry += u128::from(*limb) * u128::from(factor);
        *limb = carry as u64;
        carry >>= 64;
    }
    x.push(carry as u64);
}

/// `x += term * 2^shift` on little-endian limbs.
fn add_shifted(x: &mut Vec<u64>, term: u64, shift: usize) {
    let start = shift / 64;
    x.resize(x.len().max(start + 2) + 1, 0);
    let mut carry = u128::from(term) << (shift % 64);
    for limb in &mut x[start..] {
        let sum = u128::from(*limb) + (carry & u128::from(u64::MAX));
        *limb = sum as u64;
        carry = (carry >> 64) + (sum >> 64);
    }
}

/// The `f64` nearest to an integer in little-endian limbs, `INFINITY` past the range.
fn nearest_f64(x: &[u64]) -> f64 {
    let Some(top) = x.iter().rposition(|&limb| limb != 0) else {
        return 0.0;
    };
    // The leading 64 bits, the lowest of which also records whether anything follows. The
    // conversion then rounds as it would with all bits at hand.
    let zeros = x[top].leading_zeros();
    let mut lead = x[top] << zeros;
    if top > 0 {
        let next = x[top - 1];
        if zeros > 0 {
            lead |= next >> (64 - zeros);
        }
        let lost = next << zeros != 0 || x[..top - 1].iter().any(|&limb| limb != 0);
        lead |= u64::from(lost);
    }
    lead as f64 * power_of_two(top as i64 * 64 - i64::from(zeros))
}

/// Order in which to eliminate the vertices, and the edges each has when its turn comes.
struct Elimination {
    /// `later[starts[v]..starts[v + 1]]` are the neighbors of the `v`-th vertex, ascending, by
    /// position in the order.
    starts: Vec<usize>,
    later: Vec<u32>,
    /// Whether the edge is one of the graph, with weight 1 to begin with, or was filled in.
    original: Vec<bool>,
}

impl Elimination {
    /// Takes a vertex of least degree each time, which keeps sparse graphs sparse.
    fn new<B: Bits>(g: &Graph<B>) -> Self {
        let n = g.n();
        let mut rows = g.rows().to_vec();
        let mut degree = g.degrees();
        let mut left: Vec<usize> = (0..n).collect();
        let mut position = vec![0u32; n];
        let mut starts = Vec::with_capacity(n + 1);
        let mut later = Vec::with_capacity(2 * g.m());
        let mut original = Vec::with_capacity(2 * g.m());
        for step in 0..n {
            let mut best = 0;
            for (i, &v) in left.iter().enumerate() {
                if degree[v] < degree[left[best]] {
                    best = i;
                }
                if degree[left[best]] <= 1 {
                    break;
                }
            }
            let v = left.swap_remove(best);
            position[v] = step as u32;
            starts.push(later.len());
            let row = rows[v];
            for u in elements(row) {
                later.push(u as u32);
                original.push(g.has_edge(u, v));
                rows[u] |= row;
                rows[u] &= !(B::bit(u) | B::bit(v));
                degree[u] = rows[u].count_ones() as usize;
            }
        }
        starts.push(later.len());

        let mut sorted: Vec<(u32, bool)> = Vec::new();
        for v in 0..n {
            let range = starts[v]..starts[v + 1];
            sorted.clear();
            sorted.extend(range.clone().map(|e| (position[later[e] as usize], original[e])));
            sorted.sort_unstable();
            for (e, &(u, edge)) in range.zip(&sorted) {
                (later[e], original[e]) = (u, edge);
            }
        }
        Self { starts, later, original }
    }

    fn n(&self) -> usize {
        self.starts.len() - 1
    }

    /// Carry out the elimination in the given arithmetic. `None` if that cannot represent a value.
    fn product_of_pivots<A: Arithmetic>(&self, arithmetic: &A) -> Option<A::Product> {
        const NONE: u32 = u32::MAX;
        let n = self.n();
        let mut product = arithmetic.empty_product();
        let mut weight = vec![A::ZERO; self.later.len()];
        let mut inverse = vec![A::ZERO; n];
        let mut row = vec![A::EMPTY_SUM; n];
        // `waiting[v]` starts a list, linked by `link`, of the finished vertices whose next edge
        // to use, at `next`, leads to `v`.
        let mut waiting = vec![NONE; n];
        let mut link = vec![NONE; n];
        let mut next = self.starts.clone();
        for v in 0..n - 1 {
            let range = self.starts[v]..self.starts[v + 1];
            for e in range.clone().filter(|&e| self.original[e]) {
                row[self.later[e] as usize] = arithmetic.one();
            }
            let mut from = waiting[v];
            while from != NONE {
                let u = from as usize;
                from = link[u];
                let (first, end) = (next[u], self.starts[u + 1]);
                let factor = arithmetic.mul(weight[first], inverse[u]);
                next[u] += 1;
                for (&w, &x) in self.later[first + 1..end].iter().zip(&weight[first + 1..end]) {
                    arithmetic.add_product(&mut row[w as usize], factor, x);
                }
                if first + 1 < end {
                    let w = self.later[first + 1] as usize;
                    link[u] = std::mem::replace(&mut waiting[w], u as u32);
                }
            }
            let mut pivot = A::ZERO;
            for e in range.clone() {
                let sum = std::mem::replace(&mut row[self.later[e] as usize], A::EMPTY_SUM);
                weight[e] = arithmetic.finish(sum)?;
                pivot = arithmetic.add(pivot, weight[e]);
            }
            inverse[v] = arithmetic.inverse(pivot)?;
            arithmetic.multiply_into(&mut product, pivot);
            let w = self.later[range.start] as usize;
            link[v] = std::mem::replace(&mut waiting[w], v as u32);
        }
        Some(product)
    }
}

/// Numbers to eliminate with.
trait Arithmetic {
    type Value: Copy;
    /// A sum of products, which may be cheaper to extend than a finished value.
    type Sum: Copy;
    type Product;
    const ZERO: Self::Value;
    const EMPTY_SUM: Self::Sum;

    fn one(&self) -> Self::Sum;
    fn add_product(&self, sum: &mut Self::Sum, a: Self::Value, b: Self::Value);
    /// The value of a sum that is not zero, or `None` if it is out of range.
    fn finish(&self, sum: Self::Sum) -> Option<Self::Value>;
    fn add(&self, a: Self::Value, b: Self::Value) -> Self::Value;
    fn mul(&self, a: Self::Value, b: Self::Value) -> Self::Value;
    /// `None` if there is no inverse.
    fn inverse(&self, a: Self::Value) -> Option<Self::Value>;
    fn empty_product(&self) -> Self::Product;
    fn multiply_into(&self, product: &mut Self::Product, a: Self::Value);
}

/// Ordinary floating point. Refuses weights so small that products of them could lose precision.
struct PlainFloats;

impl Arithmetic for PlainFloats {
    type Value = f64;
    type Sum = f64;
    type Product = Scaled;
    const ZERO: f64 = 0.0;
    const EMPTY_SUM: f64 = 0.0;

    fn one(&self) -> f64 {
        1.0
    }
    #[inline]
    fn add_product(&self, sum: &mut f64, a: f64, b: f64) {
        *sum += a * b;
    }
    #[inline]
    fn finish(&self, sum: f64) -> Option<f64> {
        (sum >= 1e-280).then_some(sum)
    }
    #[inline]
    fn add(&self, a: f64, b: f64) -> f64 {
        a + b
    }
    #[inline]
    fn mul(&self, a: f64, b: f64) -> f64 {
        a * b
    }
    fn inverse(&self, a: f64) -> Option<f64> {
        Some(1.0 / a)
    }
    fn empty_product(&self) -> Scaled {
        Scaled::new(1.0, 0)
    }
    fn multiply_into(&self, product: &mut Scaled, a: f64) {
        *product = Scaled::new(product.mantissa * a, product.exponent);
    }
}

/// `mantissa * 2^exponent` with the mantissa in `[1, 2)`, or zero.
#[derive(Clone, Copy, Debug)]
struct Scaled {
    mantissa: f64,
    exponent: i64,
}

impl Scaled {
    /// `x * 2^exponent` for a normal `x > 0`.
    fn new(x: f64, exponent: i64) -> Self {
        let bits = x.to_bits();
        Self {
            mantissa: f64::from_bits(bits & ((1 << 52) - 1) | 1023 << 52),
            exponent: exponent + (bits >> 52) as i64 - 1023,
        }
    }
}

/// Floating point with an exponent that cannot run out.
struct ScaledFloats;

impl Arithmetic for ScaledFloats {
    type Value = Scaled;
    type Sum = Scaled;
    type Product = Scaled;
    const ZERO: Scaled = Scaled { mantissa: 0.0, exponent: 0 };
    const EMPTY_SUM: Scaled = Self::ZERO;

    fn one(&self) -> Scaled {
        Scaled::new(1.0, 0)
    }
    fn add_product(&self, sum: &mut Scaled, a: Scaled, b: Scaled) {
        *sum = self.add(*sum, self.mul(a, b));
    }
    fn finish(&self, sum: Scaled) -> Option<Scaled> {
        Some(sum)
    }
    fn add(&self, a: Scaled, b: Scaled) -> Scaled {
        if a.mantissa == 0.0 || b.mantissa == 0.0 {
            return if a.mantissa == 0.0 { b } else { a };
        }
        let (high, low) = if a.exponent >= b.exponent { (a, b) } else { (b, a) };
        let gap = (high.exponent - low.exponent).min(100);
        Scaled::new(high.mantissa + low.mantissa * power_of_two(-gap), high.exponent)
    }
    fn mul(&self, a: Scaled, b: Scaled) -> Scaled {
        Scaled::new(a.mantissa * b.mantissa, a.exponent + b.exponent)
    }
    fn inverse(&self, a: Scaled) -> Option<Scaled> {
        Some(Scaled::new(1.0 / a.mantissa, -a.exponent))
    }
    fn empty_product(&self) -> Scaled {
        self.one()
    }
    fn multiply_into(&self, product: &mut Scaled, a: Scaled) {
        *product = self.mul(*product, a);
    }
}

/// `2^62 - gap` is prime for each gap: the twenty largest primes below 2^62, more than the
/// seventeen that a count within the range of `f64` can take.
const PRIMES_BELOW_2_62: [u64; 20] = [
    57, 87, 117, 143, 153, 167, 171, 195, 203, 273, //
    287, 317, 443, 483, 495, 575, 581, 603, 633, 663,
];

/// Arithmetic modulo a prime `p < 2^62`. A value `x` is stored as `x * 2^64 mod p` (Montgomery
/// form), which replaces divisions by multiplications.
struct Modulus {
    p: u64,
    /// `-1 / p` modulo 2^64.
    negated_inverse: u64,
    /// The stored form of 1.
    one: u64,
    /// `2^128 mod p`: the stored form of 2^64.
    square: u64,
}

impl Modulus {
    fn new(p: u64) -> Self {
        // Newton's iteration doubles the number of correct low bits, starting from 3.
        let mut inverse = p;
        for _ in 0..5 {
            inverse = inverse.wrapping_mul(2u64.wrapping_sub(p.wrapping_mul(inverse)));
        }
        let one = ((1u128 << 64) % u128::from(p)) as u64;
        Self {
            p,
            negated_inverse: inverse.wrapping_neg(),
            one,
            square: (u128::from(one) * u128::from(one) % u128::from(p)) as u64,
        }
    }

    /// `x / 2^64 mod p` for `x < p * 2^64`.
    #[inline]
    fn reduce(&self, x: u128) -> u64 {
        let multiple = (x as u64).wrapping_mul(self.negated_inverse);
        let y = ((x + u128::from(multiple) * u128::from(self.p)) >> 64) as u64;
        if y >= self.p { y - self.p } else { y }
    }

    /// The stored form of `x`.
    fn residue(&self, x: u64) -> u64 {
        self.mul(x % self.p, self.square)
    }

    fn sub(&self, a: u64, b: u64) -> u64 {
        if a >= b { a - b } else { a + self.p - b }
    }

    fn pow(&self, mut base: u64, mut exponent: u64) -> u64 {
        let mut out = self.one;
        while exponent > 0 {
            if exponent & 1 == 1 {
                out = self.mul(out, base);
            }
            base = self.mul(base, base);
            exponent >>= 1;
        }
        out
    }
}

impl Arithmetic for Modulus {
    type Value = u64;
    /// Kept below `p * 2^64`, so that one reduction serves the whole sum.
    type Sum = u128;
    type Product = u64;
    const ZERO: u64 = 0;
    const EMPTY_SUM: u128 = 0;

    fn one(&self) -> u128 {
        u128::from(self.square)
    }
    #[inline]
    fn add_product(&self, sum: &mut u128, a: u64, b: u64) {
        *sum += u128::from(a) * u128::from(b);
        let limit = u128::from(self.p) << 64;
        if *sum >= limit {
            *sum -= limit;
        }
    }
    #[inline]
    fn finish(&self, sum: u128) -> Option<u64> {
        Some(self.reduce(sum))
    }
    #[inline]
    fn add(&self, a: u64, b: u64) -> u64 {
        let sum = a + b;
        if sum >= self.p { sum - self.p } else { sum }
    }
    #[inline]
    fn mul(&self, a: u64, b: u64) -> u64 {
        self.reduce(u128::from(a) * u128::from(b))
    }
    /// Extended Euclid. The coefficients alternate in sign, so only their sizes are kept.
    fn inverse(&self, a: u64) -> Option<u64> {
        if a == 0 {
            return None;
        }
        let (mut r0, mut r1) = (self.p, a);
        let (mut t0, mut t1) = (0u64, 1u64);
        let mut negative = false;
        while r1 != 1 {
            let quotient = r0 / r1;
            (r0, r1) = (r1, r0 - quotient * r1);
            (t0, t1) = (t1, t0 + quotient * t1);
            negative = !negative;
        }
        let inverse = if negative { self.p - t1 } else { t1 };
        // Stored `x * 2^64` turned into `1 / (x * 2^64)`; two factors 2^128 restore the form.
        Some(self.mul(self.mul(inverse, self.square), self.square))
    }
    fn empty_product(&self) -> u64 {
        self.one
    }
    fn multiply_into(&self, product: &mut u64, a: u64) {
        *product = self.mul(*product, a);
    }
}

// ---------------------------------------------------------------------------------------------
// Dense subgraphs
// ---------------------------------------------------------------------------------------------

/// The vertices in the order in which one of least degree is removed each time, each with the
/// largest such degree so far, its core number. What is left after each step includes dense
/// subgraphs, which makes good first bounds.
fn peeling<B: Bits>(g: &Graph<B>) -> Vec<(usize, usize)> {
    let n = g.n();
    let mut degree = g.degrees();
    // Vertices sorted by degree, where each is found, and where each degree starts.
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_unstable_by_key(|&v| degree[v]);
    let mut position = vec![0; n];
    let mut start = vec![0; n + 1];
    for (i, &v) in order.iter().enumerate() {
        position[v] = i;
        start[degree[v] + 1] = i + 1;
    }
    for d in 1..=n {
        start[d] = start[d].max(start[d - 1]);
    }
    let mut left = B::first(n);
    for i in 0..n {
        let v = order[i];
        left &= !B::bit(v);
        for u in elements(g.row(v) & left) {
            if degree[u] > degree[v] {
                // Swap `u` with the first vertex of its degree, which then starts one later.
                let d = degree[u];
                let to = start[d];
                let (from, other) = (position[u], order[to]);
                order.swap(from, to);
                (position[u], position[other]) = (to, from);
                start[d] = to + 1;
                degree[u] -= 1;
            }
        }
    }
    order.into_iter().map(|v| (v, degree[v])).collect()
}

/// `(vertices, edges)` of what is left before each step of a [`peeling`], from the last step back.
fn densities<'a, B: Bits>(
    g: &'a Graph<B>,
    order: &'a [(usize, usize)],
) -> impl Iterator<Item = (usize, usize)> + 'a {
    let mut later = B::ZERO;
    let mut edges = 0;
    order.iter().rev().enumerate().map(move |(i, &(v, _))| {
        edges += (g.row(v) & later).count_ones() as usize;
        later |= B::bit(v);
        (i + 1, edges)
    })
}

/// Least number of forests that cover the edges: by Nash-Williams, the largest value of
/// `ceil(e(S) / (|S| - 1))`, where `e(S)` counts the edges inside `S`.
///
/// For a vertex `r`, no set with `r` in it needs more than `k` forests exactly when the edges can
/// be directed so that `r` has no outgoing edge and every other vertex at most `k`. One orientation is
/// kept and moved from vertex to vertex by reversing paths.
fn arboricity<B: Bits>(g: &Graph<B>) -> usize {
    if g.m() == 0 {
        return 0;
    }
    let order = peeling(g);
    let most = order.iter().map(|&(_, d)| d).max().unwrap_or(0);
    let least = densities(g, &order)
        .filter(|&(size, _)| size > 1)
        .map(|(size, edges)| edges.div_ceil(size - 1))
        .max()
        .unwrap_or(0);
    if least == most {
        return least;
    }
    // A smallest set that needs more than `k` forests has all degrees above `k`, so it is in the
    // (k+1)-core: what is left when such a vertex is first removed.
    let core = &order[order.iter().position(|&(_, d)| d > least).unwrap_or(order.len())..];
    let mut out = vec![B::ZERO; g.n()];
    let mut later = B::ZERO;
    for &(v, _) in core.iter().rev() {
        out[v] = g.row(v) & later;
        later |= B::bit(v);
    }
    let mut orientation = Orientation {
        limit: least,
        spare: B::ZERO,
        parent: vec![0; g.n()],
        queue: Vec::with_capacity(core.len()),
        out,
    };
    orientation.find_spare(core);
    for &(v, _) in core {
        while orientation.out[v].count_ones() as usize > orientation.limit {
            orientation.relieve(v, core);
        }
    }
    // More than `k (|S| - 1)` edges need more than `2k` vertices, so the last `2k` need no check:
    // such a set would include an earlier vertex.
    for (i, &(v, _)) in core.iter().enumerate() {
        while i + 2 * orientation.limit < core.len() && orientation.out[v] != B::ZERO {
            orientation.relieve(v, core);
        }
    }
    orientation.limit
}

/// Edge directions with at most `limit` edges out of a vertex, once every vertex is relieved.
struct Orientation<B> {
    limit: usize,
    out: Vec<B>,
    /// Vertices with fewer than `limit` outgoing edges.
    spare: B,
    parent: Vec<usize>,
    queue: Vec<usize>,
}

impl<B: Bits> Orientation<B> {
    fn find_spare(&mut self, core: &[(usize, usize)]) {
        self.spare = B::ZERO;
        for &(v, _) in core {
            if (self.out[v].count_ones() as usize) < self.limit {
                self.spare |= B::bit(v);
            }
        }
    }

    /// Take one outgoing edge off `root` by reversing a path to a vertex with room. If there is
    /// none, the vertices reached keep all their edges among themselves: raise the limit to what
    /// that set needs.
    fn relieve(&mut self, root: usize, core: &[(usize, usize)]) {
        let mut reached = B::bit(root);
        self.queue.clear();
        self.queue.push(root);
        let mut head = 0;
        while head < self.queue.len() {
            let u = self.queue[head];
            head += 1;
            let new = self.out[u] & !reached;
            let ends = new & self.spare;
            if ends != B::ZERO {
                let end = ends.trailing_zeros() as usize;
                self.parent[end] = u;
                self.reverse_path(root, end);
                return;
            }
            reached |= new;
            for v in elements(new) {
                self.parent[v] = u;
                self.queue.push(v);
            }
        }
        let edges: usize = self.queue.iter().map(|&v| self.out[v].count_ones() as usize).sum();
        self.limit = edges.div_ceil(self.queue.len() - 1);
        self.find_spare(core);
    }

    fn reverse_path(&mut self, root: usize, end: usize) {
        let mut v = end;
        while v != root {
            let u = self.parent[v];
            self.out[u] &= !B::bit(v);
            self.out[v] |= B::bit(u);
            v = u;
        }
        if self.out[end].count_ones() as usize == self.limit {
            self.spare &= !B::bit(end);
        }
        if (self.out[root].count_ones() as usize) < self.limit {
            self.spare |= B::bit(root);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Binding number
// ---------------------------------------------------------------------------------------------

/// Least `|N(S)| / |S|` over nonempty sets `S` whose neighborhoods leave out some vertex.
///
/// If `x` is left out, `S` is any set of vertices not adjacent to `x`. By Hall's theorem all of
/// these have ratio at least `p / q` exactly when each such vertex can send `p` units to its
/// neighbors with none receiving more than `q`. One such flow is kept from one `x` to the next.
fn binding_number<B: Bits>(g: &Graph<B>) -> Option<(usize, usize)> {
    let n = g.n();
    let least = (0..n).map(|v| g.degree(v)).min()?;
    if least == 0 {
        return Some((0, 1));
    }
    // The vertices not adjacent to one of least degree.
    let mut supply = Supply::new(g, reduced(n - 1, n - least));
    // Go from `x` to vertices that share a neighbor with it where possible: little of the flow then
    // changes, and what does change is close by.
    let mut stacked = B::ZERO;
    let mut stack = Vec::with_capacity(n);
    for start in 0..n {
        if !stacked.has(start) {
            stacked |= B::bit(start);
            stack.push(start);
        }
        while let Some(x) = stack.pop() {
            for w in elements(g.row(x)) {
                stack.extend(elements(g.row(w) & !stacked));
                stacked |= g.row(w);
            }
            if supply.settle(x, least) {
                return Some(supply.ratio);
            }
        }
    }
    Some(supply.ratio)
}

/// A flow in which every vertex sends up to `p` units to neighbors that receive up to `q` each.
struct Supply<'a, B: Bits> {
    g: &'a Graph<B>,
    /// The candidate `(p, q)`.
    ratio: (usize, usize),
    sent: Vec<usize>,
    /// Units each vertex can still receive, and the vertices for which that is not 0.
    room: Vec<usize>,
    open: B,
    /// The vertices each one receives from.
    senders: Vec<B>,
    /// The directed edges of `u` are `starts[u]..starts[u + 1]`, by receiver, with their units.
    starts: Vec<usize>,
    receiver: Vec<usize>,
    units: Vec<usize>,
    /// The sender that reached each receiver, and the receiver that led back to each sender.
    reached_from: Vec<usize>,
    led_back: Vec<usize>,
    queue: Vec<usize>,
}

impl<'a, B: Bits> Supply<'a, B> {
    fn new(g: &'a Graph<B>, ratio: (usize, usize)) -> Self {
        let n = g.n();
        let mut starts = Vec::with_capacity(n + 1);
        let mut receiver = Vec::with_capacity(2 * g.m());
        starts.push(0);
        for u in 0..n {
            receiver.extend(elements(g.row(u)));
            starts.push(receiver.len());
        }
        Self {
            g,
            ratio,
            sent: vec![0; n],
            room: vec![ratio.1; n],
            open: B::first(n),
            senders: vec![B::ZERO; n],
            units: vec![0; receiver.len()],
            starts,
            receiver,
            reached_from: vec![0; n],
            led_back: vec![0; n],
            queue: Vec::with_capacity(n),
        }
    }

    fn restart(&mut self, ratio: (usize, usize)) {
        self.ratio = ratio;
        self.sent.fill(0);
        self.room.fill(ratio.1);
        self.open = B::first(self.g.n());
        self.senders.fill(B::ZERO);
        self.units.fill(0);
    }

    /// Lower the ratio to the least one of the sets of vertices not adjacent to `x`, if that is
    /// less. Returns whether the ratio is now final. `least` is the minimum degree.
    fn settle(&mut self, x: usize, least: usize) -> bool {
        let n = self.g.n();
        loop {
            let (p, q) = self.ratio;
            // Such a set has at most `n - d(x)` vertices, and its neighborhood at least `least`.
            if p > q && least * q >= p * (n - self.g.degree(x)) {
                return false;
            }
            // A set with `|N(S)| < |S|` leaves out a vertex anyway, so from a ratio of 1 down, one
            // flow from all vertices settles every `x`.
            let exempt = if p > q { self.g.row(x) } else { B::ZERO };
            if elements(B::first(n) & !exempt).all(|u| self.supply_all(u, exempt)) {
                return p <= q;
            }
        }
    }

    /// Send all `p` units from `u`. Returns `false` if the ratio was lowered instead.
    fn supply_all(&mut self, u: usize, exempt: B) -> bool {
        while self.sent[u] < self.ratio.0 {
            if !self.send(u, exempt) {
                return false;
            }
        }
        true
    }

    fn edge(&self, u: usize, v: usize) -> usize {
        let start = self.starts[u];
        start + self.receiver[start..self.starts[u + 1]].partition_point(|&w| w < v)
    }

    /// Send more units from `u` along a shortest path, which ends at a vertex with room or by
    /// taking units back from an `exempt` sender. If there is no path, the senders reached fill
    /// their whole neighborhood and still have units left: start again from that set's ratio
    /// and return `false`.
    fn send(&mut self, u: usize, exempt: B) -> bool {
        let mut senders = B::bit(u);
        let mut receivers = B::ZERO;
        self.queue.clear();
        self.queue.push(u);
        let mut head = 0;
        while head < self.queue.len() {
            let w = self.queue[head];
            head += 1;
            let new = self.g.row(w) & !receivers;
            let ends = new & self.open;
            if ends != B::ZERO {
                let v = ends.trailing_zeros() as usize;
                self.reached_from[v] = w;
                self.push_units(u, v, None);
                return true;
            }
            receivers |= new;
            for v in elements(new) {
                self.reached_from[v] = w;
                let back = self.senders[v] & exempt;
                if back != B::ZERO {
                    self.push_units(u, v, Some(back.trailing_zeros() as usize));
                    return true;
                }
                let back = self.senders[v] & !senders;
                senders |= back;
                for s in elements(back) {
                    self.led_back[s] = v;
                    self.queue.push(s);
                }
            }
        }
        self.restart(reduced(receivers.count_ones() as usize, senders.count_ones() as usize));
        false
    }

    /// Push as much as fits along the path found from `u` to `end`, at the expense of the sender
    /// `loser` if there is one, else into the room of `end`.
    fn push_units(&mut self, u: usize, end: usize, loser: Option<usize>) {
        let last = match loser {
            Some(s) => self.units[self.edge(s, end)],
            None => self.room[end],
        };
        let mut amount = last.min(self.ratio.0 - self.sent[u]);
        let mut s = self.reached_from[end];
        while s != u {
            let v = self.led_back[s];
            amount = amount.min(self.units[self.edge(s, v)]);
            s = self.reached_from[v];
        }

        match loser {
            Some(s) => {
                self.take_back(s, end, amount);
                self.sent[s] -= amount;
            }
            None => {
                self.room[end] -= amount;
                if self.room[end] == 0 {
                    self.open &= !B::bit(end);
                }
            }
        }
        let mut v = end;
        loop {
            let s = self.reached_from[v];
            let e = self.edge(s, v);
            self.units[e] += amount;
            self.senders[v] |= B::bit(s);
            if s == u {
                break;
            }
            v = self.led_back[s];
            self.take_back(s, v, amount);
        }
        self.sent[u] += amount;
    }

    fn take_back(&mut self, s: usize, v: usize, amount: usize) {
        let e = self.edge(s, v);
        self.units[e] -= amount;
        if self.units[e] == 0 {
            self.senders[v] &= !B::bit(s);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Fractional chromatic index
// ---------------------------------------------------------------------------------------------

/// `max(Δ, 2 e(S) / (|S| - 1) over odd sets S of at least 3 vertices)`, by Edmonds.
fn fractional_chromatic_index<B: Bits>(g: &Graph<B>) -> (usize, usize) {
    let mut degrees = g.degrees();
    degrees.sort_unstable_by_key(|&d| Reverse(d));
    let mut best = (degrees.first().copied().unwrap_or(0), 1);
    // In a bipartite graph the odd sets never exceed the maximum degree.
    if g.m() == 0 || g.is_bipartite() {
        return best;
    }
    if may_have_denser_odd_set(&degrees, best) {
        let order = peeling(g);
        for (size, edges) in densities(g, &order) {
            if size % 2 == 1 && size > 1 && exceeds((2 * edges, size - 1), best) {
                best = (2 * edges, size - 1);
            }
        }
        best = reduced(best.0, best.1);
    }
    while may_have_denser_odd_set(&degrees, best) {
        match denser_odd_set(g, best) {
            Some(set) => {
                let ends: usize =
                    elements(set).map(|v| (g.row(v) & set).count_ones() as usize).sum();
                best = reduced(ends, set.count_ones() as usize - 1);
            }
            None => break,
        }
    }
    best
}

/// Quick test for a set as in [`denser_odd_set`], by sizes and degrees (sorted, largest first).
///
/// `2 e(S) <= |S| (|S| - 1)` forces `|S| > p / q`. Also `2 e(S)` is at most the sum of the degrees,
/// so the values `p - q d(v)` over `S` must add up to less than `p`.
fn may_have_denser_odd_set(degrees: &[usize], (p, q): (usize, usize)) -> bool {
    let size = (p / q + 1) | 1;
    size <= degrees.len()
        && degrees[..size].iter().map(|&d| (p - q * d) as u64).sum::<u64>() < p as u64
}

/// An odd set `S` with `2 e(S) / (|S| - 1) > p / q`, if there is one. Needs `p / q >= Δ`.
///
/// Give every edge capacity `q` and join each vertex `v` to an extra node by capacity `p - q d(v)`,
/// so that every vertex has total `p`. The capacity leaving `S` is then `p |S| - 2 q e(S)`,
/// and `S` is what we want exactly when that is below `p`. So this asks for a cut below `p` with an odd number
/// of vertices on the side without the extra node. Calling the extra node odd if `n` is odd, both
/// sides of such a cut hold an odd number of odd nodes.
///
/// Following Padberg and Rao, take a smallest cut `X` between two odd nodes `s` and `t`.
/// - If it is at least `p`, no wanted cut separates `s` from `t`, so they can be merged.
/// - If it is below `p` and odd, it is wanted.
/// - Otherwise some wanted cut, if any exists, has a side inside `X` or inside its complement `Y`,
///   so both can be searched with the other merged into one even node. Proof: let `C` be wanted.
///   As `X` is even, `C ∩ X` and `X \ C` have equal parity, and so have the two parts of `Y`; one
///   pair is odd, say that of `X`. Swap `C` with its complement if needed so that `t ∉ C`. Then
///   `C ∪ X` separates `s` from `t`, so it is no smaller than `X`, and by submodularity `C ∩ X`
///   is no larger than `C`: it is wanted and inside `X`. For `Y`, exchange `s` and `t`.
///
/// Every step leaves fewer odd nodes in each part, so there are fewer than `n + 1` flows.
fn denser_odd_set<B: Bits>(g: &Graph<B>, (p, q): (usize, usize)) -> Option<B> {
    let n = g.n();
    let mut edges = Vec::with_capacity(g.m() + n);
    for u in 0..n {
        edges.extend(elements(g.row(u)).take_while(|&v| v < u).map(|v| (u, v, q)));
        let slack = p - q * g.degree(u);
        if slack > 0 {
            edges.push((u, n, slack));
        }
    }
    let mut odd = vec![true; n + 1];
    odd[n] = n % 2 == 1;
    let mut parts = vec![Contraction { node_of: (0..=n).collect(), odd, edges }];
    let mut network = Network::default();
    while let Some(mut part) = parts.pop() {
        while let Some((s, t)) = part.odd_pair() {
            if network.flow_reaches(&part, s, t, p) {
                part.merge(s, t);
                continue;
            }
            // The nodes still reachable from `s` are one side of a smallest cut.
            let side = &network.reached;
            if (0..side.len()).filter(|&v| side[v] && part.odd[v]).count() % 2 == 1 {
                let outer = side[part.node_of[n]];
                let mut set = B::ZERO;
                for v in (0..n).filter(|&v| side[part.node_of[v]] != outer) {
                    set |= B::bit(v);
                }
                return Some(set);
            }
            parts.push(part.without(side, true));
            part = part.without(side, false);
        }
    }
    None
}

/// A capacitated graph whose nodes are groups of the original ones. Parallel edges are allowed.
struct Contraction {
    node_of: Vec<usize>,
    /// Whether each node holds an odd number of odd original nodes.
    odd: Vec<bool>,
    edges: Vec<(usize, usize, usize)>,
}

impl Contraction {
    /// Two odd nodes, adjacent if the first one has an odd neighbor.
    fn odd_pair(&self) -> Option<(usize, usize)> {
        let s = self.odd.iter().position(|&odd| odd)?;
        let neighbor = self.edges.iter().find_map(|&(u, v, _)| match (u == s, v == s) {
            (true, _) if self.odd[v] => Some(v),
            (_, true) if self.odd[u] => Some(u),
            _ => None,
        });
        // The number of odd nodes is even, so there is another one.
        let t = neighbor.or_else(|| (s + 1..self.odd.len()).find(|&v| self.odd[v]))?;
        Some((s, t))
    }

    /// Merge the odd nodes `s` and `t` into an even one. The last node takes the free number.
    fn merge(&mut self, s: usize, t: usize) {
        let last = self.odd.len() - 1;
        self.odd[s] = false;
        self.odd.swap_remove(t);
        // If `s` is the last node it moves to `t`, and `t` must go along.
        let rename = |v: usize| match v {
            _ if v == s || v == t => if s == last { t } else { s },
            _ if v == last => t,
            _ => v,
        };
        self.node_of.iter_mut().for_each(|v| *v = rename(*v));
        self.edges.retain_mut(|(u, v, _)| {
            (*u, *v) = (rename(*u), rename(*v));
            u != v
        });
    }

    /// Merge all nodes with `side[v] == merged` into one even node.
    fn without(&self, side: &[bool], merged: bool) -> Self {
        let mut odd = vec![false];
        let number: Vec<usize> = (0..side.len())
            .map(|v| {
                if side[v] == merged {
                    return 0;
                }
                odd.push(self.odd[v]);
                odd.len() - 1
            })
            .collect();
        let edges = self.edges.iter().map(|&(u, v, c)| (number[u], number[v], c));
        Self {
            node_of: self.node_of.iter().map(|&v| number[v]).collect(),
            odd,
            edges: edges.filter(|&(u, v, _)| u != v).collect(),
        }
    }
}

/// Residual network of a [`Contraction`], with buffers kept from one flow to the next.
#[derive(Default)]
struct Network {
    /// First arc out of each node, and the arc after each arc. Arc `a ^ 1` is the reverse of `a`.
    first: Vec<usize>,
    next: Vec<usize>,
    to: Vec<usize>,
    capacity: Vec<usize>,
    reached: Vec<bool>,
    /// The arc by which each node was reached.
    via: Vec<usize>,
    queue: Vec<usize>,
}

impl Network {
    /// Whether `limit` units can flow from `s` to `t`. If not, `reached` is the side of `s` in a
    /// smallest cut.
    fn flow_reaches(&mut self, graph: &Contraction, s: usize, t: usize, limit: usize) -> bool {
        const NONE: usize = usize::MAX;
        let n = graph.odd.len();
        self.first.clear();
        self.first.resize(n, NONE);
        self.via.resize(n, NONE);
        self.next.clear();
        self.to.clear();
        self.capacity.clear();
        for &(u, v, c) in &graph.edges {
            for (from, to) in [(u, v), (v, u)] {
                self.next.push(std::mem::replace(&mut self.first[from], self.to.len()));
                self.to.push(to);
                self.capacity.push(c);
            }
        }
        // Fill wide paths first. Capacities like `q` and `p - q d(v)` can differ a thousandfold,
        // and shortest paths alone would then go through the narrow ones in tiny steps.
        let widest = self.capacity.iter().copied().max().unwrap_or(0).min(limit).max(1);
        let mut width = 1 << widest.ilog2();
        let mut flow = 0;
        while flow < limit {
            self.reached.clear();
            self.reached.resize(n, false);
            self.reached[s] = true;
            self.queue.clear();
            self.queue.push(s);
            let mut head = 0;
            while head < self.queue.len() && !self.reached[t] {
                let mut a = self.first[self.queue[head]];
                head += 1;
                while a != NONE {
                    let v = self.to[a];
                    if self.capacity[a] >= width && !self.reached[v] {
                        self.reached[v] = true;
                        self.via[v] = a;
                        self.queue.push(v);
                    }
                    a = self.next[a];
                }
            }
            if !self.reached[t] {
                if width == 1 {
                    return false;
                }
                width /= 2;
                continue;
            }
            let mut amount = limit - flow;
            let mut v = t;
            while v != s {
                amount = amount.min(self.capacity[self.via[v]]);
                v = self.to[self.via[v] ^ 1];
            }
            v = t;
            while v != s {
                self.capacity[self.via[v]] -= amount;
                self.capacity[self.via[v] ^ 1] += amount;
                v = self.to[self.via[v] ^ 1];
            }
            flow += amount;
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bits::Wide;
    use crate::builders::Rng;
    use crate::graph::BitGraph;
    use crate::graph6::{decode_graph6, encode_graph6};

    fn graph<B: Bits>(n: usize, edges: impl IntoIterator<Item = (usize, usize)>) -> Graph<B> {
        let mut g = Graph::empty(n);
        for (u, v) in edges {
            g.add_edge(u, v);
        }
        g
    }

    fn complete<B: Bits>(n: usize) -> Graph<B> {
        graph(n, (0..n).flat_map(|v| (0..v).map(move |u| (u, v))))
    }

    fn cycle<B: Bits>(n: usize) -> Graph<B> {
        graph(n, (0..n).map(|v| (v, (v + 1) % n)))
    }

    fn path<B: Bits>(n: usize) -> Graph<B> {
        graph(n, (1..n).map(|v| (v - 1, v)))
    }

    fn complete_bipartite(a: usize, b: usize) -> BitGraph {
        graph(a + b, (0..a).flat_map(|u| (a..a + b).map(move |v| (u, v))))
    }

    fn petersen() -> BitGraph {
        graph(10, (0..5).flat_map(|i| [(i, (i + 1) % 5), (i, i + 5), (i + 5, (i + 2) % 5 + 5)]))
    }

    fn random<B: Bits>(n: usize, percent: u64, rng: &mut Rng) -> Graph<B> {
        let mut g = Graph::empty(n);
        for v in 0..n {
            for u in 0..v {
                if rng.next_u64() % 100 < percent {
                    g.add_edge(u, v);
                }
            }
        }
        g
    }

    /// `n` vertices of degree at most `d`, almost all of degree `d`: what makes odd sets matter.
    fn near_regular(n: usize, d: usize, rng: &mut Rng) -> BitGraph {
        let mut g = BitGraph::empty(n);
        for _ in 0..20 * n * d {
            let (u, v) = (rng.next_usize(n), rng.next_usize(n));
            if g.degree(u) < d && g.degree(v) < d {
                g.add_edge(u, v);
            }
        }
        g
    }

    fn samples(count: usize) -> Vec<BitGraph> {
        let mut rng = Rng::new(11);
        (0..count)
            .map(|i| {
                let n = 1 + i % 8;
                if i % 3 == 0 {
                    near_regular(n, 2 + i % 4, &mut rng)
                } else {
                    random(n, 15 + (i as u64 * 7) % 80, &mut rng)
                }
            })
            .collect()
    }

    /// `(|S|, e(S), |N(S)|)` for every nonempty set `S`.
    fn sets(g: &BitGraph) -> impl Iterator<Item = (usize, usize, usize)> + '_ {
        (1u128..1 << g.n()).map(|set| {
            let ends: u32 = elements(set).map(|v| (g.row(v) & set).count_ones()).sum();
            let around = elements(set).fold(0, |all, v| all | g.row(v));
            (set.count_ones() as usize, ends as usize / 2, around.count_ones() as usize)
        })
    }

    /// Spanning trees by deleting and contracting edges, as edge multiplicities.
    fn trees_by_definition(
        edges: &[(usize, usize)],
        groups: &mut Vec<usize>,
        joined: usize,
    ) -> u64 {
        if joined == groups.len() {
            return 1;
        }
        let Some((&(u, v), rest)) = edges.split_first() else {
            return 0;
        };
        let mut count = trees_by_definition(rest, groups, joined);
        let (a, b) = (groups[u], groups[v]);
        if a != b {
            let before = groups.clone();
            groups.iter_mut().filter(|x| **x == a).for_each(|x| *x = b);
            count += trees_by_definition(rest, groups, joined + 1);
            *groups = before;
        }
        count
    }

    #[test]
    fn matches_the_definitions_on_small_graphs() {
        for g in samples(300) {
            let name = encode_graph6(&g);
            let n = g.n();
            if g.m() <= 13 {
                let trees = trees_by_definition(&g.edge_list(), &mut (0..n).collect(), 1);
                assert_eq!(num_spanning_trees(&g), trees as f64, "{name}");
            }
            let forests = sets(&g).filter(|s| s.0 > 1).map(|(s, e, _)| e.div_ceil(s - 1)).max();
            assert_eq!(arboricity(&g), forests.unwrap_or(0), "{name}");
            let binding = sets(&g)
                .filter(|s| s.2 < n)
                .map(|(s, _, around)| around as f64 / s as f64)
                .fold(f64::INFINITY, f64::min);
            assert_eq!(binding_number(&g).map(ratio), Some(binding), "{name}");
            let index = sets(&g)
                .filter(|s| s.0 % 2 == 1 && s.0 > 1)
                .map(|(s, e, _)| (2 * e) as f64 / (s - 1) as f64)
                .fold(g.degrees().into_iter().max().unwrap_or(0) as f64, f64::max);
            assert_eq!(ratio(fractional_chromatic_index(&g)), index, "{name}");
        }
    }

    /// Graphs in which an even cut is the smallest between two odd nodes, and the wanted set lies
    /// on one side of it. Values from the definition.
    #[test]
    fn odd_sets_behind_even_cuts_are_found() {
        let index = |g6: &str| {
            let g: BitGraph = decode_graph6(g6).unwrap();
            // Numbered backwards, the wanted set is on the other side of the cut.
            let last = g.n() - 1;
            let back = graph(g.n(), g.edge_list().into_iter().map(|(u, v)| (last - u, last - v)));
            assert_eq!(fractional_chromatic_index::<u128>(&back), fractional_chromatic_index(&g));
            ratio(fractional_chromatic_index(&g))
        };
        for g6 in ["G?H@QG", "GAG@Q_", "GAHPO?", "GA_CQ_"] {
            assert_eq!(index(g6), 3.0, "{g6}");
        }
        for g6 in ["GDQdaO", "GKOkaW"] {
            assert_eq!(index(g6), 3.5, "{g6}");
        }
    }

    #[test]
    fn small_and_edgeless_graphs() {
        let values = |n: usize| {
            let g = BitGraph::empty(n);
            OPTIMIZATION_PROPERTIES.iter().map(|p| eval_optimization_num(&g, p)).collect::<Vec<_>>()
        };
        assert_eq!(values(0), [Some(0.0), Some(0.0), None, Some(0.0)]);
        assert_eq!(values(1), [Some(1.0), Some(0.0), Some(0.0), Some(0.0)]);
        assert_eq!(values(3), [Some(0.0); 4]);
        assert_eq!(eval_optimization_num(&BitGraph::empty(1), "wiener_index"), None);
    }

    #[test]
    fn known_tree_counts() {
        assert_eq!(num_spanning_trees(&petersen()), 2000.0);
        assert_eq!(num_spanning_trees(&cycle::<u128>(100)), 100.0);
        // a^(b-1) b^(a-1).
        assert_eq!(num_spanning_trees(&complete_bipartite(3, 5)), 81.0 * 25.0);
        // Cayley: n^(n-2), on both sides of what an f64 can hold.
        assert_eq!(num_spanning_trees(&complete::<u128>(24)), 2315513501476187716057433112576.0);
        assert_eq!(num_spanning_trees(&complete::<Wide<4>>(143)), 7.9869558281451e303);
        assert_eq!(num_spanning_trees(&complete::<Wide<4>>(144)), 3.072372558895055e306);
        assert_eq!(num_spanning_trees(&complete::<Wide<4>>(145)), f64::INFINITY);
        assert_eq!(num_spanning_trees(&complete::<Wide<4>>(200)), f64::INFINITY);
        // Two components.
        assert_eq!(num_spanning_trees(&graph::<u128>(4, [(0, 1), (2, 3)])), 0.0);
    }

    #[test]
    fn tree_counts_do_not_depend_on_the_arithmetic() {
        let mut rng = Rng::new(3);
        for i in 0..40 {
            let g: BitGraph = random(12 + i, 30 + i as u64, &mut rng);
            if log2_trees_at_least(&g).is_none() {
                continue;
            }
            let plan = Elimination::new(&g);
            let plain = plan.product_of_pivots(&PlainFloats).unwrap();
            let scaled = plan.product_of_pivots(&ScaledFloats).unwrap();
            assert_eq!(plain.exponent, scaled.exponent);
            assert!((plain.mantissa - scaled.mantissa).abs() < 1e-13);
            // Any approximation within the error bound must lead to the same integer.
            let off = |by: f64| Scaled::new(plain.mantissa * by, plain.exponent);
            let count = exact_count(&plan, plain);
            assert_eq!(count, exact_count(&plan, scaled));
            assert_eq!(count, exact_count(&plan, off(1.0 + 1e-13)));
            assert_eq!(count, exact_count(&plan, off(1.0 - 1e-13)));
        }
    }

    #[test]
    fn scaled_floats_hold_what_plain_ones_cannot() {
        // A hub joined to a path of 702 vertices, eliminated from one end of the path but keeping
        // that end itself: its weight to the rest of the path shrinks geometrically. The order is
        // the inside of the path, its far end, its near end, the hub.
        let inside = 700;
        let (far, near, hub) = (inside as u32, inside as u32 + 1, inside as u32 + 2);
        let mut plan = Elimination { starts: vec![0], later: Vec::new(), original: Vec::new() };
        for v in 0..far {
            plan.later.extend([v + 1, near, hub]);
            plan.original.extend([true, v == 0, true]);
            plan.starts.push(plan.later.len());
        }
        plan.later.extend([near, hub, hub]);
        plan.original.extend([false, true, true]);
        plan.starts.extend([3 * inside + 2, 3 * inside + 3, 3 * inside + 3]);
        assert!(plan.product_of_pivots(&PlainFloats).is_none());
        // Such a graph has F(2 * 702) spanning trees.
        let approx = plan.product_of_pivots(&ScaledFloats).unwrap();
        assert_eq!(exact_count(&plan, approx), 1.1726324517586747e293);
        let fan = graph::<Wide<16>>(703, (0..702).flat_map(|v| [(v, 702), (v, (v + 1).min(701))]));
        assert_eq!(num_spanning_trees(&fan), 1.1726324517586747e293);
    }

    #[test]
    fn integers_round_once_to_the_nearest_float() {
        assert_eq!(nearest_f64(&[]), 0.0);
        assert_eq!(nearest_f64(&[7, 0]), 7.0);
        // 2^64 + 2^11 is halfway between two floats and goes to the even one, 2^64.
        assert_eq!(nearest_f64(&[1 << 11, 1]), 2f64.powi(64));
        assert_eq!(nearest_f64(&[(1 << 11) + 1, 1]), 2f64.powi(64) + 4096.0);
        assert_eq!(nearest_f64(&[1, 1 << 11, 1]), (2f64.powi(64) + 4096.0) * 2f64.powi(64));
        let mut largest = vec![u64::MAX; 16];
        assert_eq!(nearest_f64(&largest), f64::INFINITY);
        largest[15] = !(1 << 10);
        largest[14] = 0;
        assert_eq!(nearest_f64(&largest), f64::MAX);
    }

    #[test]
    fn known_ratios() {
        let index = |g: &BitGraph| ratio(fractional_chromatic_index(g));
        for n in 2..30 {
            let k = complete(n);
            assert_eq!(arboricity(&k), n.div_ceil(2), "K{n}");
            assert_eq!(binding_number(&k), Some((n - 1, 1)), "K{n}");
            // K_n has a perfect matching around every edge if n is even; the whole of it is an
            // odd set if not.
            assert_eq!(index(&k), (n - 1 + n % 2) as f64, "K{n}");
        }
        assert_eq!(index(&petersen()), 3.0);
        assert_eq!(arboricity(&petersen()), 2);
        assert_eq!(binding_number(&petersen()), Some((9, 7)));
        // An odd cycle of 2k + 1 edges has matchings of at most k of them.
        assert_eq!(index(&cycle::<u128>(7)), 7.0 / 3.0);
        assert_eq!(binding_number(&cycle::<u128>(7)), Some((6, 5)));
        assert_eq!(binding_number(&cycle::<u128>(8)), Some((1, 1)));
        // The larger side has only the smaller one for neighbors.
        assert_eq!(binding_number(&complete_bipartite(4, 20)), Some((1, 5)));
        assert_eq!(index(&complete_bipartite(4, 20)), 20.0);
        // Two copies of K5 without an edge, joined by two edges into a 4-regular graph. All odd
        // cuts have at least 4 edges but the one between the copies, which is where 9/2 comes from.
        let mut g = BitGraph::empty(10);
        for (u, v) in complete::<u128>(5).edge_list() {
            if (u, v) != (0, 1) {
                g.add_edge(u, v);
                g.add_edge(u + 5, v + 5);
            }
        }
        g.add_edge(0, 5);
        g.add_edge(1, 6);
        assert_eq!(index(&g), 4.5);
    }

    #[test]
    fn long_graphs_fit_a_small_stack_at_every_width() {
        fn check<B: Bits>(n: usize) {
            let (p, c) = (path::<B>(n), cycle::<B>(n));
            assert_eq!(num_spanning_trees(&p), 1.0);
            assert_eq!(num_spanning_trees(&c), n as f64);
            assert_eq!((arboricity(&p), arboricity(&c)), (1, 2));
            assert_eq!(fractional_chromatic_index(&p), (2, 1));
            assert_eq!(binding_number(&p), Some(reduced(n / 2, n.div_ceil(2))));
        }
        let run = || {
            check::<Wide<4>>(201);
            check::<Wide<8>>(400);
            check::<Wide<16>>(601);
            check::<Wide<64>>(3000);
            check::<Wide<256>>(300);
        };
        std::thread::Builder::new().stack_size(512 << 10).spawn(run).unwrap().join().unwrap();
    }
}
