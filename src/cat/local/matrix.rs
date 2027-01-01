//! Values read off the degrees, the eigenvalues and the characteristic polynomial.

use super::super::exact::Exact;
use super::super::fold::MAX_TABLE_BYTES;
use super::super::parameter::{Arg, Value};
use super::super::structure::Structure;
use super::whole;
use crate::props::spectral::{adjacency_spectrum, laplacian_spectrum};
use crate::with_row_type;

/// Entry `k`, from 1.
fn entry<T: Copy + Into<f64>>(list: &[T], k: usize) -> Value {
    k.checked_sub(1).and_then(|i| list.get(i)).map_or(Value::Undefined, |&x| Value::Num(x.into()))
}

fn degrees(s: &Structure) -> Vec<u32> {
    s.neighbors().iter().map(|row| row.len() as u32).collect()
}

pub fn degree(s: &Structure, args: &[Arg]) -> Value {
    let mut list = degrees(s);
    list.sort_unstable_by(|a, b| b.cmp(a));
    entry(&list, whole(args))
}

pub fn rich_club(s: &Structure, args: &[Arg]) -> Value {
    let k = whole(args);
    let rich: Vec<bool> = degrees(s).iter().map(|&d| d as usize > k).collect();
    let size = rich.iter().filter(|&&r| r).count() as f64;
    if size < 2.0 {
        return Value::Undefined;
    }
    let edges = s.cells.iter().filter(|c| c.ends.iter().all(|&v| rich[v as usize])).count() as f64;
    Value::Num(2.0 * edges / (size * (size - 1.0)))
}

/// Whether a square matrix with entries of this size fits in memory.
fn matrix_fits(n: usize, entry_bytes: usize) -> bool {
    (n as u64).pow(2) * entry_bytes as u64 <= MAX_TABLE_BYTES as u64
}

pub fn adjacency_eigenvalue(s: &Structure, args: &[Arg]) -> Value {
    if whole(args) > s.n {
        return Value::Undefined;
    }
    if !matrix_fits(s.n, 8) {
        return Value::TooLarge;
    }
    entry(&with_row_type!(s.n, B => adjacency_spectrum(&s.to_graph::<B>())), whole(args))
}

pub fn laplacian_eigenvalue(s: &Structure, args: &[Arg]) -> Value {
    if whole(args) > s.n {
        return Value::Undefined;
    }
    if !matrix_fits(s.n, 8) {
        return Value::TooLarge;
    }
    let mut list = with_row_type!(s.n, B => laplacian_spectrum(&s.to_graph::<B>()));
    list.reverse();
    entry(&list, whole(args))
}

/// The coefficient is found modulo enough primes to tell it apart from every other integer within
/// a bound on its size.
pub fn characteristic_coefficient(s: &Structure, args: &[Arg]) -> Value {
    let (n, k) = (s.n, whole(args));
    if k > n {
        return Value::Undefined;
    }
    if !matrix_fits(n, 8) {
        return Value::TooLarge;
    }
    // It is a signed sum of the principal minors of size k, and a determinant is at most the
    // product of the lengths of its rows, which have at most min(k, max degree) ones each.
    let ones = degrees(s).into_iter().max().unwrap_or(0).min(k as u32).max(1);
    let choices: f64 = (0..k).map(|i| ((n - i) as f64 / (i + 1) as f64).log2()).sum();
    let bits = choices + k as f64 / 2.0 * f64::from(ones).log2();

    // Digits of the coefficient, modulo the product of the primes, in the mixed radix they form.
    let mut primes: Vec<u64> = Vec::new();
    let mut digits: Vec<u64> = Vec::new();
    // Each prime has more than 30 bits. Three spare bits absorb rounding and tell the sign.
    while (30 * primes.len()) as f64 <= bits + 3.0 {
        let p = prime_below(primes.last().copied().unwrap_or(1 << 31));
        let value = coefficient_modulo(s, k, p);
        let (mut known, mut unit) = (0, 1);
        for (&digit, &q) in digits.iter().zip(&primes) {
            known = (known + digit * unit) % p;
            unit = unit * (q % p) % p;
        }
        digits.push((value + p - known) % p * inverse(unit, p) % p);
        primes.push(p);
    }
    // The value is either far below the product P or, if negative, just below it.
    let negative = digits.last().zip(primes.last()).is_some_and(|(d, p)| d * 2 >= *p);
    let mut out = Exact::from(-i128::from(negative));
    for (&digit, &p) in digits.iter().zip(&primes).rev() {
        out = out.times(&Exact::from(i128::from(p))).plus(&Exact::from(i128::from(digit)));
    }
    Value::Num(out.to_f64())
}

fn prime_below(x: u64) -> u64 {
    let is_prime = |p: u64| p % 2 == 1 && (3..).step_by(2).take_while(|d| d * d <= p).all(|d| !p.is_multiple_of(d));
    (2..x).rev().find(|&p| is_prime(p)).unwrap_or(2)
}

fn inverse(x: u64, p: u64) -> u64 {
    let (mut base, mut e, mut out) = (x % p, p - 2, 1);
    while e > 0 {
        if e & 1 == 1 {
            out = out * base % p;
        }
        base = base * base % p;
        e >>= 1;
    }
    out
}

/// Coefficient of `x^(n-k)` in `det(xI - A)` modulo a prime below 2^31.
fn coefficient_modulo(s: &Structure, k: usize, p: u64) -> u64 {
    let n = s.n;
    let mut a = vec![0u64; n * n];
    for c in &s.cells {
        let (u, v) = (c.ends[0] as usize, c.ends[1] as usize);
        a[u * n + v] = 1;
        a[v * n + u] = 1;
    }
    // Similarity transformations that leave nothing below the subdiagonal.
    for j in 1..n.saturating_sub(1) {
        let Some(pivot) = (j..n).find(|&i| a[i * n + j - 1] != 0) else { continue };
        if pivot != j {
            (0..n).for_each(|c| a.swap(pivot * n + c, j * n + c));
            (0..n).for_each(|r| a.swap(r * n + pivot, r * n + j));
        }
        let unit = inverse(a[j * n + j - 1], p);
        for i in j + 1..n {
            let f = a[i * n + j - 1] * unit % p;
            if f == 0 {
                continue;
            }
            for c in j - 1..n {
                a[i * n + c] = (a[i * n + c] + (p - f) * a[j * n + c]) % p;
            }
            for r in 0..n {
                a[r * n + j] = (a[r * n + j] + f * a[r * n + i]) % p;
            }
        }
    }
    // Characteristic polynomials of the leading blocks, highest power first. Only the first k + 1
    // coefficients matter, because those of smaller blocks enter with a delay.
    let mut polys: Vec<Vec<u64>> = vec![vec![1]];
    for m in 0..n {
        let mut next = polys[m].clone();
        next.push(0);
        let mut chain = 1;
        for i in (0..=m).rev() {
            let f = a[i * n + m] * chain % p;
            if f != 0 {
                for (j, &x) in polys[i].iter().enumerate() {
                    let at = j + m + 1 - i;
                    if let Some(y) = next.get_mut(at) {
                        *y = (*y + (p - f) * x) % p;
                    }
                }
            }
            if i > 0 {
                chain = chain * a[i * n + i - 1] % p;
            }
        }
        next.truncate(k + 1);
        polys.push(next);
    }
    polys[n].get(k).copied().unwrap_or(0)
}
