//! Exact integers of any size, for counts and polynomial values.

/// An integer. Small values stay in an `i128`; larger ones move to the heap by themselves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Exact {
    Small(i128),
    /// Sign and magnitude, least significant digit first, too large for an `i128`.
    Big(bool, Box<[u32]>),
}

impl From<i128> for Exact {
    fn from(x: i128) -> Self {
        Exact::Small(x)
    }
}

fn trim(mut d: Vec<u32>) -> Vec<u32> {
    while d.last() == Some(&0) {
        d.pop();
    }
    d
}

fn less(a: &[u32], b: &[u32]) -> bool {
    (a.len(), a.iter().rev().collect::<Vec<_>>()) < (b.len(), b.iter().rev().collect::<Vec<_>>())
}

fn add_digits(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len().max(b.len()) + 1);
    let mut carry = 0u64;
    for i in 0..a.len().max(b.len()) {
        carry += u64::from(*a.get(i).unwrap_or(&0)) + u64::from(*b.get(i).unwrap_or(&0));
        out.push(carry as u32);
        carry >>= 32;
    }
    out.push(carry as u32);
    trim(out)
}

/// `a - b` for `a >= b`.
fn sub_digits(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len());
    let mut borrow = 0i64;
    for (i, &x) in a.iter().enumerate() {
        let mut d = i64::from(x) - i64::from(*b.get(i).unwrap_or(&0)) - borrow;
        borrow = i64::from(d < 0);
        d += borrow << 32;
        out.push(d as u32);
    }
    trim(out)
}

fn mul_digits(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = vec![0u32; a.len() + b.len()];
    for (i, &x) in a.iter().enumerate() {
        let mut carry = 0u64;
        for (j, &y) in b.iter().enumerate() {
            carry += u64::from(x) * u64::from(y) + u64::from(out[i + j]);
            out[i + j] = carry as u32;
            carry >>= 32;
        }
        out[i + b.len()] = carry as u32;
    }
    trim(out)
}

impl Exact {
    fn parts(&self) -> (bool, Vec<u32>) {
        match self {
            Exact::Small(x) => {
                let m = x.unsigned_abs();
                (*x < 0, trim((0..4).map(|i| (m >> (32 * i)) as u32).collect()))
            }
            Exact::Big(neg, d) => (*neg, d.to_vec()),
        }
    }

    fn from_parts(neg: bool, d: Vec<u32>) -> Self {
        if d.len() <= 4 {
            let m = d.iter().rev().fold(0u128, |acc, &x| acc << 32 | u128::from(x));
            if let Ok(x) = i128::try_from(m) {
                return Exact::Small(if neg { -x } else { x });
            }
        }
        Exact::Big(neg, d.into())
    }

    pub fn is_zero(&self) -> bool {
        *self == Exact::Small(0)
    }

    pub fn plus(&self, other: &Self) -> Self {
        if let (Exact::Small(a), Exact::Small(b)) = (self, other) {
            if let Some(c) = a.checked_add(*b) {
                return Exact::Small(c);
            }
        }
        let ((na, a), (nb, b)) = (self.parts(), other.parts());
        if na == nb {
            Self::from_parts(na, add_digits(&a, &b))
        } else if less(&a, &b) {
            Self::from_parts(nb, sub_digits(&b, &a))
        } else {
            Self::from_parts(na, sub_digits(&a, &b))
        }
    }

    pub fn times(&self, other: &Self) -> Self {
        if let (Exact::Small(a), Exact::Small(b)) = (self, other) {
            if let Some(c) = a.checked_mul(*b) {
                return Exact::Small(c);
            }
        }
        let ((na, a), (nb, b)) = (self.parts(), other.parts());
        Self::from_parts(na != nb, mul_digits(&a, &b))
    }

    pub fn power(&self, mut e: u32) -> Self {
        let (mut base, mut out) = (self.clone(), Exact::Small(1));
        while e > 0 {
            if e & 1 == 1 {
                out = out.times(&base);
            }
            e >>= 1;
            if e > 0 {
                base = base.times(&base);
            }
        }
        out
    }

    pub fn negated(&self) -> Self {
        self.times(&Exact::Small(-1))
    }

    /// The nearest `f64`, rounded once; infinite if out of range.
    pub fn to_f64(&self) -> f64 {
        let (neg, d) = match self {
            Exact::Small(x) => return *x as f64,
            Exact::Big(neg, d) => (*neg, d),
        };
        // The top 128 bits, with the lowest one set if anything nonzero lies below them.
        let shift = 32 * d.len() as i32 - 128;
        let top = d.iter().rev().take(4).fold(0u128, |acc, &x| acc << 32 | u128::from(x));
        let lead = top.leading_zeros();
        let below = d.len().checked_sub(5).map_or(0, |i| d[i]);
        let mut m = top << lead;
        if lead > 0 {
            m |= u128::from(below >> (32 - lead));
        }
        let rest = d.len() > 5 && d[..d.len() - 5].iter().any(|&x| x != 0);
        let lost_bits = below.checked_shl(lead).unwrap_or(0) != 0;
        if lost_bits || rest {
            m |= 1;
        }
        let exp = shift - lead as i32;
        let x = if exp > 1023 { f64::INFINITY } else { m as f64 * 2f64.powi(exp) };
        if neg { -x } else { x }
    }
}

impl std::fmt::Display for Exact {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (neg, mut d) = match self {
            Exact::Small(x) => return write!(f, "{x}"),
            Exact::Big(neg, d) => (*neg, d.to_vec()),
        };
        let mut chunks = Vec::new();
        while !d.is_empty() {
            let mut rem = 0u64;
            for x in d.iter_mut().rev() {
                rem = rem << 32 | u64::from(*x);
                *x = (rem / 1_000_000_000) as u32;
                rem %= 1_000_000_000;
            }
            chunks.push(rem);
            d = trim(d);
        }
        if neg {
            f.write_str("-")?;
        }
        write!(f, "{}", chunks.pop().unwrap_or(0))?;
        chunks.iter().rev().try_for_each(|c| write!(f, "{c:09}"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arithmetic_agrees_with_known_large_values() {
        let factorial = (1..=40).fold(Exact::from(1), |acc, k| acc.times(&Exact::from(k)));
        assert_eq!(factorial.to_string(), "815915283247897734345611269596115894272000000000");
        let p = Exact::from(3).power(200);
        assert_eq!(p.to_f64(), p.to_string().parse::<f64>().unwrap());
        assert_eq!(p.plus(&p.negated()), Exact::from(0));
        assert_eq!(p.plus(&Exact::from(-1)).plus(&Exact::from(1)), p);
        let q = Exact::from(i128::MAX).plus(&Exact::from(1));
        assert_eq!(q.to_string(), "170141183460469231731687303715884105728");
        assert_eq!(q.plus(&Exact::from(-1)), Exact::from(i128::MAX));
        assert_eq!(Exact::from(2).power(1023).to_f64(), 2f64.powi(1023));
        assert_eq!(Exact::from(2).power(1100).to_f64(), f64::INFINITY);
    }

    #[test]
    fn rounding_to_f64_happens_once() {
        // 2^200 + 2^147 is halfway between two f64 values, and one more must round it up.
        let half = Exact::from(2).power(200).plus(&Exact::from(2).power(147));
        assert_eq!(half.to_f64(), 2f64.powi(200));
        assert_eq!(half.plus(&Exact::from(1)).to_f64(), 2f64.powi(200) + 2f64.powi(148));
    }
}
