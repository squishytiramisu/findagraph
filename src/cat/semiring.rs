//! Semirings, and the interpretations that send a formal choice to one.
//!
//! An algebra (see [`super::fold`]) never says whether it counts, optimizes or decides. It only
//! emits monomials `x^cost`. The free commutative semiring on one generator is `N[x]`, so a value
//! for `x` in any semiring extends to exactly one homomorphism, and that homomorphism commutes
//! with the fold. An [`Interpretation`] is such a choice of `x`: the same algebra gives a maximum,
//! a count, a polynomial at a point, or an explicit optimal solution.

use super::exact::Exact;
use std::rc::Rc;

/// A commutative semiring. `add` merges alternatives and `mul` combines independent parts.
pub trait Semiring: Clone {
    fn one() -> Self;
    fn add(&mut self, other: Self);
    fn mul(&self, other: &Self) -> Self;
}

/// What an emitted choice was about, for interpretations that record solutions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Item {
    /// A vertex of the structure.
    Vertex(u32),
    /// A cell of the structure, by its index.
    Cell(u32),
}

/// A homomorphism out of `N[x]`, given by the image of each monomial `x^cost`.
pub trait Interpretation {
    type Value: Semiring;
    /// Whether values mention particular vertices, so that symmetric states must stay apart.
    const NAMES_ITEMS: bool = false;
    /// The image of `x^cost`. `mark` is what the algebra chose for `item`; 0 means "nothing".
    fn atom(&self, cost: i64, item: Item, mark: u8) -> Self::Value;
}

/// `x = 1` in the integers: the number of solutions.
pub struct Count;

impl Semiring for Exact {
    fn one() -> Self {
        Exact::from(1)
    }
    fn add(&mut self, other: Self) {
        *self = self.plus(&other);
    }
    fn mul(&self, other: &Self) -> Self {
        self.times(other)
    }
}

impl Interpretation for Count {
    type Value = Exact;
    fn atom(&self, _: i64, _: Item, _: u8) -> Exact {
        Exact::from(1)
    }
}

/// `x` = an integer: the exact value of the generating polynomial there. Costs must be >= 0.
pub struct AtInteger(pub i64);

impl Interpretation for AtInteger {
    type Value = Exact;
    fn atom(&self, cost: i64, _: Item, _: u8) -> Exact {
        Exact::from(self.0 as i128).power(cost as u32)
    }
}

/// `x` = a real number: the value of the generating polynomial there.
pub struct AtReal(pub f64);

impl Semiring for f64 {
    fn one() -> Self {
        1.0
    }
    fn add(&mut self, other: Self) {
        *self += other;
    }
    fn mul(&self, other: &Self) -> Self {
        self * other
    }
}

impl Interpretation for AtReal {
    type Value = f64;
    fn atom(&self, cost: i64, _: Item, _: u8) -> f64 {
        self.0.powi(cost as i32)
    }
}

/// The min-plus semiring: the smallest total cost.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Min(pub i64);
/// The max-plus semiring: the largest total cost.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Max(pub i64);

macro_rules! tropical {
    ($name:ident, $tag:ident, $pick:ident) => {
        impl Semiring for $name {
            fn one() -> Self {
                $name(0)
            }
            fn add(&mut self, other: Self) {
                self.0 = self.0.$pick(other.0);
            }
            fn mul(&self, other: &Self) -> Self {
                $name(self.0 + other.0)
            }
        }
        impl Interpretation for $tag {
            type Value = $name;
            fn atom(&self, cost: i64, _: Item, _: u8) -> $name {
                $name(cost)
            }
        }
    };
}
/// `x = 1` in the min-plus semiring.
pub struct Minimize;
/// `x = 1` in the max-plus semiring.
pub struct Maximize;
tropical!(Min, Minimize, min);
tropical!(Max, Maximize, max);

/// The Boolean semiring: is there a solution at all?
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Exists;
/// Every `x^cost` becomes "true".
pub struct Decide;

impl Semiring for Exists {
    fn one() -> Self {
        Exists
    }
    fn add(&mut self, _: Self) {}
    fn mul(&self, _: &Self) -> Self {
        Exists
    }
}

impl Interpretation for Decide {
    type Value = Exists;
    fn atom(&self, _: i64, _: Item, _: u8) -> Exists {
        Exists
    }
}

struct Trail {
    item: Item,
    mark: u8,
    before: Option<Rc<Trail>>,
}

impl Drop for Trail {
    // The derived drop would recurse once per choice.
    fn drop(&mut self) {
        let mut next = self.before.take();
        while let Some(rc) = next {
            next = Rc::try_unwrap(rc).ok().and_then(|mut t| t.before.take());
        }
    }
}

/// An optimal cost together with one solution that attains it.
#[derive(Clone)]
pub struct Traced {
    pub cost: i64,
    maximize: bool,
    trail: Option<Rc<Trail>>,
}

impl Traced {
    /// The marked items of the solution, in the order they were chosen.
    pub fn solution(&self) -> Vec<(Item, u8)> {
        let mut out = Vec::new();
        let mut at = self.trail.as_ref();
        while let Some(t) = at {
            out.push((t.item, t.mark));
            at = t.before.as_ref();
        }
        out.reverse();
        out
    }
}

impl Semiring for Traced {
    fn one() -> Self {
        Traced { cost: 0, maximize: false, trail: None }
    }
    fn add(&mut self, other: Self) {
        let maximize = self.maximize || other.maximize;
        if if maximize { other.cost > self.cost } else { other.cost < self.cost } {
            *self = other;
        }
    }
    /// The fold only ever multiplies by a single atom on the right.
    fn mul(&self, atom: &Self) -> Self {
        let trail = match &atom.trail {
            None => self.trail.clone(),
            Some(t) => Some(Rc::new(Trail { item: t.item, mark: t.mark, before: self.trail.clone() })),
        };
        Traced { cost: self.cost + atom.cost, maximize: self.maximize || atom.maximize, trail }
    }
}

/// Finds one optimal solution, not only its cost.
pub struct Witness {
    pub maximize: bool,
}

impl Interpretation for Witness {
    type Value = Traced;
    const NAMES_ITEMS: bool = true;
    fn atom(&self, cost: i64, item: Item, mark: u8) -> Traced {
        let trail = (mark != 0).then(|| Rc::new(Trail { item, mark, before: None }));
        Traced { cost, maximize: self.maximize, trail }
    }
}
