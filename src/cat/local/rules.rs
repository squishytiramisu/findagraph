//! Algebras that remember something about each open vertex on its own, and nothing about how the
//! open vertices are connected.
//!
//! Vertex sets with a condition on neighbors ([`SetRule`], [`Supply`]), sets of independent edges
//! ([`Matching`]), two-sided splits ([`Cut`]), maps between graphs ([`Hom`]) and maps to colors
//! ([`Classes`]) are all of this form.

use super::super::exact::Exact;
use super::super::fold::{Algebra, State};
use super::super::semiring::{Interpretation, Item};
use super::super::structure::Structure;

/// Sets `S` in which every member has an allowed number of neighbors in `S`, and so has every
/// other vertex (Telle's (σ, ρ)-sets). Bit `i` of a mask allows `i` neighbors, and its highest bit
/// `cap` allows `cap` or more. The cost is the size of `S`.
pub struct SetRule {
    pub inside: u32,
    pub outside: u32,
    pub cap: u16,
}

const CHOSEN: u16 = 1 << 8;

impl Algebra for SetRule {
    fn vertex<const W: usize>(&self, mut s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
        s.set(s.last(), CHOSEN);
        emit(s, 1, 1);
    }

    fn cell<const W: usize>(&self, mut s: State<W>, slots: &[u8], _: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let (a, b) = (slots[0] as usize, slots[1] as usize);
        for (x, y) in [(a, b), (b, a)] {
            if s.get(y) & CHOSEN != 0 {
                let count = (s.get(x) & 0xff) + 1;
                let allowed = if s.get(x) & CHOSEN != 0 { self.inside } else { self.outside };
                // Counts only grow, so a count above every allowed one is final.
                if count.min(self.cap) == self.cap && allowed >> self.cap & 1 == 0 {
                    return;
                }
                s.set(x, s.get(x) & CHOSEN | count.min(self.cap));
            }
        }
        emit(s, 0, 0);
    }

    fn forget<const W: usize>(&self, s: State<W>, slot: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let x = s.get(slot);
        let allowed = if x & CHOSEN != 0 { self.inside } else { self.outside };
        if allowed >> (x & 0xff) & 1 == 1 {
            emit(s, 0, 0);
        }
    }
}

/// One label a vertex can take in [`Supply`].
#[derive(Clone, Copy)]
pub struct Label {
    pub cost: i64,
    /// What the vertex must get from its neighbors in total, below 2^14.
    pub needs: u16,
    /// What it gives to each neighbor, at most 3.
    pub gives: u16,
}

/// Labelings in which every vertex gets what its label needs from the labels next to it.
pub struct Supply<'a>(pub &'a [Label]);

impl Algebra for Supply<'_> {
    fn vertex<const W: usize>(&self, mut s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        for (i, label) in self.0.iter().enumerate() {
            s.set(s.last(), label.gives << 14 | label.needs);
            emit(s, label.cost, i as u8);
        }
    }

    fn cell<const W: usize>(&self, mut s: State<W>, slots: &[u8], _: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let (a, b) = (slots[0] as usize, slots[1] as usize);
        for (x, y) in [(a, b), (b, a)] {
            let (gives, needs) = (s.get(x) >> 14, s.get(x) & 0x3fff);
            s.set(x, gives << 14 | needs.saturating_sub(s.get(y) >> 14));
        }
        emit(s, 0, 0);
    }

    fn forget<const W: usize>(&self, s: State<W>, slot: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        if s.get(slot) & 0x3fff == 0 {
            emit(s, 0, 0);
        }
    }
}

/// Which vertices a [`Matching`] may leave unmatched.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Unmatched {
    Any,
    None,
    /// No two that are adjacent, so that no edge can be added. Only for cells with two ends.
    Independent,
}

/// Sets of cells without a common end. The cost is the sum of their labels, which for graphs
/// without labels is the number of cells.
pub struct Matching(pub Unmatched);

const MATCHED: u16 = 1;
/// The vertex will stay unmatched. Only used if that restricts its neighbors.
const LEFT: u16 = 2;

// Not `BRANCHING`: only one of the cells that arrive with a vertex can be chosen, so a state has
// few outcomes per vertex although it has two per cell.
impl Algebra for Matching {
    fn vertex<const W: usize>(&self, mut s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
        if self.0 == Unmatched::Independent {
            s.set(s.last(), LEFT);
            emit(s, 0, 0);
        }
    }

    fn cell<const W: usize>(&self, mut s: State<W>, slots: &[u8], label: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        if self.0 == Unmatched::Independent && slots.iter().all(|&i| s.get(i as usize) == LEFT) {
            return;
        }
        emit(s, 0, 0);
        let is_loop = slots.len() > 1 && slots[1..].contains(&slots[0]);
        if !is_loop && slots.iter().all(|&i| s.get(i as usize) == 0) {
            slots.iter().for_each(|&i| s.set(i as usize, MATCHED));
            emit(s, label, 1);
        }
    }

    fn forget<const W: usize>(&self, s: State<W>, slot: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        if self.0 == Unmatched::Any || s.get(slot) != 0 {
            emit(s, 0, 0);
        }
    }
}

/// Splits of the vertices into a set `S` and the rest. The cost is the sum of the labels of the
/// cells with ends on both sides, so weights and signs count as they are.
pub struct Cut {
    /// The size of `S` is recorded in [`State::extra`]. Sets with more vertices are left out.
    pub most: u64,
}

impl Algebra for Cut {
    fn vertex<const W: usize>(&self, mut s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
        s.set(s.last(), 1);
        s.extra += 1;
        if s.extra <= self.most {
            emit(s, 0, 1);
        }
    }

    fn cell<const W: usize>(&self, s: State<W>, slots: &[u8], label: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let side = |&i: &u8| s.get(i as usize);
        let split = slots.iter().any(|i| side(i) != side(&slots[0]));
        emit(s, if split { label } else { 0 }, u8::from(split));
    }

    fn forget<const W: usize>(&self, s: State<W>, _: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
    }
}

/// Maps to a fixed graph that send edges to edges. A vertex of the target that lists itself has a
/// loop.
pub struct Hom {
    /// Sorted neighbors of each vertex of the target.
    pub target: Vec<Vec<usize>>,
    /// Cost of mapping a vertex to each vertex of the target. If empty, all is free and an image
    /// is chosen only when the first edge narrows it down, which suits large sparse targets.
    pub cost: Vec<i64>,
    /// Sorted neighbors in the target for cells with a negative label, if those follow another rule.
    pub negative: Option<Vec<Vec<usize>>>,
}

impl Hom {
    /// Maps to `target`. `None` if it has too many vertices for a state to name.
    pub fn to(target: &Structure) -> Option<Hom> {
        (target.n < usize::from(u16::MAX)).then(|| Hom { target: target.neighbors(), cost: Vec::new(), negative: None })
    }

    /// The target as a cell with this label sees it.
    fn seen_by(&self, label: i64) -> &[Vec<usize>] {
        self.negative.as_ref().filter(|_| label < 0).unwrap_or(&self.target)
    }
}

// A slot holds the image plus one, or 0 while the image is open.
impl Algebra for Hom {
    fn vertex<const W: usize>(&self, mut s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        if self.cost.is_empty() {
            emit(s, 0, 0);
        }
        for (i, &cost) in self.cost.iter().enumerate() {
            s.set(s.last(), i as u16 + 1);
            emit(s, cost, i as u8 + 1);
        }
    }

    fn cell<const W: usize>(&self, mut s: State<W>, slots: &[u8], label: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let (a, b) = (slots[0] as usize, slots[1] as usize);
        let target = self.seen_by(label);
        match (s.get(a), s.get(b)) {
            (0, 0) => {
                for (i, list) in target.iter().enumerate() {
                    s.set(a, i as u16 + 1);
                    for &j in list {
                        s.set(b, j as u16 + 1);
                        emit(s, 0, 0);
                    }
                }
            }
            (x, y) if x == 0 || y == 0 => {
                for &i in &target[usize::from(x.max(y)) - 1] {
                    s.set(if x == 0 { a } else { b }, i as u16 + 1);
                    emit(s, 0, 0);
                }
            }
            (x, y) => {
                if target[usize::from(x) - 1].binary_search(&(usize::from(y) - 1)).is_ok() {
                    emit(s, 0, 0);
                }
            }
        }
    }

    fn forget<const W: usize>(&self, s: State<W>, slot: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let ways = if s.get(slot) == 0 { self.target.len() } else { 1 };
        (0..ways).for_each(|_| emit(s, 0, 0));
    }
}

/// Maps to `most` colors that do not matter by themselves: a state keeps only which open vertices
/// have the same color, their class. The cost is the sum of the labels of the cells inside a class.
///
/// A vertex that starts a class stands for one choice per color that no open vertex has. Its mark
/// is the number of classes with it, from which [`Potts`] finds the number of choices. A plain
/// [`Count`] has no meaning here.
pub struct Classes {
    pub most: u32,
    /// Refuse a cell inside a class.
    pub proper: bool,
}

impl Algebra for Classes {
    const BLOCKS: bool = true;

    fn vertex<const W: usize>(&self, mut s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let fresh = s.fresh_block();
        for class in 1..=fresh {
            s.set_block(s.last(), class);
            if class < fresh {
                emit(s, 0, 0);
            } else if u32::from(class) <= self.most {
                emit(s, 0, class);
            }
        }
    }

    fn cell<const W: usize>(&self, s: State<W>, slots: &[u8], label: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let inside = slots.iter().all(|&i| s.block(i as usize) == s.block(slots[0] as usize));
        if !(inside && self.proper) {
            emit(s, if inside { label } else { 0 }, 0);
        }
    }

    fn forget<const W: usize>(&self, s: State<W>, _: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
    }
}

/// Counts the maps to `k` colors that [`Classes`] stand for, with a factor `x` for each cell inside
/// a class. The total is the partition function of the Potts model, which gives proper colorings
/// for `x = 0` and flows for `x = 1 - k`.
pub struct Potts {
    pub k: u32,
    pub x: i64,
}

impl Interpretation for Potts {
    type Value = Exact;
    fn atom(&self, cost: i64, _: Item, mark: u8) -> Exact {
        match (cost, mark) {
            (0, 0) => Exact::from(1),
            (0, _) => Exact::from(i128::from(self.k) + 1 - i128::from(mark)),
            _ => Exact::from(i128::from(self.x)).power(cost as u32),
        }
    }
}

/// The same solutions with their cost recorded in [`State::extra`], so that a fold returns the
/// coefficients of its generating polynomial, up to the power `most`.
pub struct Graded<A> {
    pub algebra: A,
    pub most: u64,
}

impl<A> Graded<A> {
    fn grade<'a, const W: usize>(
        &self,
        emit: &'a mut impl FnMut(State<W>, i64, u8),
    ) -> impl FnMut(State<W>, i64, u8) + 'a {
        let most = self.most;
        move |mut s, cost, mark| {
            s.extra += cost as u64;
            if s.extra <= most {
                emit(s, cost, mark);
            }
        }
    }
}

impl<A: Algebra> Algebra for Graded<A> {
    const BLOCKS: bool = A::BLOCKS;
    const BRANCHING: bool = A::BRANCHING;

    fn vertex<const W: usize>(&self, s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        self.algebra.vertex(s, &mut self.grade(emit));
    }
    fn cell<const W: usize>(&self, s: State<W>, slots: &[u8], label: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        self.algebra.cell(s, slots, label, &mut self.grade(emit));
    }
    fn forget<const W: usize>(&self, s: State<W>, slot: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        self.algebra.forget(s, slot, &mut self.grade(emit));
    }
}
