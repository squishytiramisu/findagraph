//! The fold: evaluates an [`Algebra`] on a [`Term`], in any semiring.
//!
//! An algebra is a finite automaton that reads generators. It holds a state for the part of the
//! structure built so far, which says all that the rest needs to know, and each generator turns a
//! state into weighted next states. The table of all reachable states with their weights is a
//! vector, and each generator acts on it as a matrix, so the whole term is a product of matrices.
//!
//! **Laws.** An algebra must not depend on the order in which vertices open and cells attach, and
//! it must treat slots alike: renaming slots must commute with every operation. The second law lets
//! the fold merge states that differ only by swapping vertices with the same future, which keeps
//! dense but regular graphs such as `K40` or `K20,20` small. [`check_laws`] tests both.

use super::semiring::{Interpretation, Item, Semiring};
use super::structure::Structure;
use super::term::{Op, Step, Term};
use std::collections::{BTreeMap, HashMap};
use std::hash::{BuildHasherDefault, Hash, Hasher};

/// What an algebra remembers: 16 bits per open vertex and 64 bits for the whole.
///
/// With [`Algebra::BLOCKS`], the low byte of a slot names the block of a partition of the open
/// vertices (0 for none) and the high byte is a tag. Block names carry no meaning and are changed
/// between steps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct State<const W: usize> {
    slots: [u16; W],
    len: u8,
    /// Data about the whole, such as the size of a set. It indexes the result of [`fold`].
    pub extra: u64,
}

impl<const W: usize> Hash for State<W> {
    fn hash<H: Hasher>(&self, h: &mut H) {
        for c in self.slots[..self.len as usize].chunks(4) {
            h.write_u64(c.iter().fold(0, |acc, &x| acc << 16 | u64::from(x)));
        }
        h.write_u64(self.extra);
    }
}

impl<const W: usize> State<W> {
    const EMPTY: Self = State { slots: [0; W], len: 0, extra: 0 };

    #[inline]
    pub fn len(&self) -> usize {
        self.len as usize
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
    #[inline]
    pub fn get(&self, slot: usize) -> u16 {
        self.slots[slot]
    }
    #[inline]
    pub fn set(&mut self, slot: usize, x: u16) {
        self.slots[slot] = x;
    }
    #[inline]
    pub fn slots(&self) -> &[u16] {
        &self.slots[..self.len as usize]
    }
    #[inline]
    pub fn slots_mut(&mut self) -> &mut [u16] {
        &mut self.slots[..self.len as usize]
    }
    /// The slot of the vertex that was opened last.
    #[inline]
    pub fn last(&self) -> usize {
        self.len as usize - 1
    }

    #[inline]
    pub fn tag(&self, slot: usize) -> u8 {
        (self.slots[slot] >> 8) as u8
    }
    #[inline]
    pub fn set_tag(&mut self, slot: usize, tag: u8) {
        self.slots[slot] = self.slots[slot] & 0xff | u16::from(tag) << 8;
    }
    #[inline]
    pub fn block(&self, slot: usize) -> u8 {
        self.slots[slot] as u8
    }
    #[inline]
    pub fn set_block(&mut self, slot: usize, block: u8) {
        self.slots[slot] = self.slots[slot] & 0xff00 | u16::from(block);
    }
    /// A block name that is not in use.
    pub fn fresh_block(&self) -> u8 {
        self.slots().iter().map(|&x| x as u8).max().unwrap_or(0) + 1
    }
    /// Whether any other slot is in the same block as `slot`.
    pub fn shares_block(&self, slot: usize) -> bool {
        let b = self.block(slot);
        (0..self.len()).any(|i| i != slot && self.block(i) == b)
    }
    /// Join two blocks into one.
    pub fn union(&mut self, a: u8, b: u8) {
        for x in self.slots_mut() {
            if *x as u8 == b {
                *x = *x & 0xff00 | u16::from(a);
            }
        }
    }

    fn push(&mut self) {
        self.slots[self.len as usize] = 0;
        self.len += 1;
    }

    fn remove(&mut self, slot: usize) {
        let len = self.len as usize;
        self.slots.copy_within(slot + 1..len, slot);
        self.len -= 1;
        self.slots[len - 1] = 0;
    }

    /// Rename blocks and swap interchangeable slots so that equivalent states become equal.
    fn normalize(&mut self, blocks: bool, classes: &[u8]) {
        let len = self.len as usize;
        if blocks {
            let mut names = [0u8; 256];
            let mut count = 0u8;
            for x in &mut self.slots[..len] {
                let b = *x as u8 as usize;
                if b != 0 {
                    if names[b] == 0 {
                        count += 1;
                        names[b] = count;
                    }
                    *x = *x & 0xff00 | u16::from(names[b]);
                }
            }
            if !classes.is_empty() && count > 1 {
                // Blocks with the same number of members of each class and tag are alike. The sum of
                // hashes tells the others apart; a collision only leaves equal states unmerged.
                let mut members = [(0u64, 0u8); W];
                let members = &mut members[..count as usize];
                (1..=count).zip(&mut *members).for_each(|(b, m)| m.1 = b);
                for (x, &c) in self.slots[..len].iter().zip(classes) {
                    if *x as u8 != 0 {
                        let key = u64::from(c) << 8 | u64::from(*x >> 8) | 1 << 16;
                        let sum = &mut members[(*x as u8 - 1) as usize].0;
                        let mixed = key.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ key << 40;
                        *sum = sum.wrapping_add(mixed.wrapping_mul(0xD6E8_FEB8_6659_FD93));
                    }
                }
                members.sort_unstable();
                for (i, m) in members.iter().enumerate() {
                    names[m.1 as usize] = i as u8 + 1;
                }
                for x in &mut self.slots[..len] {
                    if *x as u8 != 0 {
                        *x = *x & 0xff00 | u16::from(names[*x as u8 as usize]);
                    }
                }
            }
        }
        // Insertion sort within each class.
        for i in 1..classes.len() {
            let mut hole = i;
            for j in (0..i).rev().filter(|&j| classes[j] == classes[i]) {
                if self.slots[j] <= self.slots[hole] {
                    break;
                }
                self.slots.swap(j, hole);
                hole = j;
            }
        }
    }
}

/// The meaning of each generator. Every method passes each possible next state to `emit` with a
/// cost and a mark (see [`Interpretation::atom`]), and passes nothing if there is none.
pub trait Algebra {
    /// Whether the low byte of every slot names a block.
    const BLOCKS: bool = false;
    /// Whether attaching one cell can have several outcomes for most states. If so, the fold merges
    /// equal states after every cell instead of once per vertex.
    const BRANCHING: bool = false;

    /// A vertex opened in the slot `s.last()`, which holds 0.
    fn vertex<const W: usize>(&self, s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8));
    /// A cell with this label attaches to `slots`, in the order of its ends.
    fn cell<const W: usize>(
        &self,
        s: State<W>,
        slots: &[u8],
        label: i64,
        emit: &mut impl FnMut(State<W>, i64, u8),
    );
    /// The vertex in `slot` closes. The fold removes the slot afterwards.
    fn forget<const W: usize>(
        &self,
        s: State<W>,
        slot: usize,
        emit: &mut impl FnMut(State<W>, i64, u8),
    );
}

/// The table of states outgrew [`MAX_TABLE_BYTES`], or too many vertices were open at once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TooLarge;

/// Memory limit for one table of states.
pub const MAX_TABLE_BYTES: usize = 384 << 20;

#[derive(Default)]
pub struct FastHasher(u64);

impl Hasher for FastHasher {
    fn finish(&self) -> u64 {
        self.0 ^ self.0 >> 32
    }
    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|&b| self.write_u64(u64::from(b)));
    }
    fn write_u64(&mut self, x: u64) {
        let y = (self.0.rotate_left(5) ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        self.0 = y ^ y >> 29;
    }
}

type Table<const W: usize, S> = HashMap<State<W>, S, BuildHasherDefault<FastHasher>>;

/// Classes of interchangeable slots between the operations of one step. Slots that were alike
/// before the step stay alike while the same cells to the new vertex have been attached to them.
struct Within {
    classes: Vec<u16>,
    next: u16,
    /// The class that a cell with this label moves a slot to, from its class and place in the cell.
    moves: HashMap<(u16, i64, usize), u16>,
    names: Vec<u8>,
}

impl Within {
    fn new(before: &[u8]) -> Self {
        Within {
            classes: before.iter().map(|&c| u16::from(c)).collect(),
            next: 256,
            moves: HashMap::new(),
            names: Vec::new(),
        }
    }

    fn advance(&mut self, ops: &[Op], term: &Term, structure: &Structure) {
        if self.classes.is_empty() {
            return;
        }
        for op in ops {
            match *op {
                Op::Vertex(_) => {
                    self.classes.push(self.next);
                    self.next += 1;
                }
                Op::Cell { id, from, to } => {
                    let label = structure.cells[id as usize].label;
                    if to - from != 2 {
                        // The other ends of a larger cell would have to be alike as well.
                        self.classes.clear();
                        self.names.clear();
                        return;
                    }
                    for (place, &slot) in term.cell_slots[from as usize..to as usize].iter().enumerate() {
                        let class = &mut self.classes[slot as usize];
                        *class = *self.moves.entry((*class, label, place)).or_insert_with(|| {
                            self.next += 1;
                            self.next - 1
                        });
                    }
                }
                Op::Forget { slot, .. } => {
                    self.classes.remove(slot as usize);
                }
            }
        }
        let mut firsts: Vec<u16> = Vec::new();
        self.names.clear();
        for &c in &self.classes {
            let name = firsts.iter().position(|&f| f == c).unwrap_or(firsts.len());
            if name == firsts.len() {
                firsts.push(c);
            }
            self.names.push(name as u8);
        }
        if firsts.len() == self.names.len() {
            self.names.clear();
        }
    }
}

struct Run<'a, A, I> {
    /// Stop as [`TooLarge`] once this many states have been gone through.
    most_work: u64,
    algebra: &'a A,
    meaning: &'a I,
    structure: &'a Structure,
    term: &'a Term,
}

impl<A: Algebra, I: Interpretation> Run<'_, A, I> {
    fn insert<const W: usize>(&self, out: &mut Table<W, I::Value>, mut s: State<W>, w: I::Value, classes: &[u8]) {
        s.normalize(A::BLOCKS, classes);
        match out.entry(s) {
            std::collections::hash_map::Entry::Occupied(mut e) => e.get_mut().add(w),
            std::collections::hash_map::Entry::Vacant(e) => {
                e.insert(w);
            }
        }
    }

    /// Compose the operations `ops` without storing the states in between.
    fn go<const W: usize>(
        &self,
        ops: &[Op],
        mut s: State<W>,
        w: I::Value,
        classes: &[u8],
        out: &mut Table<W, I::Value>,
    ) {
        let Some((op, rest)) = ops.split_first() else {
            self.insert(out, s, w, classes);
            return;
        };
        match *op {
            Op::Vertex(v) => {
                s.push();
                self.algebra.vertex(s, &mut |t, cost, mark| {
                    let w = w.mul(&self.meaning.atom(cost, Item::Vertex(v), mark));
                    self.go(rest, t, w, classes, out);
                });
            }
            Op::Cell { id, from, to } => {
                let slots = &self.term.cell_slots[from as usize..to as usize];
                let label = self.structure.cells[id as usize].label;
                self.algebra.cell(s, slots, label, &mut |t, cost, mark| {
                    let w = w.mul(&self.meaning.atom(cost, Item::Cell(id), mark));
                    self.go(rest, t, w, classes, out);
                });
            }
            Op::Forget { slot, vertex } => {
                self.algebra.forget(s, slot as usize, &mut |mut t, cost, mark| {
                    t.remove(slot as usize);
                    let w = w.mul(&self.meaning.atom(cost, Item::Vertex(vertex), mark));
                    self.go(rest, t, w, classes, out);
                });
            }
        }
    }

    /// `before` holds the classes at the end of the previous step.
    fn step<const W: usize>(
        &self,
        step: &Step,
        before: &[u8],
        mut table: Table<W, I::Value>,
        work: &mut u64,
    ) -> Result<Table<W, I::Value>, TooLarge> {
        let limit = MAX_TABLE_BYTES / (std::mem::size_of::<(State<W>, I::Value)>() + 1);
        let ops = &self.term.ops[step.ops.clone()];
        let chunk = if A::BRANCHING { 1 } else { ops.len() };
        let chunks = ops.chunks(chunk);
        let last = chunks.len() - 1;
        let mut within = Within::new(before);
        for (i, ops) in chunks.enumerate() {
            within.advance(ops, self.term, self.structure);
            let classes: &[u8] = match () {
                _ if I::NAMES_ITEMS => &[],
                _ if i == last => &step.classes,
                _ => &within.names,
            };
            let mut out: Table<W, I::Value> = HashMap::default();
            *work += table.len() as u64;
            if *work > self.most_work {
                return Err(TooLarge);
            }
            for (s, w) in table {
                self.go(ops, s, w, classes, &mut out);
                if out.len() > limit {
                    return Err(TooLarge);
                }
            }
            table = out;
        }
        Ok(table)
    }

    fn run<const W: usize>(&self) -> Result<BTreeMap<u64, I::Value>, TooLarge> {
        let mut table: Table<W, I::Value> = HashMap::default();
        table.insert(State::EMPTY, I::Value::one());
        let mut before: &[u8] = &[];
        let mut work = 0;
        for step in &self.term.steps {
            table = self.step(step, before, table, &mut work)?;
            before = &step.classes;
        }
        Ok(table.into_iter().map(|(s, w)| (s.extra, w)).collect())
    }
}

/// Evaluate `algebra` on a compiled structure. The result maps each final [`State::extra`] to the
/// sum over all solutions that end with it; a value that no solution ends with is absent.
pub fn fold_term<A: Algebra, I: Interpretation>(
    algebra: &A,
    meaning: &I,
    structure: &Structure,
    term: &Term,
) -> Result<BTreeMap<u64, I::Value>, TooLarge> {
    fold_term_within(u64::MAX, algebra, meaning, structure, term)
}

fn fold_term_within<A: Algebra, I: Interpretation>(
    most_work: u64,
    algebra: &A,
    meaning: &I,
    structure: &Structure,
    term: &Term,
) -> Result<BTreeMap<u64, I::Value>, TooLarge> {
    let run = Run { most_work, algebra, meaning, structure, term };
    match term.width {
        0..=8 => run.run::<8>(),
        9..=16 => run.run::<16>(),
        17..=32 => run.run::<32>(),
        33..=64 => run.run::<64>(),
        _ => run.run::<128>(),
    }
}

/// [`fold_term`] on a term that is compiled for the purpose.
pub fn fold<A: Algebra, I: Interpretation>(
    algebra: &A,
    meaning: &I,
    structure: &Structure,
) -> Result<BTreeMap<u64, I::Value>, TooLarge> {
    fold_term(algebra, meaning, structure, &Term::new(structure).ok_or(TooLarge)?)
}

/// [`fold`] that gives up as [`TooLarge`] after going through `most_work` states, for callers that
/// have another method.
pub fn fold_within<A: Algebra, I: Interpretation>(
    most_work: u64,
    algebra: &A,
    meaning: &I,
    structure: &Structure,
) -> Result<BTreeMap<u64, I::Value>, TooLarge> {
    fold_term_within(most_work, algebra, meaning, structure, &Term::new(structure).ok_or(TooLarge)?)
}

/// Test the laws of an algebra on one structure: the number of solutions of each total cost must be
/// the same for the given vertex orders, with and without merging symmetric states.
#[cfg(test)]
pub fn check_laws<A: Algebra>(algebra: &A, structure: &Structure, orders: &[Vec<usize>]) {
    use super::semiring::{AtInteger, Count};
    let mut seen = None;
    for order in orders {
        let mut term = Term::with_order(structure, order).unwrap();
        for quotient in [true, false] {
            if !quotient {
                term.steps.iter_mut().for_each(|s| s.classes.clear());
            }
            let values = (
                fold_term(algebra, &Count, structure, &term).unwrap(),
                fold_term(algebra, &AtInteger(3), structure, &term),
            );
            match &seen {
                None => seen = Some(values),
                Some(first) => assert_eq!(*first, values, "order {order:?}, quotient {quotient}"),
            }
        }
    }
}
