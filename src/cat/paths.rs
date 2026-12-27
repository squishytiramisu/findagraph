//! Longest paths and cycles, induced or not, and the lengths of all cycles.
//!
//! The solutions are single paths or single cycles. While the graph is under construction, only
//! pieces of the final path or cycle exist, and the state says which open vertices end a piece and
//! which two ends belong to the same one. On small dense graphs almost every vertex stays open, so
//! a table over all vertex sets, [`VertexSets`], is smaller than the table of these states.

use super::exact::Exact;
use super::fold::{fold_term, Algebra, State, TooLarge};
use super::functor::Functor;
use super::parameter::{Accepts, Arg, Cost, Parameter, Value};
use super::semiring::{Count, Decide, Interpretation, Item, Maximize, Semiring};
use super::structure::{Kind, Structure};
use super::term::{Op, Term};

/// A cycle, or a path if `cycle` is false. The cost is the number of edges.
///
/// Block names join the two ends of a piece. A slot has one of the tags below.
///
/// With `INDUCED`, the choice is a vertex set and every edge inside it belongs to the strand.
/// Otherwise it is an edge set.
struct Strand<const INDUCED: bool> {
    cycle: bool,
    tally: Tally,
}

/// What `extra` counts besides [`DONE`].
#[derive(Clone, Copy, PartialEq)]
enum Tally {
    Nothing,
    /// Edges, and no more than this many.
    Edges(u64),
    /// Vertices that the strand misses, and no more than this many.
    Missed(u64),
}

/// Bit 0 of `extra`: the strand is complete, so nothing more can be chosen.
const DONE: u64 = 1;

/// Not on the strand, so far or for good.
const OFF: u8 = 0;
/// An end of a piece. If no other slot has its block, the other end has closed.
const END: u8 = 1;
/// A chosen vertex without an edge so far, in a block of its own. Only used for induced strands.
const ALONE: u8 = 2;
/// Has two edges, block 0.
const INNER: u8 = 3;

impl<const INDUCED: bool> Strand<INDUCED> {
    /// A piece has no open end left, so it must be the whole strand.
    fn complete<const W: usize>(&self, mut s: State<W>) -> Option<State<W>> {
        if s.slots().iter().any(|&x| x & 0xff != 0) {
            return None;
        }
        s.extra |= DONE;
        if !INDUCED {
            self.forget_strand(&mut s);
        }
        Some(s)
    }

    /// Once the strand is complete, it no longer matters which open vertices are on it.
    fn forget_strand<const W: usize>(&self, s: &mut State<W>) {
        if !matches!(self.tally, Tally::Missed(_)) {
            s.slots_mut().fill(0);
        }
    }

    /// Put an edge between two slots on the strand, if it fits.
    fn take<const W: usize>(&self, mut s: State<W>, u: usize, v: usize) -> Option<State<W>> {
        if s.extra & DONE != 0 || s.tag(u) == INNER || s.tag(v) == INNER {
            return None;
        }
        for x in [u, v] {
            if s.tag(x) == OFF {
                s.set_block(x, s.fresh_block());
            }
        }
        let piece = s.block(u);
        if piece == s.block(v) && !self.cycle {
            return None;
        }
        s.union(piece, s.block(v));
        for x in [u, v] {
            if s.tag(x) == END {
                s.set(x, u16::from(INNER) << 8);
            } else {
                s.set_tag(x, END);
            }
        }
        if let Tally::Edges(most) = self.tally {
            s.extra += 2;
            // Closing up a cycle takes at least one more edge for each piece.
            let ends = s.slots().iter().filter(|&&x| x & 0xff != 0).count() as u64;
            if (s.extra >> 1) + if self.cycle { ends / 2 } else { 0 } > most {
                return None;
            }
        }
        if s.slots().iter().any(|&x| x as u8 == piece) { Some(s) } else { self.complete(s) }
    }
}

impl<const INDUCED: bool> Algebra for Strand<INDUCED> {
    const BLOCKS: bool = true;
    const BRANCHING: bool = !INDUCED;

    fn vertex<const W: usize>(&self, mut s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        if s.extra & DONE != 0 {
            // Cells attach before any other vertex opens, so all chords have been seen.
            self.forget_strand(&mut s);
            emit(s, 0, 0);
            return;
        }
        emit(s, 0, 0);
        if INDUCED {
            let v = s.last();
            s.set_block(v, s.fresh_block());
            s.set_tag(v, ALONE);
            emit(s, 0, 1);
        }
    }

    fn cell<const W: usize>(&self, s: State<W>, slots: &[u8], _: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let (u, v) = (slots[0] as usize, slots[1] as usize);
        if !INDUCED || s.tag(u) == OFF || s.tag(v) == OFF {
            emit(s, 0, 0);
        }
        if !INDUCED || s.tag(u) != OFF && s.tag(v) != OFF {
            if let Some(t) = self.take(s, u, v) {
                emit(t, 1, 1);
            }
        }
    }

    fn forget<const W: usize>(&self, mut s: State<W>, slot: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        match s.tag(slot) {
            INNER => emit(s, 0, 0),
            OFF => {
                if let Tally::Missed(most) = self.tally {
                    s.extra += 2;
                    if s.extra >> 1 > most {
                        return;
                    }
                }
                emit(s, 0, 1);
            }
            _ if self.cycle => {}
            _ if s.shares_block(slot) => {
                s.set(slot, 0);
                // A path has two ends, so at most two pieces can have a closed one.
                let half_closed = (0..s.len()).filter(|&i| s.tag(i) == END && !s.shares_block(i));
                if half_closed.count() <= 2 {
                    emit(s, 0, 0);
                }
            }
            _ => {
                s.set(slot, 0);
                if let Some(t) = self.complete(s) {
                    emit(t, 0, 0);
                }
            }
        }
    }
}

/// The set of costs that occur: a polynomial with Boolean coefficients. Bit `i` stands for `x^i`.
#[derive(Clone, Copy)]
struct CostSet<const N: usize>([u64; N]);
struct Costs<const N: usize>;

impl<const N: usize> Semiring for CostSet<N> {
    fn one() -> Self {
        CostSet(std::array::from_fn(|i| u64::from(i == 0)))
    }
    fn add(&mut self, other: Self) {
        self.0.iter_mut().zip(other.0).for_each(|(x, y)| *x |= y);
    }
    /// The sums of a cost from each set.
    fn mul(&self, other: &Self) -> Self {
        let mut out = CostSet([0; N]);
        for shift in (0..64 * N).filter(|i| other.0[i / 64] >> (i % 64) & 1 == 1) {
            let (words, bits) = (shift / 64, shift % 64);
            for i in words..N {
                out.0[i] |= self.0[i - words] << bits;
                if bits > 0 && i > words {
                    out.0[i] |= self.0[i - words - 1] >> (64 - bits);
                }
            }
        }
        out
    }
}

impl<const N: usize> Interpretation for Costs<N> {
    type Value = CostSet<N>;
    fn atom(&self, cost: i64, _: Item, _: u8) -> CostSet<N> {
        CostSet(std::array::from_fn(|i| if i as i64 == cost / 64 { 1 << (cost % 64) } else { 0 }))
    }
}

/// The set of vertices that some solution marks. Union is both the sum and the product, since a
/// solution made of two parts marks what either part marks.
#[derive(Clone, Copy)]
struct Marked<const N: usize>([u64; N]);
struct Marks<const N: usize>;

impl<const N: usize> Semiring for Marked<N> {
    fn one() -> Self {
        Marked([0; N])
    }
    fn add(&mut self, other: Self) {
        self.0.iter_mut().zip(other.0).for_each(|(x, y)| *x |= y);
    }
    fn mul(&self, other: &Self) -> Self {
        Marked(std::array::from_fn(|i| self.0[i] | other.0[i]))
    }
}

impl<const N: usize> Interpretation for Marks<N> {
    type Value = Marked<N>;
    const NAMES_ITEMS: bool = true;
    fn atom(&self, _: i64, item: Item, mark: u8) -> Marked<N> {
        match item {
            Item::Vertex(v) if mark != 0 => {
                Marked(std::array::from_fn(|i| if i == v as usize / 64 { 1 << (v % 64) } else { 0 }))
            }
            _ => Marked([0; N]),
        }
    }
}

/// Run a function of an array length `N` such that `64 * N > n`.
macro_rules! with_words {
    ($n:expr, $f:ident::<_>($($arg:expr),*)) => {
        match $n {
            0..=63 => $f::<1>($($arg),*),
            64..=255 => $f::<4>($($arg),*),
            256..=1023 => $f::<16>($($arg),*),
            1024..=4095 => $f::<64>($($arg),*),
            4096..=16383 => $f::<256>($($arg),*),
            _ => Err(TooLarge),
        }
    };
}

/// For every vertex set, the vertices that can end a path through all of it. A path that is to
/// become a cycle starts at the lowest vertex of its set, and other paths start anywhere.
struct VertexSets {
    nbrs: Vec<u32>,
    ends: Vec<u32>,
}

impl VertexSets {
    /// The table for this many vertices takes 256 MB.
    const MAX_ORDER: usize = 26;

    fn new(s: &Structure, cycle: bool) -> Self {
        let mut nbrs = vec![0u32; s.n];
        for c in &s.cells {
            nbrs[c.ends[0] as usize] |= 1 << c.ends[1];
            nbrs[c.ends[1] as usize] |= 1 << c.ends[0];
        }
        let mut ends = vec![0u32; 1 << s.n];
        for set in 1..ends.len() {
            let start = set & set.wrapping_neg();
            if set == start {
                ends[set] = set as u32;
                continue;
            }
            let mut rest = if cycle { set ^ start } else { set };
            while rest != 0 {
                let v = rest & rest.wrapping_neg();
                rest ^= v;
                if ends[set ^ v] & nbrs[v.trailing_zeros() as usize] != 0 {
                    ends[set] |= v as u32;
                }
            }
        }
        VertexSets { nbrs, ends }
    }

    fn has_cycle(&self, set: usize) -> bool {
        set.count_ones() >= 3 && self.ends[set] & self.nbrs[set.trailing_zeros() as usize] != 0
    }

    /// Bit `k` is set if there is a cycle of length `k`.
    fn cycle_lengths(&self) -> u32 {
        (1..self.ends.len()).filter(|&set| self.has_cycle(set)).fold(0, |acc, set| acc | 1 << set.count_ones())
    }
}

/// Lengths of cycles found by growing one cycle, vertex by vertex. What it finds exists; what it
/// misses may exist too. In a dense graph it soon finds every length.
fn grown_cycles(s: &Structure) -> Vec<bool> {
    let n = s.n;
    let nbrs = s.neighbors();
    let joined = |u: usize, v: usize| nbrs[u].binary_search(&v).is_ok();
    let mut found = vec![false; n + 1];
    let triangle = s.cells.iter().find_map(|c| {
        let (u, v) = (c.ends[0] as usize, c.ends[1] as usize);
        nbrs[u].iter().find(|&&w| joined(v, w)).map(|&w| vec![u, v, w])
    });
    let Some(mut cycle) = triangle else { return found };
    let mut swaps = 0;
    loop {
        let len = cycle.len();
        found[len] = true;
        let mut place = vec![usize::MAX; n];
        cycle.iter().enumerate().for_each(|(i, &v)| place[v] = i);
        let mut grown = None;
        let mut swap = None;
        'search: for v in (0..n).filter(|&v| place[v] == usize::MAX) {
            let mut touch: Vec<usize> = nbrs[v].iter().map(|&u| place[u]).filter(|&i| i < len).collect();
            touch.sort_unstable();
            for (a, &i) in touch.iter().enumerate() {
                for &j in &touch[a + 1..] {
                    let after = |i: usize| cycle[(i + 1) % len];
                    if j == i + 1 || after(j) == cycle[i] || joined(after(i), after(j)) {
                        // v, then backward from i around to after(j), then from after(i) to j.
                        let back = (0..len - (j - i)).map(|k| cycle[(i + len - k) % len]);
                        grown = Some(std::iter::once(v).chain(back).chain(cycle[i + 1..=j].iter().copied()).collect());
                        break 'search;
                    }
                    if j == i + 2 && (v + swaps) % 3 == 0 {
                        swap = Some((i + 1, v));
                    }
                }
            }
        }
        match (grown, swap) {
            (Some(longer), _) => cycle = longer,
            // Try again with another cycle of the same length.
            (None, Some((i, v))) if swaps < n => {
                swaps += 1;
                cycle[i] = v;
            }
            _ => return found,
        }
    }
}

/// The 2-connected parts with at least 3 vertices, largest first. Every cycle lies in one.
fn cyclic_blocks(s: &Structure) -> Vec<Structure> {
    let nbrs = s.neighbors();
    // Depth-first search. `low` is the earliest vertex next to the subtree below a vertex.
    let (mut at, mut low) = (vec![0; s.n], vec![0; s.n]);
    let mut clock = 0;
    let mut blocks = Vec::new();
    for root in 0..s.n {
        if at[root] != 0 {
            continue;
        }
        let mut unassigned = Vec::new();
        let mut trail = vec![(root, 0)];
        while let Some(&mut (v, ref mut next)) = trail.last_mut() {
            if *next == 0 {
                clock += 1;
                (at[v], low[v]) = (clock, clock);
                unassigned.push(v);
            }
            if let Some(&u) = nbrs[v].get(*next) {
                *next += 1;
                if at[u] == 0 {
                    trail.push((u, 0));
                } else {
                    low[v] = low[v].min(at[u]);
                }
                continue;
            }
            trail.pop();
            let Some(&(above, _)) = trail.last() else { break };
            low[above] = low[above].min(low[v]);
            if low[v] >= at[above] {
                let from = unassigned.iter().rposition(|&u| u == v).unwrap_or(0);
                let mut block = unassigned.split_off(from);
                block.push(above);
                if block.len() >= 3 {
                    blocks.push(s.induced(&block));
                }
            }
        }
    }
    blocks.sort_by_key(|b| std::cmp::Reverse(b.n));
    blocks
}

/// How to find paths or cycles that need not be induced.
enum Plan {
    Fold(Term),
    /// The fold would need more states than there are vertex sets.
    Sets,
}

fn plan(s: &Structure, cycle: bool) -> Result<(Plan, bool), TooLarge> {
    let term = Term::new(s).ok_or(TooLarge)?;
    // Each open vertex is off the strand, inside it, or paired with another end of a piece.
    let width = effective_width(&term);
    let (mut before, mut states) = (1.0, 1.0);
    for w in 0..width {
        (before, states) = (states, 2.0 * states + f64::from(w) * before);
    }
    if !cycle {
        // Up to two ends stand alone.
        states *= 1.0 + f64::from(width * width) / 8.0;
    }
    // Measured: a state costs about as much as 200 vertex sets.
    let sets = s.n <= VertexSets::MAX_ORDER && states * 200.0 > 2f64.powi(s.n as i32);
    Ok((if sets { Plan::Sets } else { Plan::Fold(term) }, states > 1e4))
}

/// Number of open vertices, with less weight on interchangeable ones: `k` of them have `k + 1`
/// ways to split into two groups instead of `2^k`.
fn effective_width(term: &Term) -> u32 {
    let mut open = 0;
    let mut widest = 0.0f64;
    for step in &term.steps {
        let closed = step.ops.len() - 1 - term.ops[step.ops.clone()].iter().filter(|op| matches!(op, Op::Cell { .. })).count();
        open = open + 1 - closed;
        let mut sizes = [0u32; 256];
        step.classes.iter().for_each(|&c| sizes[c as usize] += 1);
        let bits = if step.classes.is_empty() {
            open as f64
        } else {
            sizes.iter().map(|&k| f64::from(k + 1).log2()).sum()
        };
        widest = widest.max(bits);
    }
    widest.ceil() as u32
}

fn longest<const INDUCED: bool>(s: &Structure, cycle: bool, term: &Term) -> Result<Option<i64>, TooLarge> {
    let table = fold_term(&Strand::<INDUCED> { cycle, tally: Tally::Nothing }, &Maximize, s, term)?;
    Ok(table.get(&DONE).map(|x| x.0))
}

fn longest_induced(s: &Structure, cycle: bool) -> Result<Option<i64>, TooLarge> {
    longest::<true>(s, cycle, &Term::new(s).ok_or(TooLarge)?)
}

fn length(found: Result<Option<i64>, TooLarge>, none: Value) -> Value {
    match found {
        Err(e) => e.into(),
        Ok(x) => x.map_or(none, |x| Value::Num(x as f64)),
    }
}

fn circumference(s: &Structure, _: &[Arg]) -> Value {
    let mut best = Ok(None);
    for block in cyclic_blocks(s) {
        match best {
            Ok(Some(length)) if length >= block.n as i64 => break,
            Ok(before) => best = longest_in_block(&block).map(|length| length.max(before)),
            Err(_) => break,
        }
    }
    length(best, Value::Undefined)
}

fn longest_in_block(s: &Structure) -> Result<Option<i64>, TooLarge> {
    let (plan, costly) = plan(s, true)?;
    if costly && grown_cycles(s)[s.n] {
        return Ok(Some(s.n as i64));
    }
    match plan {
        Plan::Sets => Ok(VertexSets::new(s, true).cycle_lengths().checked_ilog2().map(i64::from)),
        Plan::Fold(term) => longest::<false>(s, true, &term),
    }
}

fn longest_path(s: &Structure, _: &[Arg]) -> Value {
    let found = plan(s, false).and_then(|(plan, costly)| {
        // A path through all vertices is a cycle through all vertices of the cone.
        if costly && Functor::Cone.apply(s).is_some_and(|cone| grown_cycles(&cone)[cone.n]) {
            return Ok(Some(s.n as i64 - 1));
        }
        match plan {
            Plan::Sets => {
                let ends = VertexSets::new(s, false).ends;
                let largest = (1..ends.len()).filter(|&set| ends[set] != 0).map(usize::count_ones).max();
                Ok(largest.map(|k| i64::from(k) - 1))
            }
            Plan::Fold(term) => longest::<false>(s, false, &term),
        }
    });
    length(found, Value::Num(0.0))
}

fn longest_induced_cycle(s: &Structure, _: &[Arg]) -> Value {
    length(longest_induced(s, true), Value::Undefined)
}

fn longest_induced_path(s: &Structure, _: &[Arg]) -> Value {
    length(longest_induced(s, false), Value::Num(0.0))
}

fn lengths_by_fold<const N: usize>(s: &Structure, term: &Term) -> Result<Vec<bool>, TooLarge> {
    let table = fold_term(&Strand::<false> { cycle: true, tally: Tally::Nothing }, &Costs::<N>, s, term)?;
    let lengths = table.get(&DONE).map_or([0; N], |x| x.0);
    Ok((0..=s.n).map(|k| lengths[k / 64] >> (k % 64) & 1 == 1).collect())
}

/// Whether there is a cycle of each length.
fn cycle_lengths(s: &Structure) -> Result<Vec<bool>, TooLarge> {
    let mut found = vec![false; s.n + 1];
    for block in cyclic_blocks(s) {
        // Smaller blocks cannot have a length that is still missing.
        if found[3..=block.n].iter().all(|&found| found) {
            break;
        }
        let (plan, costly) = plan(&block, true)?;
        let mut lengths = if costly { grown_cycles(&block) } else { vec![false] };
        if !lengths.iter().skip(3).all(|&found| found) || !costly {
            lengths = match plan {
                Plan::Sets => {
                    let lengths = VertexSets::new(&block, true).cycle_lengths();
                    (0..=block.n).map(|k| lengths >> k & 1 == 1).collect()
                }
                Plan::Fold(term) => with_words!(block.n, lengths_by_fold::<_>(&block, &term))?,
            };
        }
        found.iter_mut().zip(lengths).for_each(|(x, y)| *x |= y);
    }
    Ok(found)
}

fn num_cycle_lengths(s: &Structure, _: &[Arg]) -> Value {
    cycle_lengths(s).map_or_else(Value::from, |x| Value::Num(x.iter().filter(|&&found| found).count() as f64))
}

/// Combine the cycles with exactly `k` edges in one block.
fn cycles_of_length<I: Interpretation>(s: &Structure, k: usize, goal: &I) -> Result<Option<I::Value>, TooLarge> {
    let term = Term::new(s).ok_or(TooLarge)?;
    let mut table = fold_term(&Strand::<false> { cycle: true, tally: Tally::Edges(k as u64) }, goal, s, &term)?;
    Ok(table.remove(&((k as u64) << 1 | DONE)))
}

/// The blocks that are large enough for a cycle of the length in the argument, and that length.
fn blocks_for_length(s: &Structure, args: &[Arg]) -> (Vec<Structure>, usize) {
    match args {
        [Arg::Num(k)] if *k <= s.n as f64 => {
            let mut blocks = cyclic_blocks(s);
            blocks.retain(|b| b.n as f64 >= *k);
            (blocks, *k as usize)
        }
        _ => (Vec::new(), 0),
    }
}

fn block_has_length(s: &Structure, k: usize) -> Result<bool, TooLarge> {
    let (plan, costly) = plan(s, true)?;
    if costly && grown_cycles(s)[k] {
        return Ok(true);
    }
    match plan {
        Plan::Sets => Ok(VertexSets::new(s, true).cycle_lengths() >> k & 1 == 1),
        Plan::Fold(_) => Ok(cycles_of_length(s, k, &Decide)?.is_some()),
    }
}

fn has_cycle_length(s: &Structure, args: &[Arg]) -> Value {
    let (blocks, k) = blocks_for_length(s, args);
    let mut unknown = false;
    for block in &blocks {
        match block_has_length(block, k) {
            Ok(true) => return Value::Flag(true),
            Ok(false) => {}
            Err(TooLarge) => unknown = true,
        }
    }
    if unknown { Value::TooLarge } else { Value::Flag(false) }
}

fn num_cycles(s: &Structure, args: &[Arg]) -> Value {
    let (blocks, k) = blocks_for_length(s, args);
    let mut total = Exact::from(0);
    for block in &blocks {
        match cycles_of_length(block, k, &Count) {
            Err(e) => return e.into(),
            Ok(count) => total.add(count.unwrap_or(Exact::from(0))),
        }
    }
    Value::Num(total.to_f64())
}

/// A fold over the cycles that miss at most one vertex. None may miss nothing, and each vertex
/// must be missed by some cycle.
fn hypohamiltonian_by_fold<const N: usize>(s: &Structure, term: &Term) -> Result<bool, TooLarge> {
    let strand = Strand::<false> { cycle: true, tally: Tally::Missed(1) };
    // Marks keep symmetric vertices apart, so settle first what needs no marks.
    let found = fold_term(&strand, &Decide, s, term)?;
    if found.contains_key(&DONE) || !found.contains_key(&(1 << 1 | DONE)) {
        return Ok(false);
    }
    let table = fold_term(&strand, &Marks::<N>, s, term)?;
    let missed = table.get(&(1 << 1 | DONE)).map_or(0, |x| x.0.iter().map(|x| x.count_ones()).sum());
    Ok(missed as usize == s.n)
}

fn hypohamiltonian(s: &Structure) -> Result<bool, TooLarge> {
    // A neighbor of a vertex of degree 2 cannot be missed. No such graph has under 10 vertices.
    if s.n < 10 || s.neighbors().iter().any(|row| row.len() < 3) {
        return Ok(false);
    }
    let (plan, costly) = plan(s, true)?;
    if costly && grown_cycles(s)[s.n] {
        return Ok(false);
    }
    match plan {
        Plan::Sets => {
            let all = (1 << s.n) - 1;
            let sets = VertexSets::new(s, true);
            Ok(!sets.has_cycle(all) && (0..s.n).all(|v| sets.has_cycle(all ^ 1 << v)))
        }
        Plan::Fold(term) => with_words!(s.n, hypohamiltonian_by_fold::<_>(s, &term)),
    }
}

fn is_hypohamiltonian(s: &Structure, _: &[Arg]) -> Value {
    hypohamiltonian(s).map_or_else(Value::from, Value::Flag)
}

pub const PARAMETERS: &[Parameter] = &[
    Parameter {
        name: "circumference",
        number: 41,
        kind: Kind::Simple,
        label: "Circumference",
        group: "Cycles & Girth",
        description: "Length of a longest cycle; undefined if there is no cycle.",
        accepts: &[],
        example: "",
        boolean: false,
        cost: Cost::High,
        eval: circumference,
    },
    Parameter {
        name: "longest_path",
        number: 42,
        kind: Kind::Simple,
        label: "Longest Path",
        group: "Cycles & Girth",
        description: "Number of edges of a longest path.",
        accepts: &[],
        example: "",
        boolean: false,
        cost: Cost::High,
        eval: longest_path,
    },
    Parameter {
        name: "longest_induced_path",
        number: 43,
        kind: Kind::Simple,
        label: "Longest Induced Path",
        group: "Cycles & Girth",
        description: "Number of edges of a longest path without chords.",
        accepts: &[],
        example: "",
        boolean: false,
        cost: Cost::High,
        eval: longest_induced_path,
    },
    Parameter {
        name: "longest_induced_cycle",
        number: 44,
        kind: Kind::Simple,
        label: "Longest Induced Cycle",
        group: "Cycles & Girth",
        description: "Length of a longest cycle without chords; undefined if there is no cycle.",
        accepts: &[],
        example: "",
        boolean: false,
        cost: Cost::High,
        eval: longest_induced_cycle,
    },
    Parameter {
        name: "has_cycle_length",
        number: 45,
        kind: Kind::Simple,
        label: "Has Cycle of Length k",
        group: "Cycles & Girth",
        description: "Contains a cycle with exactly k vertices.",
        accepts: &[Accepts::Whole { name: "k", min: 3, max: 1_000_000_000 }],
        example: "5",
        boolean: true,
        cost: Cost::High,
        eval: has_cycle_length,
    },
    Parameter {
        name: "num_cycle_lengths",
        number: 45,
        kind: Kind::Simple,
        label: "Cycle Lengths",
        group: "Cycles & Girth",
        description: "Number of different lengths of cycles.",
        accepts: &[],
        example: "",
        boolean: false,
        cost: Cost::High,
        eval: num_cycle_lengths,
    },
    Parameter {
        name: "num_cycles",
        number: 45,
        kind: Kind::Simple,
        label: "Cycles of Length k",
        group: "Cycles & Girth",
        description: "Number of cycles with exactly k vertices, induced or not.",
        accepts: &[Accepts::Whole { name: "k", min: 3, max: 1_000_000_000 }],
        example: "5",
        boolean: false,
        cost: Cost::High,
        eval: num_cycles,
    },
    Parameter {
        name: "is_hypohamiltonian",
        number: 219,
        kind: Kind::Simple,
        label: "Hypohamiltonian",
        group: "Cycles & Girth",
        description: "Has no Hamiltonian cycle, but every subgraph with one vertex deleted has one.",
        accepts: &[],
        example: "",
        boolean: true,
        cost: Cost::High,
        eval: is_hypohamiltonian,
    },
];

#[cfg(test)]
mod tests {
    use super::super::fold::check_laws;
    use super::super::functor::named_graph;
    use super::*;

    fn random_graph(n: usize, chance: u64, seed: &mut u64) -> Structure {
        let pairs = (0..n).flat_map(|u| (u + 1..n).map(move |v| (u, v)));
        Structure::simple(
            n,
            pairs.filter(|_| {
                *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
                (*seed >> 33) % 100 < chance
            }),
        )
    }

    /// Every path, as the sequence of its vertices, in both directions.
    fn walk(nbrs: &[u64], path: &mut Vec<usize>, on: u64, visit: &mut impl FnMut(&[usize])) {
        visit(path);
        let row = nbrs[path[path.len() - 1]] & !on;
        for v in (0..nbrs.len()).filter(|v| row >> v & 1 == 1) {
            path.push(v);
            walk(nbrs, path, on | 1 << v, visit);
            path.pop();
        }
    }

    #[derive(Default, Debug, PartialEq)]
    struct Found {
        path: usize,
        induced_path: usize,
        induced_cycle: usize,
        /// Number of cycles of each length.
        cycles: Vec<usize>,
    }

    fn brute_force(s: &Structure) -> Found {
        let nbrs = s.masks().unwrap();
        let mut out = Found { cycles: vec![0; s.n + 1], ..Found::default() };
        for v in 0..s.n {
            walk(&nbrs, &mut vec![v], 1 << v, &mut |path| {
                let k = path.len();
                let set = path.iter().fold(0u64, |acc, &v| acc | 1 << v);
                let inside: u32 = path.iter().map(|&v| (nbrs[v] & set).count_ones()).sum();
                out.path = out.path.max(k - 1);
                if inside as usize == 2 * (k - 1) {
                    out.induced_path = out.induced_path.max(k - 1);
                }
                if k >= 3 && nbrs[path[0]] >> path[k - 1] & 1 == 1 {
                    out.cycles[k] += 1;
                    if inside as usize == 2 * k {
                        out.induced_cycle = out.induced_cycle.max(k);
                    }
                }
            });
        }
        // Each cycle was found from each of its vertices in both directions.
        (0..=s.n).skip(1).for_each(|k| out.cycles[k] /= 2 * k);
        out
    }

    fn at(s: &Structure, f: fn(&Structure, &[Arg]) -> Value, k: usize) -> Value {
        f(s, &[Arg::Num(k as f64)])
    }

    #[test]
    fn values_do_not_depend_on_the_order() {
        for name in ["Petersen", "K5", "K3_4", "C7", "P6"] {
            let g = named_graph(name).unwrap();
            let n = g.n;
            let orders =
                [(0..n).collect(), (0..n).rev().collect(), (0..n).step_by(2).chain((1..n).step_by(2)).collect()];
            for cycle in [true, false] {
                check_laws(&Strand::<true> { cycle, tally: Tally::Nothing }, &g, &orders);
                for tally in [Tally::Nothing, Tally::Edges(5), Tally::Missed(1)] {
                    check_laws(&Strand::<false> { cycle, tally }, &g, &orders);
                }
            }
        }
    }

    #[test]
    fn values_match_brute_force() {
        let mut seed = 3;
        for (n, chance) in [(8, 25), (8, 50), (9, 20), (9, 30), (9, 40), (10, 20), (10, 30), (12, 12), (12, 18)] {
            for _ in 0..3 {
                let g = random_graph(n, chance, &mut seed);
                let want = brute_force(&g);
                let some = |k: usize| if k == 0 { Value::Undefined } else { Value::Num(k as f64) };
                let present: Vec<usize> = (3..=n).filter(|&k| want.cycles[k] > 0).collect();
                let longest_cycle = present.last().copied().unwrap_or(0);
                assert_eq!(longest_path(&g, &[]), Value::Num(want.path as f64), "{g:?}");
                assert_eq!(longest_induced_path(&g, &[]), Value::Num(want.induced_path as f64), "{g:?}");
                assert_eq!(longest_induced_cycle(&g, &[]), some(want.induced_cycle), "{g:?}");
                assert_eq!(circumference(&g, &[]), some(longest_cycle), "{g:?}");
                assert_eq!(num_cycle_lengths(&g, &[]), Value::Num(present.len() as f64), "{g:?}");
                for k in 3..=n {
                    assert_eq!(at(&g, num_cycles, k), Value::Num(want.cycles[k] as f64), "{k} in {g:?}");
                    assert_eq!(at(&g, has_cycle_length, k), Value::Flag(want.cycles[k] > 0), "{k} in {g:?}");
                }
                // On graphs this small the plan is to use sets, so run the fold and the search too.
                let term = Term::new(&g).unwrap();
                assert_eq!(longest::<false>(&g, false, &term).unwrap().unwrap_or(0), want.path as i64, "{g:?}");
                let lengths = lengths_by_fold::<1>(&g, &term).unwrap();
                assert!((3..=n).all(|k| lengths[k] == present.contains(&k)), "{g:?}");
                assert_eq!(longest::<false>(&g, true, &term).unwrap().unwrap_or(0), longest_cycle as i64);
                assert!(grown_cycles(&g).iter().enumerate().all(|(k, found)| !found || want.cycles[k] > 0));
            }
        }
    }

    /// The generalized Petersen graph: an outer cycle, spokes, and inner steps of length `k`.
    fn petersen(n: usize, k: usize) -> Structure {
        Structure::simple(2 * n, (0..n).flat_map(|i| [(i, (i + 1) % n), (i, i + n), (n + i, n + (i + k) % n)]))
    }

    #[test]
    fn hypohamiltonian_graphs() {
        // GP(n, 2) is hypohamiltonian exactly if n = 5 modulo 6.
        for (n, want) in [(5, true), (6, false), (7, false), (8, false), (11, true), (13, false), (17, true)] {
            assert_eq!(is_hypohamiltonian(&petersen(n, 2), &[]), Value::Flag(want), "GP({n}, 2)");
        }
        for name in ["K1", "K3", "K10", "K8_8", "K7_9", "P20", "C12"] {
            assert_eq!(is_hypohamiltonian(&named_graph(name).unwrap(), &[]), Value::Flag(false), "{name}");
        }
        let g = petersen(5, 2);
        assert_eq!(hypohamiltonian_by_fold::<1>(&g, &Term::new(&g).unwrap()), Ok(true));
    }

    #[test]
    fn known_values() {
        let g = named_graph("Petersen").unwrap();
        assert_eq!(circumference(&g, &[]), Value::Num(9.0));
        assert_eq!(longest_path(&g, &[]), Value::Num(9.0));
        assert_eq!(longest_induced_path(&g, &[]), Value::Num(4.0));
        assert_eq!(longest_induced_cycle(&g, &[]), Value::Num(6.0));
        assert_eq!(num_cycle_lengths(&g, &[]), Value::Num(4.0));
        assert_eq!([5, 6, 7, 8, 9].map(|k| at(&g, num_cycles, k)), [12.0, 10.0, 0.0, 15.0, 20.0].map(Value::Num));
        let tree = named_graph("P9").unwrap();
        assert_eq!((circumference(&tree, &[]), num_cycle_lengths(&tree, &[])), (Value::Undefined, Value::Num(0.0)));
        assert_eq!(longest_path(&Structure::empty(Kind::Simple, 3), &[]), Value::Num(0.0));
        // Long graphs, where the set of lengths needs more than one word.
        let ladder = Structure::simple(200, (0..100).flat_map(|i| {
            [Some((i, i + 100)), (i < 99).then_some((i, i + 1)), (i < 99).then_some((i + 100, i + 101))]
        }).flatten());
        assert_eq!(num_cycle_lengths(&ladder, &[]), Value::Num(99.0));
        assert_eq!(circumference(&ladder, &[]), Value::Num(200.0));
        assert_eq!(at(&ladder, num_cycles, 100), Value::Num(51.0));
        let ring = Structure::simple(2000, (0..2000).map(|i| (i, (i + 1) % 2000)));
        assert_eq!(circumference(&ring, &[]), Value::Num(2000.0));
        assert_eq!(longest_induced_path(&ring, &[]), Value::Num(1998.0));
        // Too many open vertices for the fold, but a cycle through all of them is easy to find.
        assert_eq!(num_cycle_lengths(&random_graph(60, 50, &mut 1), &[]), Value::Num(58.0));
    }
}
