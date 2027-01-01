//! Parameters that depend on which open vertices belong together.
//!
//! The state holds a partition of the open vertices into blocks: color classes, components of a
//! chosen edge set, components of what a separator leaves, or components of a connected set.

use super::exact::Exact;
use super::fold::{fold, fold_within, Algebra, State, TooLarge};
use super::parameter::{Accepts, Arg, Cost, Parameter, Value};
use super::semiring::{Interpretation, Item, Minimize};
use super::structure::{Kind, Structure};
use super::subsets::{self, Potts};

/// Partitions of the vertices into color classes, where an edge inside a class costs 1.
///
/// The cost of a new class is the number of open classes that it must differ from, and
/// [`PottsAt`] turns that into the number of colors it can have. Closed classes need no record,
/// because their colors are free again.
struct ColorClasses {
    /// More classes than this are never open at once.
    colors: usize,
    /// Refuse an edge inside a class.
    proper: bool,
}

/// The partition function of the Potts model on a connected graph, divided by the number of
/// colors: see [`Potts`].
///
/// A class that must differ from `b` others has `colors - b` choices. The first class has cost 0
/// and weight 1, which is the division. The result is a polynomial, so `colors` can be any integer.
struct PottsAt(Potts);

impl Interpretation for PottsAt {
    type Value = Exact;
    fn atom(&self, cost: i64, item: Item, _: u8) -> Exact {
        Exact::from(match item {
            Item::Cell(_) if cost == 0 => i128::from(self.0.across),
            _ if cost == 0 => 1,
            Item::Vertex(_) => i128::from(self.0.colors) - i128::from(cost),
            Item::Cell(_) => i128::from(self.0.inside),
        })
    }
}

impl Algebra for ColorClasses {
    const BLOCKS: bool = true;

    fn vertex<const W: usize>(&self, mut s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let v = s.last();
        let mut seen = [false; 256];
        let mut open = 0;
        for i in 0..v {
            let b = s.block(i);
            if !std::mem::replace(&mut seen[b as usize], true) {
                open += 1;
                s.set_block(v, b);
                emit(s, 0, 0);
            }
        }
        if open < self.colors {
            s.set_block(v, 0);
            s.set_block(v, s.fresh_block());
            emit(s, open as i64, 1);
        }
    }

    fn cell<const W: usize>(&self, s: State<W>, slots: &[u8], _: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let inside = s.block(slots[0] as usize) == s.block(slots[1] as usize);
        if !(inside && self.proper) {
            emit(s, i64::from(inside), 0);
        }
    }

    fn forget<const W: usize>(&self, s: State<W>, _: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
    }
}

/// Sets of edges, with the components they form, on a connected graph.
///
/// The marked choices are the edges that join two components. An edge inside a component changes
/// no component, so its two choices are one next state of cost 1. A component that closes before
/// the last one costs 1 too. Weighting these with `y` and `x - 1` gives the Tutte polynomial.
/// All weights are positive for a probability, and `y = 1` is allowed, unlike in [`ColorClasses`].
struct Clusters {
    /// Allow only edge sets that connect the whole graph.
    connected: bool,
}

impl Algebra for Clusters {
    const BLOCKS: bool = true;
    const BRANCHING: bool = true;

    fn vertex<const W: usize>(&self, mut s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        s.set_block(s.last(), s.fresh_block());
        emit(s, 0, 0);
    }

    fn cell<const W: usize>(&self, mut s: State<W>, slots: &[u8], _: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let (a, b) = (s.block(slots[0] as usize), s.block(slots[1] as usize));
        if a == b {
            emit(s, 1, 0);
        } else {
            emit(s, 0, 0);
            s.union(a, b);
            emit(s, 0, 1);
        }
    }

    fn forget<const W: usize>(&self, s: State<W>, slot: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        if s.len() == 1 || s.shares_block(slot) {
            emit(s, 0, 0);
        } else if !self.connected {
            emit(s, 1, 0);
        }
    }
}

/// The homomorphism from `N[x - 1, y]` that evaluates the Tutte polynomial by [`Clusters`].
struct TutteAt {
    x: i64,
    y: i64,
}

impl Interpretation for TutteAt {
    type Value = Exact;
    fn atom(&self, cost: i64, item: Item, _: u8) -> Exact {
        let base = match item {
            Item::Cell(_) => self.y,
            Item::Vertex(_) => self.x - 1,
        };
        Exact::from(i128::from(base)).power(cost as u32)
    }
}

/// Every edge is present with probability `p`, independently.
struct EdgesSurvive {
    p: f64,
}

impl Interpretation for EdgesSurvive {
    type Value = f64;
    fn atom(&self, cost: i64, item: Item, mark: u8) -> f64 {
        match (item, mark) {
            (Item::Vertex(_), _) => 1.0,
            (Item::Cell(_), 1) => self.p,
            // Present or not: the edge lies inside a component.
            (Item::Cell(_), _) if cost == 1 => 1.0,
            _ => 1.0 - self.p,
        }
    }
}

/// Connected sets that dominate the graph. A slot of a chosen vertex has a block; the tag of
/// another one says whether it is dominated. `extra` is 1 once the set is complete.
struct ConnectedDomination {
    /// Solutions that choose more vertices than this may be left out.
    budget: usize,
}

const DOMINATED: u8 = 1;

impl Algebra for ConnectedDomination {
    const BLOCKS: bool = true;

    fn vertex<const W: usize>(&self, mut s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        // All of a complete set has closed, so nothing can dominate a new vertex.
        if s.extra == 0 {
            emit(s, 0, 0);
            s.set_block(s.last(), s.fresh_block());
            if s.slots().iter().filter(|&&x| x & 0xff != 0).count() <= self.budget {
                emit(s, 1, 1);
            }
        }
    }

    fn cell<const W: usize>(&self, mut s: State<W>, slots: &[u8], _: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let (u, v) = (slots[0] as usize, slots[1] as usize);
        match (s.block(u), s.block(v)) {
            (0, 0) => {}
            (0, _) => s.set_tag(u, DOMINATED),
            (_, 0) => s.set_tag(v, DOMINATED),
            (a, b) => s.union(a, b),
        }
        emit(s, 0, 0);
    }

    fn forget<const W: usize>(&self, mut s: State<W>, slot: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        if s.block(slot) == 0 {
            if s.tag(slot) == DOMINATED {
                emit(s, 0, 0);
            }
        } else if s.shares_block(slot) {
            emit(s, 0, 0);
        } else if (0..s.len()).all(|i| i == slot || s.tag(i) == DOMINATED) {
            s.extra = 1;
            emit(s, 0, 0);
        }
    }
}

/// Sets of removed vertices, with the components of the rest. A removed vertex has block 0.
/// `extra` counts the components that have closed.
struct Separator {
    /// Cost of a removed vertex.
    removed: i64,
    /// Cost of a component of the rest.
    component: i64,
    /// Count components up to this number only.
    count_to: u64,
    /// Largest size allowed for a component. The tag of a slot is the size of its component so far.
    largest: Option<u8>,
    /// Solutions that remove more vertices than this may be left out.
    budget: usize,
}

impl Algebra for Separator {
    const BLOCKS: bool = true;

    fn vertex<const W: usize>(&self, mut s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        if s.slots().iter().filter(|&&x| x & 0xff == 0).count() <= self.budget {
            emit(s, self.removed, 1);
        }
        let v = s.last();
        s.set_block(v, s.fresh_block());
        s.set_tag(v, u8::from(self.largest.is_some()));
        emit(s, 0, 0);
    }

    fn cell<const W: usize>(&self, mut s: State<W>, slots: &[u8], _: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let (u, v) = (slots[0] as usize, slots[1] as usize);
        let (a, b) = (s.block(u), s.block(v));
        if a != b && a != 0 && b != 0 {
            s.union(a, b);
            if let Some(largest) = self.largest {
                let size = u16::from(s.tag(u)) + u16::from(s.tag(v));
                if size > u16::from(largest) {
                    return;
                }
                for i in 0..s.len() {
                    if s.block(i) == a {
                        s.set_tag(i, size as u8);
                    }
                }
            }
        }
        emit(s, 0, 0);
    }

    fn forget<const W: usize>(&self, mut s: State<W>, slot: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        if s.block(slot) == 0 || s.shares_block(slot) {
            emit(s, 0, 0);
        } else {
            s.extra = (s.extra + 1).min(self.count_to);
            emit(s, self.component, 0);
        }
    }
}

/// Ways to split the vertices into two sides, by the number of edges between them. The tag of a
/// slot is its side. While a side has no cycle, its blocks are its components; bit `i` of `extra`
/// says that side `i` has a cycle.
struct CyclicSides;

impl Algebra for CyclicSides {
    const BLOCKS: bool = true;

    fn vertex<const W: usize>(&self, mut s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let v = s.last();
        let fresh = s.fresh_block();
        for side in 0..2 {
            s.set_tag(v, side);
            s.set_block(v, if s.extra >> side & 1 == 1 { 0 } else { fresh });
            emit(s, 0, side + 1);
        }
    }

    fn cell<const W: usize>(&self, mut s: State<W>, slots: &[u8], _: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let (u, v) = (slots[0] as usize, slots[1] as usize);
        let side = s.tag(u);
        if side != s.tag(v) {
            emit(s, 1, 0);
            return;
        }
        let (a, b) = (s.block(u), s.block(v));
        if a != b {
            s.union(a, b);
        } else if a != 0 {
            s.extra |= 1 << side;
            for i in 0..s.len() {
                if s.tag(i) == side {
                    s.set_block(i, 0);
                }
            }
        }
        emit(s, 0, 0);
    }

    fn forget<const W: usize>(&self, s: State<W>, _: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
    }
}

fn number(arg: &Arg) -> f64 {
    match arg {
        Arg::Num(x) => *x,
        Arg::Graph(..) => f64::NAN,
    }
}

/// The product of a value over the connected components.
fn over_components(
    s: &Structure,
    value: impl Fn(&Structure) -> Result<Exact, TooLarge>,
) -> Result<Exact, TooLarge> {
    let mut product = Exact::from(1);
    for part in s.components() {
        product = product.times(&value(&s.induced(&part))?);
    }
    Ok(product)
}

fn rounded(x: Result<Exact, TooLarge>) -> Value {
    x.map_or_else(Value::from, |x| Value::Num(x.to_f64()))
}

fn sole<T>(table: std::collections::BTreeMap<u64, T>) -> Option<T> {
    table.into_values().next()
}

/// The Potts partition function of a connected graph, as [`Potts::sum`] defines it, for a value
/// below `2^bits`.
///
/// The fold is best on graphs with few open vertices and the sum over all vertex sets on small
/// dense ones. Nobody can tell in advance how many states a fold will meet, so it starts, and it
/// has to stop once it has cost as much as the other method would.
pub(super) fn potts(s: &Structure, potts: Potts, bits: usize) -> Result<Exact, TooLarge> {
    let other = if s.n <= subsets::MAX_VERTICES { subsets::primes_for(bits) } else { None };
    // Steps of the other method that take somewhat longer than one state of the fold, so that a
    // fold that gives up has cost less than what follows.
    const STEPS_PER_STATE: u64 = 1500;
    let most_work = other.map_or(u64::MAX, |primes| {
        let n = s.n as u64;
        ((primes as u64 * n * n) << n) / STEPS_PER_STATE
    });
    match potts_by_fold(most_work, s, potts) {
        Err(TooLarge) if other.is_some() => potts.sum(s, bits).ok_or(TooLarge),
        found => found,
    }
}

fn potts_by_fold(most_work: u64, s: &Structure, potts: Potts) -> Result<Exact, TooLarge> {
    // With a positive number of colors, no more classes than that can be open.
    let most = if potts.colors > 0 { usize::try_from(potts.colors).unwrap_or(usize::MAX) } else { usize::MAX };
    let algebra = ColorClasses { colors: most, proper: potts.inside == 0 };
    let sum = sole(fold_within(most_work, &algebra, &PottsAt(potts), s)?).unwrap_or(Exact::from(0));
    Ok(divided(sum, potts.divisor, s.n - 1))
}

/// An upper bound for the bits of `base^times`, for a positive base.
fn bits_of_power(base: u64, times: usize) -> usize {
    ((base as f64).log2() * times as f64) as usize + 1
}

fn num_colorings(s: &Structure, args: &[Arg]) -> Value {
    let k = number(&args[0]) as i64;
    if k == 0 {
        return Value::Num(f64::from(s.n == 0));
    }
    let proper = Potts { colors: k, inside: 0, across: 1, divisor: 1 };
    rounded(over_components(s, |part| {
        // For negative k, the absolute value counts pairs of an orientation and a map.
        let bits = bits_of_power(k.unsigned_abs() + if k < 0 { part.n as u64 } else { 0 }, part.n - 1);
        Ok(potts(part, proper, bits)?.times(&Exact::from(i128::from(k))))
    }))
}

/// Stanley's theorem: this is `|P(-1)|` for the chromatic polynomial, or `T(2, 0)`.
fn num_acyclic_orientations(s: &Structure, _: &[Arg]) -> Value {
    rounded(over_components(s, |part| tutte_of_connected(part, 2, 0)))
}

/// `x / d^times`, when that is an integer. `|d|` must be positive and fit in 32 bits.
fn divided(x: Exact, d: i64, times: usize) -> Exact {
    let (mut negative, mut digits) = match x {
        Exact::Small(x) => (x < 0, (0..4).map(|i| (x.unsigned_abs() >> (32 * i)) as u32).collect::<Vec<_>>()),
        Exact::Big(negative, digits) => (negative, digits.into_vec()),
    };
    negative ^= d < 0 && times % 2 == 1;
    if d.unsigned_abs() > 1 {
        for _ in 0..times {
            let mut rest = 0;
            for digit in digits.iter_mut().rev() {
                rest = rest << 32 | u64::from(*digit);
                *digit = (rest / d.unsigned_abs()) as u32;
                rest %= d.unsigned_abs();
            }
        }
    }
    let base = Exact::from(1 << 32);
    let size = digits.iter().rev().fold(Exact::from(0), |x, &digit| x.times(&base).plus(&Exact::from(i128::from(digit))));
    if negative { size.negated() } else { size }
}

/// Fortuin and Kasteleyn: with `q = (x - 1)(y - 1)` colors and weight `y` for an edge inside a
/// class, the partition function of a connected graph is `(x - 1) (y - 1)^n T(x, y)`.
fn tutte_of_connected(s: &Structure, x: i64, y: i64) -> Result<Exact, TooLarge> {
    if y == 1 {
        let table = fold(&Clusters { connected: x == 1 }, &TutteAt { x, y }, s)?;
        return Ok(sole(table).unwrap_or(Exact::from(0)));
    }
    // T has no negative coefficients, and at x, y >= 1 it is a sum over all edge sets.
    let largest = |z: i64| z.unsigned_abs().saturating_sub(1).max(1);
    let bits = s.cells.len() + bits_of_power(largest(x), s.n - 1) + bits_of_power(largest(y), s.cells.len() + 1 - s.n);
    potts(s, Potts { colors: (x - 1) * (y - 1), inside: y, across: 1, divisor: y - 1 }, bits)
}

fn tutte(s: &Structure, args: &[Arg]) -> Value {
    let (x, y) = (number(&args[0]) as i64, number(&args[1]) as i64);
    rounded(over_components(s, |part| tutte_of_connected(part, x, y)))
}

/// Reliability is the Potts model with no colors at all: `T(1, 1 / (1 - p))`, scaled. For a
/// fraction `p = a/b` with a small `b`, times `b` for each edge it is a whole number, so signs do no
/// harm, and the model has far fewer states than the edge sets.
fn reliability_of_fraction(s: &Structure, p: f64) -> Option<f64> {
    if s.n < 2 || p <= 0.0 || p >= 1.0 {
        return None;
    }
    let (a, b) = (2..=1000).map(|b| ((p * f64::from(b)).round(), b)).find(|&(a, b)| a / f64::from(b) == p)?;
    let bits = bits_of_power(b as u64, s.cells.len());
    // Beyond this, floating point is faster than numbers of this size.
    subsets::primes_for(bits)?;
    let model = Potts { colors: 0, inside: i64::from(b), across: i64::from(b) - a as i64, divisor: 1 };
    let whole = potts(s, model, bits).ok()?;
    Some(whole.to_f64() / Exact::from(i128::from(b)).power(s.cells.len() as u32).to_f64())
}

fn reliability(s: &Structure, args: &[Arg]) -> Value {
    if s.components().len() > 1 {
        return Value::Num(0.0);
    }
    let p = number(&args[0]);
    if let Some(exact) = reliability_of_fraction(s, p) {
        return Value::Num(exact);
    }
    match fold(&Clusters { connected: true }, &EdgesSurvive { p }, s) {
        Err(e) => e.into(),
        Ok(table) => Value::Num(sole(table).unwrap_or(0.0)),
    }
}

fn connected_domination(s: &Structure, _: &[Arg]) -> Value {
    if s.n == 0 || s.components().len() > 1 {
        return Value::Undefined;
    }
    // A set of k >= 2 dominates at most 2 + k (D - 1) vertices for largest degree D, so begin
    // there. A small budget keeps the table small on dense graphs.
    let most = s.neighbors().iter().map(Vec::len).max().unwrap_or(0);
    let mut budget = (s.n - 1).div_ceil(most.max(2) - 1).clamp(2, s.n.max(2));
    loop {
        match fold(&ConnectedDomination { budget }, &Minimize, s) {
            Err(e) => return e.into(),
            Ok(table) => match table.get(&1) {
                Some(x) if x.0 <= budget as i64 || budget >= s.n => return Value::Num(x.0 as f64),
                _ => budget *= 2,
            },
        }
    }
}

/// Dinkelbach's method: a set whose ratio is below `p/q` makes `q|S| - p c(G - S)` negative, so
/// repeated minimization of that sum reaches the smallest ratio.
fn toughness(s: &Structure, _: &[Arg]) -> Value {
    if s.components().len() > 1 {
        return Value::Num(0.0);
    }
    // The size of S is added below the digits of the sum, to read both numbers off the optimum.
    let digits = s.n as i64 + 1;
    // The neighbors of a vertex separate it from the rest, unless they are the whole rest.
    let degrees = s.neighbors().into_iter().map(|row| row.len() as i64);
    let Some(least) = degrees.filter(|&d| d + 1 < s.n as i64).min() else { return Value::Undefined };
    let (mut p, mut q) = (least, 2);
    loop {
        let cut = Separator { removed: q * digits + 1, component: -p * digits, count_to: 2, largest: None, budget: usize::MAX };
        let table = match fold(&cut, &Minimize, s) {
            Err(e) => return e.into(),
            Ok(table) => table,
        };
        let Some(best) = table.get(&2) else { return Value::Undefined };
        let sum = best.0.div_euclid(digits);
        if sum == 0 {
            return Value::Num(p as f64 / q as f64);
        }
        let removed = best.0.rem_euclid(digits);
        (p, q) = (removed, (q * removed - sum) / p);
    }
}

fn vertex_integrity(s: &Structure, _: &[Arg]) -> Value {
    // Fewest vertices to remove so that no component is larger than `size`, or `budget + 1` if
    // that is smaller.
    let removed = |size: i64, budget: i64| -> Result<i64, TooLarge> {
        let largest = Some(u8::try_from(size).map_err(|_| TooLarge)?);
        let cut = Separator { removed: 1, component: 0, count_to: 0, largest, budget: budget as usize };
        Ok(fold(&cut, &Minimize, s)?.get(&0).map_or(budget + 1, |x| x.0.min(budget + 1)))
    };
    // Without removing anything, the largest component remains.
    let mut best = s.components().iter().map(Vec::len).max().unwrap_or(0) as i64;
    let mut search = || {
        // Integrity grows like the square root of the order on long graphs, so start there.
        let start = (s.n as f64).sqrt().ceil() as i64;
        if start + 1 < best {
            best = best.min(start + removed(start, best - start - 1)?);
        }
        // Smaller sizes need at least as many removals, so each result rules out some of them.
        // The budget is what would improve `best`.
        let (mut size, mut fewest) = (best, 1);
        loop {
            size = (size - 1).min(best - fewest - 1);
            if size < 1 {
                return Ok(best);
            }
            fewest = removed(size, best - size - 1)?;
            best = best.min(size + fewest);
        }
    };
    search().map_or_else(|e: TooLarge| e.into(), |x| Value::Num(x as f64))
}

/// Removing the edges around one of the components with a cycle is enough, so this is a cut with
/// a cycle on both sides.
fn cyclic_edge_connectivity(s: &Structure, _: &[Arg]) -> Value {
    match fold(&CyclicSides, &Minimize, s) {
        Err(e) => e.into(),
        Ok(table) => table.get(&3).map_or(Value::Undefined, |x| Value::Num(x.0 as f64)),
    }
}

pub const PARAMETERS: &[Parameter] = &[
    Parameter {
        name: "num_colorings",
        number: 165,
        kind: Kind::Simple,
        label: "Proper Colorings",
        group: "Counting",
        description: "Number of proper vertex colorings with k given colors, the chromatic polynomial at k.",
        accepts: &[Accepts::Whole { name: "k", min: 0, max: 1_000_000_000 }],
        example: "3",
        boolean: false,
        cost: Cost::High,
        eval: num_colorings,
    },
    Parameter {
        name: "num_acyclic_orientations",
        number: 17,
        kind: Kind::Simple,
        label: "Acyclic Orientations",
        group: "Counting",
        description: "Number of ways to direct all edges without a directed cycle.",
        accepts: &[],
        example: "",
        boolean: false,
        cost: Cost::High,
        eval: num_acyclic_orientations,
    },
    Parameter {
        name: "tutte",
        number: 164,
        kind: Kind::Simple,
        label: "Tutte Polynomial",
        group: "Counting",
        description: "Tutte polynomial T(x, y) at whole numbers x and y, such as T(1, 1), the number of spanning trees.",
        accepts: &[
            Accepts::Whole { name: "x", min: -1_000_000, max: 1_000_000 },
            Accepts::Whole { name: "y", min: -1_000_000, max: 1_000_000 },
        ],
        example: "1,2",
        boolean: false,
        cost: Cost::High,
        eval: tutte,
    },
    Parameter {
        name: "reliability",
        number: 167,
        kind: Kind::Simple,
        label: "Reliability",
        group: "Connectivity",
        description: "Probability that the graph stays connected when each edge survives with probability p, independently.",
        accepts: &[Accepts::Real { name: "p", min: 0.0, max: 1.0 }],
        example: "0.5",
        boolean: false,
        cost: Cost::High,
        eval: reliability,
    },
    Parameter {
        name: "connected_domination_number",
        number: 84,
        kind: Kind::Simple,
        label: "Connected Domination Number",
        group: "Domination",
        description: "Fewest vertices that induce a connected graph and dominate all others; undefined if disconnected.",
        accepts: &[],
        example: "",
        boolean: false,
        cost: Cost::High,
        eval: connected_domination,
    },
    Parameter {
        name: "toughness",
        number: 58,
        kind: Kind::Simple,
        label: "Toughness",
        group: "Connectivity",
        description: "Smallest |S| / c over vertex sets S that leave c ≥ 2 components; undefined for complete graphs.",
        accepts: &[],
        example: "",
        boolean: false,
        cost: Cost::High,
        eval: toughness,
    },
    Parameter {
        name: "vertex_integrity",
        number: 59,
        kind: Kind::Simple,
        label: "Vertex Integrity",
        group: "Connectivity",
        description: "Smallest |S| plus order of the largest component of G − S, over all vertex sets S.",
        accepts: &[],
        example: "",
        boolean: false,
        cost: Cost::High,
        eval: vertex_integrity,
    },
    Parameter {
        name: "cyclic_edge_connectivity",
        number: 55,
        kind: Kind::Simple,
        label: "Cyclic Edge Connectivity",
        group: "Connectivity",
        description: "Fewest edges whose removal leaves two components with cycles; undefined if none do.",
        accepts: &[],
        example: "",
        boolean: false,
        cost: Cost::High,
        eval: cyclic_edge_connectivity,
    },
];

#[cfg(test)]
mod tests {
    use super::super::fold::{check_laws, fold_term};
    use super::super::functor::named_graph;
    use super::super::term::Term;
    use super::*;
    use crate::graph::builders::Rng;
    use crate::graph::Graph;

    fn at(s: &Structure, f: fn(&Structure, &[Arg]) -> Value, args: &[f64]) -> Value {
        f(s, &args.iter().map(|&x| Arg::Num(x)).collect::<Vec<_>>())
    }

    fn random_graph(n: usize, m: usize, seed: &mut u64) -> Structure {
        let mut pairs: Vec<(usize, usize)> = (0..n).flat_map(|u| (u + 1..n).map(move |v| (u, v))).collect();
        for i in (1..pairs.len()).rev() {
            *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            pairs.swap(i, (*seed >> 33) as usize % (i + 1));
        }
        pairs.truncate(m);
        Structure::simple(n, pairs)
    }

    /// Order and number of edges of each component left by the vertices and edges in two masks.
    fn components(s: &Structure, vertices: u32, edges: u64) -> Vec<(usize, usize)> {
        let kept: Vec<(usize, usize)> = s
            .cells
            .iter()
            .enumerate()
            .filter(|(i, c)| edges >> i & 1 == 1 && c.ends.iter().all(|&v| vertices >> v & 1 == 1))
            .map(|(_, c)| (c.ends[0] as usize, c.ends[1] as usize))
            .collect();
        let parts = Structure::simple(s.n, kept.iter().copied()).components();
        parts
            .iter()
            .filter(|part| vertices >> part[0] & 1 == 1)
            .map(|part| (part.len(), kept.iter().filter(|(u, _)| part.contains(u)).count()))
            .collect()
    }

    fn orders(n: usize) -> Vec<Vec<usize>> {
        vec![(0..n).collect(), (0..n).rev().collect(), (0..n).step_by(2).chain((1..n).step_by(2)).collect()]
    }

    #[test]
    fn values_do_not_depend_on_the_order() {
        for name in ["Petersen", "K5", "K3_4", "C7", "P6"] {
            let g = named_graph(name).unwrap();
            let orders = orders(g.n);
            for connected in [true, false] {
                check_laws(&Clusters { connected }, &g, &orders);
            }
            check_laws(&ConnectedDomination { budget: usize::MAX }, &g, &orders);
            check_laws(&CyclicSides, &g, &orders);
            check_laws(&Separator { removed: 1, component: 2, count_to: 2, largest: None, budget: usize::MAX }, &g, &orders);
            check_laws(&Separator { removed: 1, component: 0, count_to: 0, largest: Some(3), budget: usize::MAX }, &g, &orders);
        }
    }

    /// The choices of a class are counted relative to the open ones, so its laws hold for
    /// [`PottsAt`], not for every weight as `check_laws` tests.
    #[test]
    fn color_classes_do_not_depend_on_the_order() {
        for name in ["Petersen", "K5", "K3_4", "C7", "P6"] {
            let g = named_graph(name).unwrap();
            for (colors, inside) in [(3, 0), (-1, 0), (0, 3), (-4, -1), (6, 2)] {
                let rule = ColorClasses { colors: usize::MAX, proper: inside == 0 };
                let want = tutte_sum(&g, colors, inside);
                for order in orders(g.n) {
                    let mut term = Term::with_order(&g, &order).unwrap();
                    for _ in 0..2 {
                        let got = fold_term(&rule, &PottsAt(Potts { colors, inside, across: 1, divisor: 1 }), &g, &term).unwrap();
                        assert_eq!(sole(got).unwrap(), Exact::from(want), "{name} {colors} {inside}");
                        term.steps.iter_mut().for_each(|s| s.classes.clear());
                    }
                }
            }
        }
    }

    /// The sum over edge sets `A` of `q^(c(A) - 1) (y - 1)^|A|`.
    fn tutte_sum(s: &Structure, q: i64, y: i64) -> i128 {
        let term = |a: u32| {
            let classes = components(s, !0, a.into()).len() as u32;
            i128::from(q).pow(classes - 1) * i128::from(y - 1).pow(a.count_ones())
        };
        (0..1u32 << s.cells.len()).map(term).sum()
    }

    #[test]
    fn edge_set_sums_match_brute_force() {
        let mut seed = 5;
        for (n, m) in [(8, 9), (8, 11), (9, 10), (10, 10), (7, 12)] {
            let g = random_graph(n, m, &mut seed);
            let subsets = 0..1u32 << m;
            let parts: Vec<Vec<(usize, usize)>> = subsets.clone().map(|a| components(&g, !0, a.into())).collect();
            let whole = parts[parts.len() - 1].len();
            for (x, y) in [(1, 1), (0, 0), (1, 0), (0, 1), (2, 1), (-1, -1), (-2, 3), (3, -2), (1, 4), (0, 2), (1, -1)] {
                let sum: i64 = parts
                    .iter()
                    .zip(subsets.clone())
                    .map(|(p, a)| {
                        i64::pow(x - 1, (p.len() - whole) as u32)
                            * i64::pow(y - 1, a.count_ones() + p.len() as u32 - n as u32)
                    })
                    .sum();
                assert_eq!(at(&g, tutte, &[x as f64, y as f64]), Value::Num(sum as f64), "T({x},{y}) of {g:?}");
            }
            for p in [0.0, 0.3, 1.0] {
                let connected = parts.iter().zip(subsets.clone()).filter(|(c, _)| c.len() == 1);
                let want: f64 =
                    connected.map(|(_, a)| p_power(p, a.count_ones()) * p_power(1.0 - p, m as u32 - a.count_ones())).sum();
                let Value::Num(got) = at(&g, reliability, &[p]) else { panic!() };
                assert!((got - want).abs() < 1e-12, "{got} {want}");
            }
            for k in [1u32, 2, 3] {
                let proper = (0..k.pow(n as u32)).filter(|c| {
                    let color = |v: u32| c / k.pow(v) % k;
                    g.cells.iter().all(|e| color(e.ends[0]) != color(e.ends[1]))
                });
                assert_eq!(at(&g, num_colorings, &[f64::from(k)]), Value::Num(proper.count() as f64));
            }
            let cuts = parts.iter().zip(subsets).filter(|(p, _)| p.iter().filter(|c| c.1 >= c.0).count() >= 2);
            let cut = cuts.map(|(_, a)| m as u32 - a.count_ones()).min();
            let want = cut.map_or(Value::Undefined, |k| Value::Num(f64::from(k)));
            assert_eq!(at(&g, cyclic_edge_connectivity, &[]), want, "{g:?}");
        }
    }

    /// Beyond the graphs above, where the fold always finishes first.
    #[test]
    fn both_methods_and_the_edge_sets_agree_on_dense_graphs() {
        let mut rng = Rng::new(2);
        for n in [9, 11, 13] {
            let mut g: Graph<u128> = Graph::empty(n);
            for v in 1..n {
                g.add_edge(v - 1, v);
                (0..v).filter(|_| rng.next_usize(10) < 6).collect::<Vec<_>>().into_iter().for_each(|u| {
                    g.add_edge(u, v);
                });
            }
            let s = Structure::from_graph(&g);
            for (x, y) in [(1, 2), (2, 0), (-3, 4), (3, -2), (0, 7)] {
                let model = Potts { colors: (x - 1) * (y - 1), inside: y, across: 1, divisor: y - 1 };
                let bits = 8 * s.cells.len();
                assert_eq!(model.sum(&s, bits).ok_or(TooLarge), potts_by_fold(u64::MAX, &s, model), "T({x},{y}) of {g:?}");
            }
            for p in [0.25, 0.5, 0.9] {
                let sets = fold(&Clusters { connected: true }, &EdgesSurvive { p }, &s).unwrap();
                let (got, want) = (reliability_of_fraction(&s, p).unwrap(), sole(sets).unwrap());
                assert!((got - want).abs() < 1e-12, "{got} {want}");
            }
        }
    }

    fn p_power(p: f64, k: u32) -> f64 {
        p.powi(k as i32)
    }

    #[test]
    fn vertex_set_optima_match_brute_force() {
        let mut seed = 11;
        for (n, m) in [(8, 10), (8, 18), (9, 12), (9, 22), (10, 12), (10, 16), (10, 30), (10, 40), (9, 7)] {
            let g = random_graph(n, m, &mut seed);
            let all = (1u32 << n) - 1;
            let nbrs = g.masks().unwrap();
            let rests: Vec<(u32, Vec<(usize, usize)>)> =
                (0..=all).map(|cut| (cut, components(&g, all & !cut, !0))).collect();
            let size = |x: Option<f64>| x.map_or(Value::Undefined, Value::Num);
            let tough = rests.iter().filter(|r| r.1.len() > 1).map(|r| f64::from(r.0.count_ones()) / r.1.len() as f64);
            assert_eq!(at(&g, toughness, &[]), size(tough.min_by(f64::total_cmp)), "{g:?}");
            let intact = rests.iter().map(|r| r.0.count_ones() as usize + r.1.iter().map(|c| c.0).max().unwrap_or(0));
            assert_eq!(at(&g, vertex_integrity, &[]), size(intact.min().map(|x| x as f64)), "{g:?}");
            let dominating = rests.iter().filter(|r| {
                let set = all & !r.0;
                r.1.len() == 1 && (0..n).all(|v| (nbrs[v] as u32 | 1 << v) & set != 0)
            });
            let fewest = dominating.map(|r| n as f64 - f64::from(r.0.count_ones())).min_by(f64::total_cmp);
            assert_eq!(at(&g, connected_domination, &[]), size(fewest), "{g:?}");
        }
    }

    #[test]
    fn known_values() {
        let value = |g: &str, f, args: &[f64]| at(&named_graph(g).unwrap(), f, args);
        assert_eq!(value("Petersen", num_colorings, &[3.0]), Value::Num(120.0));
        assert_eq!(value("Petersen", num_acyclic_orientations, &[]), Value::Num(16680.0));
        assert_eq!(value("Petersen", tutte, &[1.0, 1.0]), Value::Num(2000.0));
        assert_eq!(value("Petersen", reliability, &[0.5]), Value::Num(373.0 / 2048.0));
        assert_eq!(value("Petersen", toughness, &[]), Value::Num(4.0 / 3.0));
        assert_eq!(value("Petersen", vertex_integrity, &[]), Value::Num(6.0));
        assert_eq!(value("Petersen", cyclic_edge_connectivity, &[]), Value::Num(5.0));
        assert_eq!(value("Petersen", connected_domination, &[]), Value::Num(4.0));
        assert_eq!(value("K4", cyclic_edge_connectivity, &[]), Value::Undefined);
        assert_eq!(value("K4", toughness, &[]), Value::Undefined);
        assert_eq!(value("K1", connected_domination, &[]), Value::Num(1.0));
        assert_eq!(value("K3_5", toughness, &[]), Value::Num(0.6));
        // 40! acyclic orientations, and 40^38 spanning trees.
        let factorial = (1..=40).fold(Exact::from(1), |x, k| x.times(&Exact::from(k)));
        assert_eq!(value("K40", num_acyclic_orientations, &[]), Value::Num(factorial.to_f64()));
        // Integrity of a cycle: ceil(2 sqrt(n)) - 1. A size above 255 is never needed here.
        let cycle = Structure::simple(300, (0..300).map(|i| (i, (i + 1) % 300)));
        assert_eq!(at(&cycle, vertex_integrity, &[]), Value::Num(34.0));
        // The Tutte polynomial of a cycle at (3, 5): 3 + 3^2 + ... + 3^299 + 5.
        let sum = (1..300).fold(Exact::from(5), |x, i| x.plus(&Exact::from(3).power(i)));
        assert_eq!(at(&cycle, tutte, &[3.0, 5.0]), Value::Num(sum.to_f64()));
    }

    #[test]
    fn exact_division_of_large_numbers() {
        let big = Exact::from(-7).power(90).times(&Exact::from(12_345));
        assert_eq!(divided(big, -7, 90), Exact::from(12_345));
        assert_eq!(divided(Exact::from(-5), -1, 3), Exact::from(5));
        let d = -(1i64 << 32) + 1;
        assert_eq!(divided(Exact::from(i128::from(d)).power(9), d, 6), Exact::from(i128::from(d)).power(3));
    }
}
