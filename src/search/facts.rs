//! What a search knows about its current graph.
//!
//! The requirements of a query often need the same values: the diameter and the Wiener index both
//! come from the distances, and one formula can name a property several times. [`Facts`] works out
//! each value at most once per graph, and keeps counts of short cycles, cliques and independent sets
//! up to date from the edge that changed instead of counting again.

use crate::graph::bits::Bits;
use crate::query::formula::Subject;
use crate::cat::structure::Kind;
use crate::graph::Graph;
use crate::props::spectral_chem::{adjacency_value, laplacian_value};
use crate::props::structural::{distance_stats, distance_value};
use crate::props::registry::Source;
use crate::props::spectral::{adjacency_spectrum, laplacian_spectrum};
use std::cell::{Cell, OnceCell, RefCell};

/// Longest cycles that are counted from the edge that changed.
const LONGEST: usize = 7;

/// A property that the query uses, and its value on the current graph once it is known.
struct Slot {
    name: String,
    source: Source,
    value: Option<Option<f64>>,
}

/// Values of the current graph of a search. [`Facts::toggled`] must hear of every change.
#[derive(Default)]
pub struct Facts {
    slots: RefCell<Vec<Slot>>,
    adjacency: OnceCell<Vec<f64>>,
    laplacian: OnceCell<Vec<f64>>,
    distances: OnceCell<Option<(usize, usize, u64, f64)>>,
    counts: Cell<Counts>,
}

/// Everything that is counted from the edge that changed.
#[derive(Clone, Copy, Debug, Default)]
pub struct Counts {
    cycles: Cycles,
    cliques: Sets,
    independent: Sets,
    lengths: [Length; LENGTHS],
}

/// Number of cycles with exactly `length` edges.
#[derive(Clone, Copy, Debug, Default)]
struct Length {
    /// 0 if nothing is counted.
    length: usize,
    count: u64,
}

/// Number of different cycle lengths that are counted one by one.
const LENGTHS: usize = 8;
/// Paths that are looked at to count the cycles through one edge. Cycles that need more are not
/// counted this way.
const MOST_PATHS: usize = 20_000;

/// Halves of cycles, by the vertex where they end.
struct Halves<B: Bits> {
    /// Position of the last half that ends at each vertex, plus 1.
    last: Vec<usize>,
    /// Vertices of the half, and the position of the one before with the same end.
    halves: Vec<(B, usize)>,
}

/// Number of paths with `length - 1` edges between `u` and `v`, which are not joined. Together with
/// an edge between them each makes a cycle. Half of each path is looked up instead of walked.
fn closing<B: Bits>(g: &Graph<B>, u: usize, v: usize, length: usize) -> u64 {
    fn walk<B: Bits>(g: &Graph<B>, at: usize, used: B, left: usize, visit: &mut impl FnMut(usize, B)) {
        if left == 0 {
            return visit(at, used);
        }
        let mut next = g.row(at) & !used;
        while next != B::ZERO {
            let w = next.trailing_zeros() as usize;
            next.clear_lowest();
            walk(g, w, used | B::bit(w), left - 1, visit);
        }
    }
    let (from_u, from_v) = ((length - 1) / 2, length / 2);
    let mut known = Halves { last: vec![0; g.n()], halves: Vec::new() };
    walk(g, u, B::bit(u) | B::bit(v), from_u, &mut |end, used| {
        known.halves.push((used, known.last[end]));
        known.last[end] = known.halves.len();
    });
    let mut count = 0;
    walk(g, v, B::bit(u) | B::bit(v), from_v, &mut |end, used| {
        let other = used & !(B::bit(end) | B::bit(u) | B::bit(v));
        let mut i = known.last[end];
        while i > 0 {
            let (half, before) = known.halves[i - 1];
            count += u64::from(half & other == B::ZERO);
            i = before;
        }
    });
    count
}

/// Number of cliques, or of independent sets, with `size` vertices.
#[derive(Clone, Copy, Debug, Default)]
struct Sets {
    /// 0 if nothing is counted.
    size: usize,
    /// Nothing if there were too many to begin with.
    count: Option<u64>,
}

/// Sets that are counted one by one. With more than this, a change of one edge can affect too many.
const MOST_SETS: usize = 100_000;

/// Number of subsets of `within` with `size` vertices that are cliques, or that are independent, but
/// at most `most` or slightly more.
fn count_sets<B: Bits>(g: &Graph<B>, within: B, size: usize, independent: bool, most: usize) -> usize {
    match size {
        0 => return 1,
        1 => return within.count_ones() as usize,
        _ => {}
    }
    let (mut rest, mut count) = (within, 0);
    while rest.count_ones() as usize >= size && count <= most {
        let v = rest.trailing_zeros() as usize;
        rest.clear_lowest();
        let next = if independent { rest & !g.row(v) } else { rest & g.row(v) };
        if next.count_ones() as usize >= size - 1 {
            count += count_sets(g, next, size - 1, independent, most - count);
        }
    }
    count
}

impl Sets {
    /// Take note that the edge between `u` and `v`, which is not in `g`, was added or removed.
    fn toggled<B: Bits>(&mut self, g: &Graph<B>, u: usize, v: usize, added: bool, independent: bool) {
        let Some(count) = self.count.as_mut().filter(|_| self.size >= 2) else { return };
        let (a, b) = (g.row(u), g.row(v));
        let within = if independent { B::first(g.n()) & !(a | b | B::bit(u) | B::bit(v)) } else { a & b };
        let change = count_sets(g, within, self.size - 2, independent, usize::MAX) as u64;
        // A new edge completes cliques and spoils independent sets.
        if added != independent { *count += change } else { *count -= change }
    }
}

/// Number of cycles of each length up to `longest`, or nothing if `longest` is 0.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Cycles {
    longest: usize,
    count: [i64; LONGEST + 1],
}

/// Count the paths between `u` and `v` with 2 to `longest - 1` edges, by the length of the cycle
/// that an edge between `u` and `v` closes. That edge must not be in the graph.
fn closing_paths<B: Bits>(g: &Graph<B>, u: usize, v: usize, longest: usize) -> [i64; LONGEST + 1] {
    fn extend<B: Bits>(g: &Graph<B>, at: usize, used: B, target: usize, length: usize, longest: usize, out: &mut [i64]) {
        // `length` edges so far, so two more and the closing one make a cycle of `length + 3`.
        out[length + 3] += i64::from((g.row(at) & g.row(target) & !used).count_ones());
        if length + 4 > longest {
            return;
        }
        let mut next = g.row(at) & !used;
        while next != B::ZERO {
            let w = next.trailing_zeros() as usize;
            next.clear_lowest();
            extend(g, w, used | B::bit(w), target, length + 1, longest, out);
        }
    }
    let mut out = [0; LONGEST + 1];
    extend(g, u, B::bit(u) | B::bit(v), v, 0, longest, &mut out);
    out
}

/// Whether the edge between `u` and `v` lies on a cycle with at most `longest` edges.
pub(crate) fn on_short_cycle<B: Bits>(g: &Graph<B>, u: usize, v: usize, longest: usize) -> bool {
    let (mut near_u, mut near_v) = (g.row(u) & !B::bit(v), g.row(v) & !B::bit(u));
    let grow = |set: B, avoid: B| {
        let (mut out, mut rest) = (set, set);
        while rest != B::ZERO {
            out |= g.row(rest.trailing_zeros() as usize);
            rest.clear_lowest();
        }
        out & !avoid
    };
    // The two sets together reach across cycles of length 3, 4, 5, ...
    let mut length = 3;
    while length <= longest {
        if near_u & near_v != B::ZERO {
            return true;
        }
        if length % 2 == 1 {
            near_u = grow(near_u, B::bit(u) | B::bit(v));
        } else {
            near_v = grow(near_v, B::bit(u) | B::bit(v));
        }
        length += 1;
    }
    false
}

impl Facts {
    /// Forget the values of the graph before the last change. The counts stay.
    pub(crate) fn forget_values(&mut self) {
        self.slots.get_mut().iter_mut().for_each(|s| s.value = None);
        self.adjacency.take();
        self.laplacian.take();
        self.distances.take();
    }

    pub(crate) fn counts(&self) -> Counts {
        self.counts.get()
    }

    /// Whether cliques or independent sets are counted.
    pub(crate) fn counts_sets(&self) -> bool {
        let counts = self.counts.get();
        counts.cliques.count.is_some() || counts.independent.count.is_some()
    }

    /// Put back the counts from before a change that was undone.
    pub(crate) fn restore_counts(&mut self, counts: Counts) {
        self.counts.set(counts);
    }

    /// Number of cliques or of independent sets with `size` vertices, or `None` if there were too
    /// many to keep count. One size of each is counted.
    pub(crate) fn sets<B: Bits>(&self, g: &Graph<B>, size: usize, independent: bool) -> Option<u64> {
        let mut counts = self.counts.get();
        let sets = if independent { &mut counts.independent } else { &mut counts.cliques };
        if sets.size == 0 && size >= 2 {
            let count = count_sets(g, B::first(g.n()), size, independent, MOST_SETS);
            *sets = Sets { size, count: (count <= MOST_SETS).then_some(count as u64) };
        }
        let count = sets.count.filter(|_| sets.size == size);
        self.counts.set(counts);
        count
    }

    /// Update the counts for an edge that is about to be added or has just been removed.
    pub(crate) fn toggled<B: Bits>(&mut self, g_without: &Graph<B>, u: usize, v: usize, added: bool) {
        let counts = self.counts.get_mut();
        counts.cliques.toggled(g_without, u, v, added, false);
        counts.independent.toggled(g_without, u, v, added, true);
        for Length { length, count } in counts.lengths.iter_mut().filter(|l| l.length > 0) {
            let change = closing(g_without, u, v, *length);
            if added { *count += change } else { *count -= change }
        }
        let cycles = &mut counts.cycles;
        if cycles.longest > 0 {
            let change = closing_paths(g_without, u, v, cycles.longest);
            for (count, change) in cycles.count.iter_mut().zip(change) {
                *count += if added { change } else { -change };
            }
        }
    }

    /// Number of cycles with `length` edges, or `None` if keeping count would take too long.
    pub(crate) fn cycles_of_length<B: Bits>(&self, g: &Graph<B>, length: usize) -> Option<u64> {
        if length < 3 || length > g.n() {
            return Some(0);
        }
        let mut counts = self.counts.get();
        if let Some(known) = counts.lengths.iter().find(|l| l.length == length) {
            return Some(known.count);
        }
        let free = counts.lengths.iter_mut().find(|l| l.length == 0)?;
        let degree = (2 * g.m()).div_ceil(g.n()).max(2);
        // The first step has one choice less than the degree, as all others do.
        if (degree as f64 - 1.0).powi((length / 2) as i32) > MOST_PATHS as f64 {
            return None;
        }
        let mut rest = g.clone();
        let mut count = 0;
        for (u, v) in g.edge_list() {
            rest.remove_edge(u, v);
            count += closing(&rest, u, v, length);
        }
        *free = Length { length, count };
        self.counts.set(counts);
        Some(count)
    }

    /// Number of cycles with fewer than `girth` edges, or `None` if keeping count costs more than
    /// looking at the whole graph.
    pub(crate) fn short_cycles<B: Bits>(&self, g: &Graph<B>, girth: usize) -> Option<u64> {
        let longest = girth.checked_sub(1).filter(|l| (3..=LONGEST).contains(l))?;
        if self.counts.get().cycles.longest < longest {
            let degree = 2 * g.m() / g.n().max(1) + 1;
            if degree.pow(longest as u32 - 3) > 64 * g.n() {
                return None;
            }
            let mut cycles = Cycles { longest, count: [0; LONGEST + 1] };
            let mut rest = g.clone();
            // Take the graph apart edge by edge, counting the cycles that each edge breaks.
            for (u, v) in g.edge_list() {
                rest.remove_edge(u, v);
                let broken = closing_paths(&rest, u, v, longest);
                cycles.count.iter_mut().zip(broken).for_each(|(c, b)| *c += b);
            }
            self.counts.set(Counts { cycles, ..self.counts.get() });
        }
        Some(self.counts.get().cycles.count[3..=longest].iter().sum::<i64>() as u64)
    }

    fn work_out<B: Bits>(&self, g: &Graph<B>, name: &str, source: &Source) -> Option<f64> {
        let shared = match source {
            Source::Distances => {
                Some(self.distances.get_or_init(|| distance_stats(g)).and_then(|d| distance_value(d, name)))
            }
            Source::Adjacency => {
                Some(adjacency_value(self.adjacency.get_or_init(|| adjacency_spectrum(g)), name))
            }
            Source::Laplacian => {
                Some(laplacian_value(g, self.laplacian.get_or_init(|| laplacian_spectrum(g)), name))
            }
            _ => None,
        };
        shared.unwrap_or_else(|| source.eval(g, name))
    }

    fn value<B: Bits>(&self, g: &Graph<B>, name: &str) -> Option<f64> {
        let mut slots = self.slots.borrow_mut();
        let i = slots.iter().position(|s| s.name == name).unwrap_or_else(|| {
            slots.push(Slot { name: name.to_string(), source: Source::of(name), value: None });
            slots.len() - 1
        });
        if let Some(value) = slots[i].value {
            return value;
        }
        let value = self.work_out(g, name, &slots[i].source);
        slots[i].value = Some(value);
        value
    }
}

/// A graph whose values come from [`Facts`]. Formulas are typed when they are parsed, so a name is
/// only ever asked for as what it is.
pub(crate) struct Watched<'a, B: Bits> {
    pub graph: &'a Graph<B>,
    pub facts: &'a Facts,
}

impl<B: Bits> Subject for Watched<'_, B> {
    fn kind(&self) -> Kind {
        Kind::Simple
    }
    fn num(&self, name: &str) -> Option<f64> {
        self.facts.value(self.graph, name)
    }
    fn flag(&self, name: &str) -> Option<bool> {
        self.facts.value(self.graph, name).map(|x| x == 1.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::builders::Rng;

    #[test]
    fn counts_of_long_cycles_stay_right_while_edges_change() {
        let mut rng = Rng::new(9);
        let mut g: Graph<u128> = Graph::empty(11);
        let mut facts = Facts::default();
        for _ in 0..200 {
            let (u, v) = (rng.next_usize(11), rng.next_usize(11));
            if u == v || !g.has_edge(u, v) && g.m() >= 19 {
                continue;
            }
            if g.has_edge(u, v) {
                g.remove_edge(u, v);
                facts.toggled(&g, u, v, false);
            } else {
                facts.toggled(&g, u, v, true);
                g.add_edge(u, v);
            }
            for length in [3, 4, 8, 9, 11] {
                let want = crate::props::registry::eval_num(&g, &format!("num_cycles({length})")).map(|x| x as u64);
                assert_eq!(facts.cycles_of_length(&g, length), want, "{length}");
                assert_eq!(Facts::default().cycles_of_length(&g, length), want, "{length}");
            }
            assert_eq!(facts.cycles_of_length(&g, 12), Some(0));
        }
    }

    #[test]
    fn counts_of_sets_stay_right_while_edges_change() {
        let mut rng = Rng::new(8);
        let mut g: Graph<u128> = Graph::empty(12);
        let mut facts = Facts::default();
        for _ in 0..500 {
            let (u, v) = (rng.next_usize(12), rng.next_usize(12));
            if u == v {
                continue;
            }
            if g.has_edge(u, v) {
                g.remove_edge(u, v);
                facts.toggled(&g, u, v, false);
            } else {
                facts.toggled(&g, u, v, true);
                g.add_edge(u, v);
            }
            for (size, independent) in [(4, false), (5, true)] {
                let fresh = Facts::default().sets(&g, size, independent);
                assert_eq!(facts.sets(&g, size, independent), fresh);
                let largest = if independent { crate::props::cliques::independence_number(&g) } else { crate::props::cliques::clique_number(&g) };
                assert_eq!(fresh == Some(0), largest < size);
            }
            assert_eq!(facts.sets(&g, 3, true), None, "another size is not counted");
        }
    }

    #[test]
    fn counts_and_values_stay_right_while_edges_change() {
        let mut rng = Rng::new(5);
        let n = 11;
        let mut g: Graph<u128> = Graph::empty(n);
        let mut facts = Facts::default();
        assert_eq!(facts.short_cycles(&g, 8), Some(0));
        for step in 0..400 {
            let (u, v) = (rng.next_usize(n), rng.next_usize(n));
            if u == v {
                continue;
            }
            // Keep it sparse, or counting from scratch would be refused.
            let added = !g.has_edge(u, v) && g.m() < 18;
            if added {
                facts.toggled(&g, u, v, true);
                g.add_edge(u, v);
            } else if g.remove_edge(u, v) {
                facts.toggled(&g, u, v, false);
            }
            facts.forget_values();
            let fresh = Facts::default();
            assert_eq!(facts.short_cycles(&g, 8), fresh.short_cycles(&g, 8), "step {step}");
            let shortest = g.girth().unwrap_or(usize::MAX);
            for girth in 4..=8 {
                assert_eq!(Facts::default().short_cycles(&g, girth) == Some(0), shortest >= girth);
            }
            for (a, b) in g.edge_list() {
                let mut without = g.clone();
                without.remove_edge(a, b);
                let closes = closing_paths(&without, a, b, 7).iter().sum::<i64>() > 0;
                assert_eq!(on_short_cycle(&g, a, b, 7), closes);
            }
            for name in ["diameter", "wiener_index", "spectral_radius", "energy", "algebraic_connectivity", "triangles"] {
                let want = crate::props::registry::eval_num(&g, name);
                assert_eq!(Watched { graph: &g, facts: &facts }.num(name), want, "{name}");
                assert_eq!(Watched { graph: &g, facts: &facts }.num(name), want, "{name}, from memory");
            }
        }
    }
}
