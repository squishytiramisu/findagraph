//! The search: simulated annealing whose weights grow on requirements that stay violated.
//!
//! Four ideas keep a step cheap, and none of them changes what the search may accept:
//!
//! - **Decide first, then measure.** The random number that decides whether a worse graph is
//!   accepted is drawn before the graph is measured. That gives the highest energy that would pass.
//!   Requirements are checked from quick to slow, and the first ones that exceed the limit settle
//!   the step, so most rejected graphs never reach the slow ones.
//! - **Remember.** At low temperature the search keeps proposing the same neighbors of the same
//!   graph. A hash of the edge set, updated in constant time, finds penalties worked out before.
//! - **Update.** [`Facts`] keeps counts of short cycles current and shares values between
//!   requirements.
//! - **Aim.** If short cycles are forbidden, half of the moves take an edge that lies on one.

use crate::search::constraints::Constraint;
use crate::graph::bits::Bits;
use crate::graph::builders::Rng;
use crate::search::facts::{on_short_cycle, Facts};
use crate::graph::Graph;
use crate::search::layers::{LayerMove, Layers};
use crate::search::lifts;
use std::sync::atomic::{AtomicBool, Ordering};

/// What the search may change in one step.
#[derive(Clone, Debug)]
pub enum Moves<B: Bits> {
    /// Replace two edges by two others so that every degree stays the same. With `side`, one end of
    /// every edge lies in that set, and stays there.
    Switch { side: Option<B> },
    /// Add, remove or redirect an edge, within these bounds.
    Edges { size: (usize, usize), max_degree: usize, side: Option<B> },
    /// Add or remove all copies of an edge under a symmetry.
    Orbits { orbits: Vec<Vec<(usize, usize)>>, size: (usize, usize) },
    /// Change one of this many planar graphs whose union is the graph. A run starts from random
    /// ones instead of the graph that it is given.
    Layers(usize),
    /// Exchange ends of edges, together with all their copies under a rotation, so that every vertex
    /// keeps this degree. See [`lifts`]. A run starts from a random graph of this kind.
    Lift { cycle: usize, degree: usize },
}

impl<B: Bits> Moves<B> {
    /// Any change of an edge.
    pub fn anything(n: usize) -> Self {
        Moves::Edges { size: (0, n * n.saturating_sub(1) / 2), max_degree: n, side: None }
    }
}

/// Outcome of [`Annealer::run`].
#[derive(Clone, Debug)]
pub struct Run<B: Bits> {
    /// Whether `graph` satisfies every constraint.
    pub found: bool,
    /// The best graph of the run.
    pub graph: Graph<B>,
    /// Sum of its penalties.
    pub penalty: f64,
    pub steps: usize,
    /// Planar graphs whose union is `graph`, if it was found with [`Moves::Layers`].
    pub layers: Vec<Vec<(usize, usize)>>,
}

/// Penalties of recently seen graphs, by the hash of the edge set. An unknown penalty is NaN.
struct Memory {
    keys: Vec<u64>,
    penalties: Vec<f64>,
}

const REMEMBERED: usize = 1 << 12;

/// Hash of one edge. Hashes of edges are combined with `^`, so that adding and removing one edge is
/// a single operation.
fn edge_hash(u: usize, v: usize) -> u64 {
    let mut x = ((u.min(v) as u64) << 32 | u.max(v) as u64).wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

impl Memory {
    fn new(constraints: usize) -> Self {
        Memory { keys: vec![0; REMEMBERED], penalties: vec![0.0; REMEMBERED * constraints] }
    }

    /// The penalties of the graph with this hash, for reading and filling in.
    fn of(&mut self, hash: u64, constraints: usize) -> &mut [f64] {
        // 0 marks a free place.
        let key = hash | 1 << 63;
        let place = hash as usize % REMEMBERED;
        let slot = &mut self.penalties[place * constraints..][..constraints];
        if self.keys[place] != key {
            self.keys[place] = key;
            slot.fill(f64::NAN);
        }
        slot
    }
}

/// A search for one set of constraints in one space of moves. Repeated runs share what they learn
/// about graphs.
pub struct Annealer<'a, B: Bits> {
    constraints: &'a [&'a dyn Constraint<B>],
    moves: Moves<B>,
    /// Constraints from quick to slow, without the costly ones, which come last.
    quick: Vec<usize>,
    costly: Vec<usize>,
    /// Cycles shorter than this are forbidden.
    girth: usize,
    memory: Option<Memory>,
    /// Whether the last run counted cliques or independent sets. The penalty of a graph can then
    /// differ from the one in another run, because sets are only counted up to a limit otherwise.
    counted: bool,
    stop: Option<&'a AtomicBool>,
    scratch: Vec<f64>,
}

/// The graph of a run with everything that is kept up to date with it.
struct State<B: Bits> {
    g: Graph<B>,
    facts: Facts,
    hash: u64,
    edges: Vec<(usize, usize)>,
    /// Orbits that are in the graph and orbits that are not.
    on: Vec<usize>,
    off: Vec<usize>,
    layers: Option<Layers>,
}

impl<B: Bits> State<B> {
    fn set(&mut self, (u, v): (usize, usize), present: bool) {
        if present {
            self.facts.toggled(&self.g, u, v, true);
            self.g.add_edge(u, v);
        } else {
            self.g.remove_edge(u, v);
            self.facts.toggled(&self.g, u, v, false);
        }
        self.hash ^= edge_hash(u, v);
    }
}

/// What to do to the lists of a [`State`] when a move is accepted.
enum Lists {
    /// Edge `i` is now this one.
    Replace(usize, (usize, usize)),
    Replace2(usize, (usize, usize), usize, (usize, usize)),
    Push((usize, usize)),
    Remove(usize),
    /// Positions in `on` and `off` of orbits that change places.
    Orbits(Option<usize>, Option<usize>),
    Layers(LayerMove),
    Lift(lifts::Exchange),
}

const REWEIGHT_EVERY: usize = 200;
const LARGEST_WEIGHT: f64 = 50.0;
const HOTTEST: f64 = 2.0;
const COLDEST: f64 = 0.02;
/// Steps from hottest to coldest, unless the run is shorter or much longer.
const COOLING: usize = 2_000;
/// Steps between looks at whether to stop.
const STOP_EVERY: usize = 1 << 10;
/// Edges looked at to find one on a forbidden cycle.
const LOOKS: usize = 48;

impl<'a, B: Bits> Annealer<'a, B> {
    pub fn new(constraints: &'a [&'a dyn Constraint<B>], moves: Moves<B>) -> Self {
        let mut quick: Vec<usize> = (0..constraints.len()).filter(|&i| !constraints[i].costly()).collect();
        quick.sort_by_key(|&i| constraints[i].effort());
        let costly: Vec<usize> = (0..constraints.len()).filter(|&i| constraints[i].costly()).collect();
        let slow = !costly.is_empty() || quick.iter().any(|&i| constraints[i].effort() >= 2);
        Annealer {
            constraints,
            moves,
            quick,
            costly,
            girth: constraints.iter().map(|c| c.least_girth()).max().unwrap_or(0),
            // Looking a graph up takes longer than counting its degrees.
            memory: slow.then(|| Memory::new(constraints.len())),
            counted: false,
            stop: None,
            scratch: vec![f64::NAN; constraints.len()],
        }
    }

    /// End runs early once this is set.
    pub fn stop_when(mut self, stop: Option<&'a AtomicBool>) -> Self {
        self.stop = stop;
        self
    }

    pub(crate) fn moves(&self) -> &Moves<B> {
        &self.moves
    }

    /// Fill `out` with the penalties of the graph and return their sum and weighted sum, or `None`
    /// once the weighted sum is above `limit`. Costly constraints are only measured if all others
    /// hold. Otherwise they keep the value in `last`, or count as violated if that is 0.
    fn measure(&mut self, s: &State<B>, last: &[f64], weights: &[f64], limit: f64, out: &mut [f64]) -> Option<(f64, f64)> {
        let known = match &mut self.memory {
            Some(memory) => memory.of(s.hash, self.constraints.len()),
            None => {
                self.scratch.fill(f64::NAN);
                &mut self.scratch
            }
        };
        let mut penalty = |i: usize| {
            if known[i].is_nan() {
                known[i] = self.constraints[i].penalty_from(&s.g, &s.facts);
            }
            known[i]
        };
        let (mut sum, mut energy) = (0.0, 0.0);
        for &i in &self.quick {
            out[i] = penalty(i);
            sum += out[i];
            energy += out[i] * weights[i];
            if energy > limit {
                return None;
            }
        }
        let others_hold = sum == 0.0;
        for &i in &self.costly {
            out[i] = match last[i] {
                _ if others_hold => penalty(i),
                0.0 => 1.0,
                held => held,
            };
            sum += out[i];
            energy += out[i] * weights[i];
            if energy > limit {
                return None;
            }
        }
        Some((sum, energy))
    }

    /// An edge to change: half of the time one on a forbidden cycle, if there is any.
    fn pick_edge(&self, s: &State<B>, rng: &mut Rng) -> usize {
        let m = s.edges.len();
        let start = rng.next_usize(m);
        let few = self.girth > 3 && s.facts.short_cycles(&s.g, self.girth).is_some_and(|c| c > 0);
        if few && rng.next_u64() & 1 == 0 {
            for i in (start..m).chain(0..start).take(LOOKS) {
                let (u, v) = s.edges[i];
                if on_short_cycle(&s.g, u, v, self.girth - 1) {
                    return i;
                }
            }
        }
        start
    }

    /// Choose a move, and list its changes in the order in which to make them.
    fn propose(&self, s: &State<B>, rng: &mut Rng, changes: &mut Vec<((usize, usize), bool)>) -> Option<Lists> {
        changes.clear();
        let (n, m) = (s.g.n(), s.edges.len());
        match &self.moves {
            Moves::Switch { side } => {
                if m < 2 {
                    return None;
                }
                let i = self.pick_edge(s, rng);
                let mut j = rng.next_usize(m - 1);
                if j >= i {
                    j += 1;
                }
                let ((u, v), (mut x, mut y)) = (s.edges[i], s.edges[j]);
                let flip = match side {
                    Some(side) => side.has(u) != side.has(x),
                    None => rng.next_u64() & 1 == 1,
                };
                if flip {
                    (x, y) = (y, x);
                }
                if u == x || u == y || v == x || v == y || s.g.has_edge(u, y) || s.g.has_edge(x, v) {
                    return None;
                }
                changes.extend([((u, v), false), ((x, y), false), ((u, y), true), ((x, v), true)]);
                Some(Lists::Replace2(i, (u, y), j, (x, v)))
            }
            Moves::Edges { size, max_degree, side } => {
                if n < 2 {
                    return None;
                }
                let fits = |a: usize, b: usize| {
                    a != b && !s.g.has_edge(a, b) && side.is_none_or(|side| side.has(a) != side.has(b))
                };
                let roll = rng.next_usize(10);
                let (can_add, can_remove) = (m < size.1, m > size.0);
                if (4..7).contains(&roll) && can_add {
                    let (a, b) = (rng.next_usize(n), rng.next_usize(n));
                    if !fits(a, b) || s.g.degree(a) >= *max_degree || s.g.degree(b) >= *max_degree {
                        return None;
                    }
                    changes.push(((a, b), true));
                    Some(Lists::Push((a, b)))
                } else if roll >= 7 && can_remove {
                    let i = self.pick_edge(s, rng);
                    changes.push((s.edges[i], false));
                    Some(Lists::Remove(i))
                } else if m > 0 {
                    let i = self.pick_edge(s, rng);
                    let (u, v) = s.edges[i];
                    let keep = if rng.next_u64() & 1 == 0 { u } else { v };
                    let to = rng.next_usize(n);
                    if !fits(keep, to) || s.g.degree(to) >= *max_degree {
                        return None;
                    }
                    changes.extend([((u, v), false), ((keep, to), true)]);
                    Some(Lists::Replace(i, (keep, to)))
                } else {
                    None
                }
            }
            Moves::Orbits { orbits, size } => {
                let roll = rng.next_usize(3);
                let out = (roll != 0 && !s.on.is_empty()).then(|| rng.next_usize(s.on.len()));
                let into = (roll != 1 && !s.off.is_empty()).then(|| rng.next_usize(s.off.len()));
                let removed = out.map_or(0, |i| orbits[s.on[i]].len());
                let added = into.map_or(0, |i| orbits[s.off[i]].len());
                let m = s.g.m() + added - removed;
                if added + removed == 0 || m < size.0 && removed > added || m > size.1 && added > removed {
                    return None;
                }
                if let Some(i) = out {
                    changes.extend(orbits[s.on[i]].iter().map(|&e| (e, false)));
                }
                if let Some(i) = into {
                    changes.extend(orbits[s.off[i]].iter().map(|&e| (e, true)));
                }
                Some(Lists::Orbits(out, into))
            }
            Moves::Lift { cycle, .. } => lifts::propose(&s.g, *cycle, &s.edges, rng, changes).map(Lists::Lift),
            Moves::Layers(_) => s.layers.as_ref()?.propose(rng, changes).map(Lists::Layers),
        }
    }

    /// Search from `initial` for up to `steps` steps. Stops at the first graph that satisfies every
    /// constraint.
    pub fn run(&mut self, mut initial: Graph<B>, steps: usize, seed: u64) -> Run<B> {
        let k = self.constraints.len();
        let mut rng = Rng::new(seed);
        let mut layers = None;
        if let Moves::Layers(count) = self.moves {
            layers = Layers::random(initial.n(), count, &mut rng);
            if let Some(layers) = &layers {
                initial = layers.graph();
            }
        }
        let mut orbits = Vec::new();
        if let Moves::Lift { cycle, degree } = self.moves {
            orbits = lifts::random(initial.n(), cycle, degree, &mut rng).unwrap_or_default();
            initial = lifts::graph(initial.n(), cycle, &orbits);
        }
        if let Some(memory) = self.memory.as_mut().filter(|_| self.counted) {
            memory.keys.fill(0);
        }
        let mut weights = vec![1.0; k];
        let (mut current, mut next) = (vec![0.0; k], vec![0.0; k]);
        let edges = match self.moves {
            Moves::Orbits { .. } | Moves::Layers(_) => Vec::new(),
            Moves::Lift { .. } => orbits,
            _ => initial.edge_list(),
        };
        let (mut on, mut off) = (Vec::new(), Vec::new());
        let mut hash = 0;
        if let Moves::Orbits { orbits, .. } = &self.moves {
            (on, off) = (0..orbits.len()).partition(|&i| orbits[i].first().is_some_and(|&(u, v)| initial.has_edge(u, v)));
        }
        if self.memory.is_some() {
            hash = initial.edge_list().iter().fold(0, |h, &(u, v)| h ^ edge_hash(u, v));
        }
        let mut s = State { g: initial, facts: Facts::default(), hash, edges, on, off, layers };
        let holds = |g: &Graph<B>| self.constraints.iter().all(|c| c.verify(g).satisfied);

        let (mut sum, mut energy) = self
            .measure(&s, &vec![0.0; k], &weights, f64::INFINITY, &mut current)
            .expect("no energy is above infinity");
        self.counted = s.facts.counts_sets();
        let parts = |layers: &Option<Layers>| layers.as_ref().map_or_else(Vec::new, Layers::parts);
        if sum == 0.0 && holds(&s.g) {
            return Run { found: true, layers: parts(&s.layers), graph: s.g, penalty: 0.0, steps: 0 };
        }

        let period = if steps < COOLING { steps.max(1) } else { COOLING.max(steps / 8) };
        let cooling = (COLDEST / HOTTEST).powf(1.0 / period as f64);
        let mut temperature = HOTTEST;
        let mut best = sum;
        // Changes since the best graph, which is cheaper than a copy of every improvement.
        let mut since_best: Vec<(usize, usize)> = Vec::new();
        let mut changes = Vec::new();

        let mut done = steps;
        for step in 0..steps {
            if step % STOP_EVERY == 0 && self.stop.is_some_and(|stop| stop.load(Ordering::Relaxed)) {
                done = step;
                break;
            }
            // Weights balance requirements against each other. A single one would only freeze the search.
            if k > 1 && step > 0 && step % REWEIGHT_EVERY == 0 {
                for (w, &p) in weights.iter_mut().zip(&current) {
                    *w = if p > 0.0 { (*w * 1.15).min(LARGEST_WEIGHT) } else { 1.0 + (*w - 1.0) * 0.9 };
                }
                energy = weights.iter().zip(&current).map(|(w, p)| w * p).sum();
            }
            if step % period == 0 {
                temperature = HOTTEST;
            }
            temperature *= cooling;

            let Some(lists) = self.propose(&s, &mut rng, &mut changes) else { continue };
            if let (Lists::Layers(change), Some(layers), true) = (&lists, &mut s.layers, changes.is_empty()) {
                // The layers change, and the graph does not.
                layers.apply(*change);
                continue;
            }
            let (hash, counts) = (s.hash, s.facts.counts());
            for &(edge, present) in &changes {
                s.set(edge, present);
            }
            s.facts.forget_values();

            // Accepted with probability exp(-increase / temperature).
            let limit = energy - temperature * rng.next_f64().max(f64::MIN_POSITIVE).ln();
            let measured = self.measure(&s, &current, &weights, limit, &mut next);
            let Some((next_sum, next_energy)) = measured else {
                for &((u, v), present) in changes.iter().rev() {
                    if present { s.g.remove_edge(u, v) } else { s.g.add_edge(u, v) };
                }
                s.hash = hash;
                s.facts.restore_counts(counts);
                continue;
            };
            if next_sum == 0.0 && holds(&s.g) {
                if let (Lists::Layers(change), Some(layers)) = (&lists, &mut s.layers) {
                    layers.apply(*change);
                }
                return Run { found: true, layers: parts(&s.layers), graph: s.g, penalty: 0.0, steps: step + 1 };
            }
            match lists {
                Lists::Replace(i, e) => s.edges[i] = e,
                Lists::Replace2(i, e, j, f) => (s.edges[i], s.edges[j]) = (e, f),
                Lists::Push(e) => s.edges.push(e),
                Lists::Remove(i) => {
                    s.edges.swap_remove(i);
                }
                Lists::Orbits(out, into) => {
                    let out = out.map(|i| s.on.swap_remove(i));
                    let into = into.map(|i| s.off.swap_remove(i));
                    s.on.extend(into);
                    s.off.extend(out);
                }
                Lists::Lift(exchange) => lifts::apply(&mut s.edges, exchange),
                Lists::Layers(change) => s.layers.as_mut().expect("the move came from there").apply(change),
            }
            std::mem::swap(&mut current, &mut next);
            (sum, energy) = (next_sum, next_energy);
            if sum < best {
                best = sum;
                since_best.clear();
            } else {
                since_best.extend(changes.iter().map(|c| c.0));
            }
        }
        for (u, v) in since_best.into_iter().rev() {
            if !s.g.remove_edge(u, v) {
                s.g.add_edge(u, v);
            }
        }
        Run { found: false, graph: s.g, penalty: best, steps: done, layers: Vec::new() }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::search::constraints::{ConnectedConstraint, MaxDiameterConstraint, MinGirthConstraint, RegularConstraint};
    use crate::graph::builders::{random_graph_with_edges, regular_bipartite, regular_circulant};

    #[test]
    fn the_reported_graph_has_the_reported_penalty() {
        // Out of reach, so every run ends with its best graph: a cubic graph with girth 6 and
        // diameter 2 does not exist on 16 vertices.
        let (a, b, c) = (RegularConstraint(3), MinGirthConstraint(6), MaxDiameterConstraint(2));
        let constraints: [&dyn Constraint<u128>; 3] = [&a, &b, &c];
        let mut annealer = Annealer::new(&constraints, Moves::anything(16));
        for seed in 0..12 {
            let start = random_graph_with_edges(16, 24, &mut Rng::new(seed));
            let run = annealer.run(start, 700, seed);
            assert!(!run.found);
            let sum: f64 = constraints.iter().map(|c| c.penalty_from(&run.graph, &Facts::default())).sum();
            assert!((sum - run.penalty).abs() < 1e-9, "{sum} {}", run.penalty);
        }
    }

    #[test]
    fn moves_keep_what_they_promise() {
        let impossible = MinGirthConstraint(20);
        let constraints: [&dyn Constraint<u128>; 1] = [&impossible];
        let side = u128::first(8);
        let across = |g: &Graph<u128>| g.edge_list().iter().all(|&(u, v)| side.has(u) != side.has(v));

        let start = regular_circulant(16, 4).unwrap();
        let g = Annealer::new(&constraints, Moves::Switch { side: None }).run(start, 500, 1).graph;
        assert!(g.degrees().iter().all(|&d| d == 4));

        let start = regular_bipartite(16, 3).unwrap();
        let g = Annealer::new(&constraints, Moves::Switch { side: Some(side) }).run(start.clone(), 500, 2).graph;
        assert!(g.degrees().iter().all(|&d| d == 3) && across(&g));

        let moves = Moves::Edges { size: (20, 26), max_degree: 4, side: Some(side) };
        let g = Annealer::new(&constraints, moves).run(start, 500, 3).graph;
        assert!((20..=26).contains(&g.m()) && g.degrees().iter().all(|&d| d <= 4) && across(&g));
    }

    #[test]
    fn a_solution_is_returned_at_once() {
        let constraints: [&dyn Constraint<u128>; 1] = [&ConnectedConstraint];
        let run = Annealer::new(&constraints, Moves::anything(9)).run(regular_circulant(9, 2).unwrap(), 100, 1);
        assert!(run.found && run.steps == 0);
    }
}
