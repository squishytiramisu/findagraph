//! Answers a query: finds a graph, or proves that there is none.
//!
//! Proving and searching take turns, each with more time than before, so that a query is answered
//! soon after the easier of the two would answer it alone:
//!
//! 1. A few steps from an ordinary start. Many queries are met right away.
//! 2. What the theorems imply without trying values ([`theory::bounds`](crate::proof::theory::bounds)). It
//!    finds almost every contradiction, and otherwise says what all matching graphs have in common.
//!    That chooses the space to search: if the theorems fix the degree, only regular graphs are
//!    visited, whether or not the query says "regular".
//! 3. Searches in several spaces in turn, with growing budgets. Beside the ordinary space there are
//!    graphs with a rotational symmetry, and one space per possible degree if the graph must be
//!    regular. Extreme graphs are often symmetric, and symmetric graphs are few.
//! 4. After [`STEPS_BEFORE_PROOF`] steps without success, the full attempt at a proof.

use crate::search::constraints::{
    BipartiteConstraint, ConnectedConstraint, Constraint, MaxDegreeConstraint, MaxDiameterConstraint,
    MinDegreeConstraint, MinGirthConstraint, RegularConstraint,
};
use crate::search::anneal::{Annealer, Moves, Run};
use crate::graph::bits::Bits;
use crate::graph::builders::{
    random_graph_with_edges, random_regular_start, regular_bipartite, regular_circulant, seed_for_spec, Rng,
};
use crate::graph::Graph;
use crate::search::pieces::Pieces;
use crate::proof::propagator::{check_direct_rules, check_feasibility_with, requirements};
use crate::query::spec::{SearchResult, Spec};
use crate::proof::theory::{bounds, compare_property, requirement, Bounds, Requirement};
use crate::query::formula::CmpOp;
use std::sync::atomic::{AtomicBool, Ordering};

/// What to look for.
pub struct Query<'a, B: Bits> {
    /// What the graph must satisfy.
    pub constraints: &'a [Box<dyn Constraint<B>>],
    /// The same as a specification and formulas, as far as they can express it. A degree or a degree
    /// sequence in `spec` is a requirement even if no constraint says so.
    pub spec: &'a Spec,
    pub formulas: &'a [Requirement],
    pub steps: usize,
    pub seed: u64,
    /// End the search once this is set, as another one does when it has the answer.
    pub stop: Option<&'a AtomicBool>,
}

/// Outcome of [`find`].
pub enum Answer<B: Bits> {
    /// With a bound on the thickness, `layers` are that many planar graphs whose union is the graph.
    Found { graph: Graph<B>, layers: Vec<Vec<(usize, usize)>>, steps: usize, runs: usize },
    /// There is no such graph; always [`SearchResult::Unsat`].
    Impossible(SearchResult),
    /// The best graph that was seen, with the sum of its penalties.
    NotFound { graph: Graph<B>, penalty: f64, steps: usize, runs: usize },
}

/// Steps of the first search, before any theorem is used.
const FIRST_STEPS: usize = 24;
/// Steps of the first search in each space.
const FIRST_ROUND: usize = 250;
/// Steps before the full attempt at a proof, which takes about as long as this many.
const STEPS_BEFORE_PROOF: usize = 3_000;
/// Largest number of vertices for which symmetric graphs are searched.
const MAX_SYMMETRIC: usize = 256;
/// Number of different degrees that are tried if the graph must be regular.
const DEGREES: usize = 6;
/// Cycles with more edges than this take long to count in dense graphs.
const LONG_CYCLE: usize = 8;
/// Steps with pieces that take about as long as one step of the other searches, which have to count
/// long cycles.
const PIECE_STEPS: usize = 32;
/// Longest cycles that are ruled out because the theorems do. Beyond that, counting takes too long.
const MAX_IMPLIED_GIRTH: f64 = 8.0;

/// A family of graphs to search.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Space {
    /// Everything within the bounds.
    Ordinary,
    /// Graphs with the degrees of the specification, or regular of this degree.
    Degrees(Option<usize>),
    /// Graphs that look the same after moving every vertex one step along its cycle. All cycles have
    /// this length, and `fixed` further vertices stay in place.
    Symmetric { cycle: usize, fixed: usize },
    /// Unions of this many planar graphs.
    Layers(usize),
    /// Regular graphs with the symmetry of [`Space::Symmetric`], without fixed vertices.
    Lift { cycle: usize, degree: usize },
    /// Graphs made of small pieces, see [`crate::search::pieces`].
    Pieces,
}

/// What a search in one space needs, from the bounds that hold for it.
struct Guide<B: Bits> {
    size: (usize, usize),
    degree: (usize, usize),
    side: Option<B>,
    implied: Vec<Box<dyn Constraint<B>>>,
}

fn whole(x: f64, most: usize) -> usize {
    if x >= most as f64 { most } else { x.max(0.0) as usize }
}

impl<B: Bits> Guide<B> {
    /// `own` are the names of the constraints of the query, which are not needed twice.
    fn new(n: usize, bounds: &Bounds, own: &[&str]) -> Self {
        let missing = |name: &str| !own.contains(&name);
        let range = |name: &str, most: usize| {
            let (lo, hi) = bounds.of(name);
            (whole(lo.ceil(), most), whole(hi.floor(), most))
        };
        let degree = (range("min_degree", n).0, range("max_degree", n).1);
        let mut implied: Vec<Box<dyn Constraint<B>>> = Vec::new();
        if degree.0 == degree.1 {
            implied.push(Box::new(RegularConstraint(degree.0)));
        } else {
            if degree.1 + 1 < n && missing("max_degree") {
                implied.push(Box::new(MaxDegreeConstraint(degree.1)));
            }
            if degree.0 > 0 && missing("min_degree") {
                implied.push(Box::new(MinDegreeConstraint(degree.0)));
            }
        }
        let bipartite = bounds.holds("is_bipartite");
        if bipartite && missing("bipartite") {
            implied.push(Box::new(BipartiteConstraint));
        }
        if bounds.holds("is_connected") && missing("connected") {
            implied.push(Box::new(ConnectedConstraint));
        }
        // The diameter alone does not tell whether one pair is too far apart or many are.
        let diameter = bounds.of("diameter").1;
        let new = missing("exact_diameter") && missing("max_diameter");
        if new && bounds.holds("is_connected") && diameter < (n / 2) as f64 {
            implied.push(Box::new(MaxDiameterConstraint(diameter as usize)));
        }
        // A forest has infinite girth, but it is the number of edges that makes it one.
        let girth = bounds.of("girth").0;
        let known = bipartite || !missing("triangle_free");
        if girth > 3.0 && girth.is_finite() && !(known && girth <= 4.0) && missing("min_girth") {
            implied.push(Box::new(MinGirthConstraint(girth.min(MAX_IMPLIED_GIRTH) as usize)));
        }
        Guide {
            size: range("size", n * n.saturating_sub(1) / 2),
            degree,
            side: bipartite.then(|| B::first(n / 2)),
            implied,
        }
    }

    /// The specification of an ordinary start with `m` edges.
    fn start(&self, n: usize, m: usize) -> Spec {
        Spec { n, m: Some(m), max_degree: Some(self.degree.1), bipartite: self.side.is_some(), ..Spec::default() }
    }
}

/// The orbits of vertex pairs under the rotation of [`Space::Symmetric`].
fn orbits(n: usize, cycle: usize, fixed: usize) -> Vec<Vec<(usize, usize)>> {
    let blocks = (n - fixed) / cycle;
    let at = |block: usize, i: usize| block * cycle + i % cycle;
    let mut out = Vec::new();
    for a in 0..blocks {
        for step in 1..=cycle / 2 {
            let copies = if 2 * step == cycle { step } else { cycle };
            out.push((0..copies).map(|i| (at(a, i), at(a, i + step))).collect());
        }
        for b in a + 1..blocks {
            for step in 0..cycle {
                out.push((0..cycle).map(|i| (at(a, i), at(b, i + step))).collect());
            }
        }
        for v in n - fixed..n {
            out.push((0..cycle).map(|i| (at(a, i), v)).collect());
        }
    }
    for u in n - fixed..n {
        out.extend((u + 1..n).map(|v| vec![(u, v)]));
    }
    out
}

/// Symmetries to try, those with the fewest graphs first.
fn symmetries(n: usize) -> Vec<Space> {
    if n > MAX_SYMMETRIC {
        return Vec::new();
    }
    let mut out = Vec::new();
    for blocks in 1..=6 {
        for fixed in 0..=1.min(n) {
            if (n - fixed).is_multiple_of(blocks) && (n - fixed) / blocks >= 3 && (fixed == 0 || blocks <= 3) {
                out.push(Space::Symmetric { cycle: (n - fixed) / blocks, fixed });
            }
        }
    }
    out
}

/// A search in one space that can be continued.
struct Arm<'a, B: Bits> {
    space: Space,
    guide: &'a Guide<B>,
    annealer: Annealer<'a, B>,
    constraints: &'a [&'a dyn Constraint<B>],
    stop: Option<&'a AtomicBool>,
    /// For [`Space::Pieces`].
    pieces: Option<Pieces>,
    runs: u64,
}

impl<'a, B: Bits> Arm<'a, B> {
    fn new(spec: &Spec, space: Space, guide: &'a Guide<B>, constraints: &'a [&'a dyn Constraint<B>], stop: Option<&'a AtomicBool>) -> Self {
        let n = spec.n;
        let mut pieces = None;
        let moves = match space {
            Space::Pieces => {
                pieces = Pieces::new(n, &spec.no_cycles, guide.degree.1 == 3);
                Moves::anything(n)
            }
            Space::Ordinary => Moves::Edges { size: guide.size, max_degree: guide.degree.1, side: guide.side },
            Space::Degrees(_) => Moves::Switch { side: guide.side },
            Space::Symmetric { cycle, fixed } => {
                Moves::Orbits { orbits: orbits(n, cycle, fixed), size: guide.size }
            }
            Space::Layers(count) => Moves::Layers(count),
            Space::Lift { cycle, degree } => Moves::Lift { cycle, degree },
        };
        let annealer = Annealer::new(constraints, moves).stop_when(stop);
        Arm { space, guide, annealer, constraints, stop, pieces, runs: 0 }
    }

    /// The graph to start the next run from.
    fn start(&self, spec: &Spec, rng: &mut Rng) -> Option<Graph<B>> {
        let n = spec.n;
        let usual = usual_size(n);
        match self.space {
            Space::Ordinary => {
                let (lo, hi) = self.guide.size;
                let hi = hi.min(n * self.guide.degree.1 / 2).max(lo);
                // The usual size first, then others, in case that it is a bad guess.
                let m = match self.runs {
                    0 => usual,
                    _ => lo + rng.next_usize(hi.min(lo.max(usual) * 2).saturating_sub(lo) + 1),
                };
                let g = seed_for_spec(&self.guide.start(n, m.clamp(lo, hi)), rng);
                g.or_else(|| Some(random_graph_with_edges(n, m.clamp(lo, hi), rng)))
            }
            Space::Degrees(Some(k)) => match self.guide.side {
                Some(_) => regular_bipartite(n, k),
                None if self.runs == 0 => regular_circulant(n, k),
                None => random_regular_start(n, k, rng),
            },
            Space::Degrees(None) => seed_for_spec(spec, rng),
            // The search makes its own.
            Space::Layers(_) | Space::Lift { .. } | Space::Pieces => Some(Graph::empty(n)),
            Space::Symmetric { .. } => {
                let Moves::Orbits { orbits, size } = self.annealer.moves() else { return None };
                let most = size.1.min(3 * usual).max(size.0);
                let m = size.0 + rng.next_usize(most - size.0 + 1);
                let mut g = Graph::empty(n);
                for _ in 0..orbits.len() {
                    let orbit = &orbits[rng.next_usize(orbits.len())];
                    if g.m() + orbit.len() <= m {
                        orbit.iter().for_each(|&(u, v)| {
                            g.add_edge(u, v);
                        });
                    }
                }
                Some(g)
            }
        }
    }

    fn run(&mut self, spec: &Spec, steps: usize, seed: u64) -> Option<Run<B>> {
        let seed = seed ^ (self.runs + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let mut rng = Rng::new(seed);
        let start = self.start(spec, &mut rng)?;
        self.runs += 1;
        if self.space == Space::Pieces {
            let stopped = || self.stop.is_some_and(|stop| stop.load(Ordering::Relaxed));
            let holds = |g: &Graph<B>| self.constraints.iter().all(|c| c.verify(g).satisfied);
            let (found, steps) = self.pieces.as_ref()?.search(steps * PIECE_STEPS, &mut rng, stopped, holds);
            let steps = steps.div_ceil(PIECE_STEPS);
            let penalty = if found.is_some() { 0.0 } else { f64::INFINITY };
            let (found, graph) = (found.is_some(), found.unwrap_or(start));
            return Some(Run { found, graph, penalty, steps, layers: Vec::new() });
        }
        Some(self.annealer.run(start, steps, rng.next_u64()))
    }
}

/// Edges of a start when nothing is known: an average degree of 3.
fn usual_size(n: usize) -> usize {
    (n * 3 / 2).min(n * n.saturating_sub(1) / 2)
}

/// Up to [`DEGREES`] degrees that a regular graph could have, spread over the range.
fn possible_degrees(n: usize, all: &Bounds) -> Vec<(usize, Bounds)> {
    let (lo, hi) = (whole(all.of("min_degree").0, n), whole(all.of("max_degree").1, n));
    let candidates: Vec<usize> = (lo..=hi).filter(|k| (k * n).is_multiple_of(2) && *k < n).collect();
    let count = candidates.len().min(DEGREES);
    let mut out = Vec::new();
    for i in 0..count {
        let k = candidates[i * (candidates.len() - 1) / (count - 1).max(1)];
        let fixed = requirement(compare_property("max_degree", CmpOp::Eq, k as f64));
        out.extend(all.with(n, &fixed).map(|b| (k, b)));
    }
    out
}

/// Keeps count, and the best graph.
struct Tally<B: Bits> {
    steps: usize,
    runs: usize,
    best: Option<(f64, Graph<B>)>,
}

impl<B: Bits> Tally<B> {
    /// Add a run. Returns the answer if it found a graph.
    fn add(&mut self, run: Run<B>) -> Option<Answer<B>> {
        self.steps += run.steps;
        self.runs += 1;
        if run.found {
            return Some(Answer::Found { graph: run.graph, layers: run.layers, steps: self.steps, runs: self.runs });
        }
        if self.best.as_ref().is_none_or(|(penalty, _)| run.penalty < *penalty) {
            self.best = Some((run.penalty, run.graph));
        }
        None
    }
}

/// Find a graph that satisfies the query, or prove that there is none.
///
/// The number of vertices must not exceed `B::CAPACITY`. The same query and seed give the same answer.
pub fn find<B: Bits>(query: &Query<B>) -> Answer<B> {
    let (spec, n) = (query.spec, query.spec.n);
    if let Some(unsat) = check_direct_rules(spec) {
        return Answer::Impossible(unsat);
    }
    let mut tally = Tally { steps: 0, runs: 0, best: None };

    // Below 3 vertices there is nothing to search, because every graph is planar.
    let layers = spec.max_thickness.filter(|t| n >= 3 && *t >= 1);

    // 1. The usual start.
    let mut rng = Rng::new(query.seed);
    let own: Vec<&dyn Constraint<B>> = query.constraints.iter().map(|c| c.as_ref()).collect();
    let keeps_degrees = spec.regular.is_some() || spec.degree_seq.is_some();
    let start = if layers.is_some() || spec.rotation.is_some() {
        None
    } else if keeps_degrees {
        seed_for_spec(spec, &mut rng)
    } else {
        Some(random_graph_with_edges(n, spec.m.unwrap_or_else(|| usual_size(n)), &mut rng))
    };
    if let Some(start) = start {
        let moves = if keeps_degrees {
            Moves::Switch { side: None }
        } else {
            let m = spec.m.map(|m| (m, m));
            let Moves::Edges { size, max_degree, side } = Moves::<B>::anything(n) else { unreachable!() };
            Moves::Edges { size: m.unwrap_or(size), max_degree, side }
        };
        let run = Annealer::new(&own, moves).run(start, FIRST_STEPS.min(query.steps), rng.next_u64());
        if let Some(answer) = tally.add(run) {
            return answer;
        }
    }

    // 2. What the theorems imply.
    let requirements = requirements(spec, query.formulas);
    let prove = || check_feasibility_with(spec, query.formulas).map(Answer::Impossible);
    let mut tried_proof = false;
    let bounds = match bounds(n, &requirements) {
        Some(b) => b,
        None => {
            if let Some(answer) = prove() {
                return answer;
            }
            // The explanation took too long, so the claim is not made.
            tried_proof = true;
            crate::proof::theory::bounds(n, &[]).expect("there is a graph with every number of vertices")
        }
    };

    // 3. Searches in several spaces.
    let names: Vec<&str> = own.iter().map(|c| c.name()).collect();
    let mut plans: Vec<(Space, Guide<B>)> = Vec::new();
    let mut guide = Guide::new(n, &bounds, &names);
    if layers.is_some() && !keeps_degrees {
        // Unions of planar graphs have few enough edges as it is.
        guide.implied.clear();
    }
    let (lowest, highest) = guide.degree;
    if let Some(count) = layers {
        plans.push((Space::Layers(count), guide));
    } else if spec.degree_seq.is_some() {
        plans.push((Space::Degrees(None), guide));
    } else if lowest == highest {
        plans.push((Space::Degrees(Some(lowest)), guide));
    } else {
        if bounds.holds("is_regular") {
            let degrees = possible_degrees(n, &bounds);
            plans.extend(degrees.iter().map(|(k, b)| (Space::Degrees(Some(*k)), Guide::new(n, b, &names))));
        }
        if plans.is_empty() {
            plans.push((Space::Ordinary, guide));
        }
    }
    // Pieces have vertices of degree 3, and at most one of degree 4.
    if lowest == 3 && !spec.no_cycles.is_empty() && spec.rotation.is_none() && spec.degree_seq.is_none() && layers.is_none() {
        plans.push((Space::Pieces, Guide::new(n, &bounds, &names)));
    }
    let fixed_degree = (lowest == highest).then_some(lowest);
    if spec.degree_seq.is_none() && layers.is_none() {
        let mut spaces = match spec.rotation {
            Some(cycle) if cycle > 0 && n % cycle == 0 => {
                plans.clear();
                vec![Space::Symmetric { cycle, fixed: 0 }]
            }
            _ => symmetries(n),
        };
        // With a fixed degree there is another way to walk through the same graphs. It is better for
        // long cycles, but a step takes longer, which does not pay off for short girths.
        let lifts = spec.rotation.is_some() || !spec.no_cycles.is_empty();
        for space in spaces.iter_mut().filter(|_| lifts) {
            if let (Space::Symmetric { cycle, fixed: 0 }, Some(degree)) = (*space, fixed_degree) {
                *space = Space::Lift { cycle, degree };
            }
        }
        plans.extend(spaces.into_iter().map(|space| (space, Guide::new(n, &bounds, &names))));
    }
    // Long cycles can be counted fast enough only in sparse graphs. Graphs with more edges have more
    // cycles anyway.
    if spec.no_cycles.iter().any(|&k| k > LONG_CYCLE) {
        for (_, guide) in &mut plans {
            guide.size.1 = guide.size.1.min(usual_size(n) * 5 / 4).max(guide.size.0);
        }
    }
    let constraints: Vec<Vec<&dyn Constraint<B>>> = plans
        .iter()
        .map(|(_, guide)| query.constraints.iter().chain(&guide.implied).map(|c| c.as_ref()).collect())
        .collect();
    let mut arms: Vec<Arm<B>> = plans
        .iter()
        .zip(&constraints)
        .map(|((space, guide), constraints)| Arm::new(spec, *space, guide, constraints, query.stop))
        .collect();

    let pieces = arms.iter().position(|arm| arm.space == Space::Pieces);
    let mut round = FIRST_ROUND;
    let mut turn = 0;
    let stopped = || query.stop.is_some_and(|stop| stop.load(Ordering::Relaxed));
    while tally.steps < query.steps && !stopped() {
        let others = arms.len() - 1;
        // The ordinary space gets half of the steps, and the others share the rest.
        let mut now = vec![(0, round)];
        // As much time for graphs made of pieces, because they are found by many short attempts.
        now.extend(pieces.map(|i| (i, round)));
        for _ in 0..others.min(2) {
            now.push((1 + turn % others, round / 2));
            turn += 1;
        }
        let before = tally.runs;
        for (i, steps) in now {
            let steps = steps.min(query.steps - tally.steps);
            if steps == 0 {
                break;
            }
            let Some(run) = arms[i].run(spec, steps, query.seed) else { continue };
            if let Some(answer) = tally.add(run) {
                return answer;
            }
            // 4. The full attempt at a proof.
            if !tried_proof && tally.steps >= STEPS_BEFORE_PROOF {
                tried_proof = true;
                if let Some(answer) = prove() {
                    return answer;
                }
            }
        }
        if tally.runs == before {
            break;
        }
        round += round / 2;
    }
    if !tried_proof && !stopped() {
        if let Some(answer) = prove() {
            return answer;
        }
    }
    let (penalty, graph) = tally.best.unwrap_or_else(|| (f64::INFINITY, Graph::empty(n)));
    Answer::NotFound { graph, penalty, steps: tally.steps, runs: tally.runs }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ask(spec: &Spec, constraints: &[Box<dyn Constraint<u128>>], seed: u64) -> Answer<u128> {
        find(&Query { constraints, spec, formulas: &[], steps: 60_000, seed, stop: None })
    }

    #[test]
    fn orbits_partition_the_pairs_and_are_kept_by_the_rotation() {
        for n in 3..=20 {
            for space in symmetries(n) {
                let Space::Symmetric { cycle, fixed } = space else { panic!() };
                let turn = |v: usize| if v >= n - fixed { v } else { v / cycle * cycle + (v % cycle + 1) % cycle };
                let mut seen: Graph<u128> = Graph::empty(n);
                for orbit in orbits(n, cycle, fixed) {
                    for &(u, v) in &orbit {
                        assert!(u != v && seen.add_edge(u, v), "{space:?} on {n} repeats ({u}, {v})");
                        let (a, b) = (turn(u), turn(v));
                        assert!(orbit.contains(&(a, b)) || orbit.contains(&(b, a)), "{space:?} on {n}");
                    }
                }
                assert_eq!(seen.m(), n * (n - 1) / 2, "{space:?} on {n}");
            }
        }
    }

    #[test]
    fn answers_are_checked_and_repeatable() {
        let spec = Spec { n: 24, regular: Some(3), min_girth: Some(7), ..Spec::default() };
        let constraints: Vec<Box<dyn Constraint<u128>>> =
            vec![Box::new(RegularConstraint(3)), Box::new(MinGirthConstraint(7))];
        for seed in 1..4 {
            let (Answer::Found { graph: a, steps, .. }, Answer::Found { graph: b, steps: again, .. }) =
                (ask(&spec, &constraints, seed), ask(&spec, &constraints, seed))
            else {
                panic!("the McGee graph has these values");
            };
            assert!(constraints.iter().all(|c| c.verify(&a).satisfied));
            assert_eq!((a.edge_list(), steps), (b.edge_list(), again));
        }
    }

    #[test]
    fn a_contradiction_is_proved_and_not_searched_for() {
        // Moore's bound: girth 5 and degree 3 need 10 vertices.
        let spec = Spec { n: 8, regular: Some(3), min_girth: Some(5), ..Spec::default() };
        let constraints: Vec<Box<dyn Constraint<u128>>> =
            vec![Box::new(RegularConstraint(3)), Box::new(MinGirthConstraint(5))];
        assert!(matches!(ask(&spec, &constraints, 1), Answer::Impossible(_)));
    }
}
