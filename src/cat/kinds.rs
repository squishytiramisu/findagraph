//! Parameters of directed, signed, weighted, edge-colored, multi-, hyper- and temporal graphs.
//!
//! Hard parameters on structures that a narrow [`Term`] can express are folds, mostly by the
//! algebras that simple graphs use too. On small dense structures every term is wide, so those go
//! to a search with a bound instead. Where a parameter is another one of a construction, it is
//! computed that way: the frustration number is an independence number, and the temporal matching
//! number is the matching number of a hypergraph.
//!
//! This file has what the kinds share, the values that are quick to read off, and the table.

use super::fold::MAX_TABLE_BYTES;
use super::parameter::{Arg, Cost, Parameter, Value};
use super::structure::{Cell, Kind, Structure};
use super::term::Term;
use crate::bits::Bits;
use crate::graph::check_vertex_count;
use crate::with_row_type;
use std::collections::{BTreeSet, HashMap};

#[path = "kinds_directed.rs"]
mod directed;
#[path = "kinds_hyper.rs"]
mod hyper;
#[path = "kinds_matching.rs"]
mod matching;
#[path = "kinds_signs.rs"]
mod signs;
#[path = "kinds_tour.rs"]
mod tour;
#[path = "kinds_weights.rs"]
mod weights;

use directed::{dichromatic_number, feedback_arc_number, num_strong_components};
use directed::{is_acyclic, is_strongly_connected, is_tournament};
use hyper::{corank, matching_number, max_degree, rank, transversal_number, weak_chromatic_number};
use hyper::{lifetime, temporal_diameter, temporal_matching_number};
use signs::{frustration_index, frustration_number, is_balanced, num_unbalanced_triangles};
use tour::shortest_hamiltonian_cycle;
use weights::{global_min_cut, has_negative_cycle, max_weight_matching, min_spanning_tree_weight, weighted_diameter};

// Used by searches as distances to a goal.
pub use directed::{strong_components, tournament_defects};
pub use hyper::temporal_reach;
pub use signs::forest_frustration;
pub use weights::lightest_even_set;

fn num(x: usize) -> Value {
    Value::Num(x as f64)
}

/// A term that keeps at most `width` vertices open, if one is found.
fn narrow(s: &Structure, width: usize) -> Option<Term> {
    Term::new(s).filter(|t| t.width <= width)
}

/// [`narrow`] for algebras with few states per vertex. The searches they compete with slow down
/// exponentially with the number of vertices, so large structures may be wider.
fn narrow_for_size(s: &Structure, width: usize) -> Option<Term> {
    narrow(s, width + (s.n / 32).min(8))
}

fn components(s: &Structure) -> Vec<Structure> {
    s.components().iter().map(|c| s.induced(c)).collect()
}

/// Combine the values of all components, starting from `start`.
fn over_components(s: &Structure, start: f64, join: fn(f64, f64) -> f64, f: impl Fn(&Structure) -> Value) -> Value {
    let mut out = start;
    for c in components(s) {
        match f(&c) {
            Value::Num(x) => out = join(out, x),
            other => return other,
        }
    }
    Value::Num(out)
}

fn total(s: &Structure, f: impl Fn(&Structure) -> Value) -> Value {
    over_components(s, 0.0, |a, b| a + b, f)
}

/// Whether a square table of this many items fits in memory.
fn square_fits<T>(side: usize) -> bool {
    side as u64 * side as u64 * std::mem::size_of::<T>() as u64 <= MAX_TABLE_BYTES as u64
}

fn pair(c: &Cell) -> (usize, usize) {
    (c.ends[0] as usize, c.ends[1] as usize)
}

/// Neighbors with the label of the edge, in the order of the cells.
fn labeled_neighbors(s: &Structure) -> Vec<Vec<(usize, i64)>> {
    let mut out = vec![Vec::new(); s.n];
    for c in &s.cells {
        let (u, v) = pair(c);
        out[u].push((v, c.label));
        out[v].push((u, c.label));
    }
    out
}

/// Number of triangles whose three labels satisfy `test`.
fn count_triangles(s: &Structure, test: impl Fn(i64, i64, i64) -> bool) -> usize {
    let nbrs = labeled_neighbors(s);
    let mut to: Vec<Option<i64>> = vec![None; s.n];
    let mut count = 0;
    for u in 0..s.n {
        nbrs[u].iter().filter(|x| x.0 > u).for_each(|&(v, l)| to[v] = Some(l));
        for &(v, a) in nbrs[u].iter().filter(|x| x.0 > u) {
            count += nbrs[v].iter().filter(|x| x.0 > v && to[x.0].is_some_and(|c| test(a, x.1, c))).count();
        }
        nbrs[u].iter().for_each(|&(v, _)| to[v] = None);
    }
    count
}

/// Fewest classes that the vertices can be split into so that `fits(class, v)` holds whenever `v`
/// joins a class. `fits` must say no for a larger class if it does for a smaller one. Vertices
/// that come earlier in `order` are placed first among those with equally many classes to go to.
fn fewest_classes<B: Bits>(order: &[usize], fits: impl Fn(&B, usize) -> bool) -> usize {
    if order.is_empty() { 0 } else { (1..).find(|&k| splits(order, k, &fits)).unwrap_or(order.len()) }
}

/// Whether `k` classes are enough for [`fewest_classes`].
fn splits<B: Bits>(order: &[usize], k: usize, fits: &impl Fn(&B, usize) -> bool) -> bool {
    struct Placed {
        v: usize,
        /// The class it is in, and those that lost this class as an option through it.
        class: Option<usize>,
        lost: Vec<usize>,
        next: usize,
        /// Number of classes in use before it.
        used: usize,
    }
    let n = order.len();
    let mut classes = vec![B::ZERO; k];
    let mut options = vec![B::first(k); n];
    let mut waiting = vec![true; n];
    let mut stack: Vec<Placed> = Vec::with_capacity(n);
    let mut used = 0;
    loop {
        let tightest = order.iter().copied().filter(|&v| waiting[v]).min_by_key(|&v| options[v].count_ones());
        let Some(v) = tightest else { return true };
        waiting[v] = false;
        stack.push(Placed { v, class: None, lost: Vec::new(), next: 0, used });
        loop {
            let Some(top) = stack.last_mut() else { return false };
            if let Some(c) = top.class.take() {
                classes[c] &= !B::bit(top.v);
                top.lost.drain(..).for_each(|u| options[u] |= B::bit(c));
            }
            // Empty classes are alike, so only the first one is tried.
            let end = (top.used + 1).min(k);
            let Some(c) = (top.next..end).find(|&c| options[top.v].has(c)) else {
                waiting[top.v] = true;
                stack.pop();
                continue;
            };
            top.class = Some(c);
            top.next = c + 1;
            used = top.used.max(c + 1);
            classes[c] |= B::bit(top.v);
            let mut stuck = false;
            for u in order.iter().copied().filter(|&u| waiting[u]) {
                if options[u].has(c) && !fits(&classes[c], u) {
                    options[u] &= !B::bit(c);
                    top.lost.push(u);
                    stuck |= options[u] == B::ZERO;
                }
            }
            if !stuck {
                break;
            }
        }
    }
}

fn size(s: &Structure, _: &[Arg]) -> Value {
    num(s.cells.len())
}

fn degrees(s: &Structure, end: usize) -> Vec<usize> {
    let mut out = vec![0; s.n];
    s.cells.iter().for_each(|c| out[c.ends[end] as usize] += 1);
    out
}

fn min_out_degree(s: &Structure, _: &[Arg]) -> Value {
    num(degrees(s, 0).into_iter().min().unwrap_or(0))
}

fn max_out_degree(s: &Structure, _: &[Arg]) -> Value {
    num(degrees(s, 0).into_iter().max().unwrap_or(0))
}

fn min_in_degree(s: &Structure, _: &[Arg]) -> Value {
    num(degrees(s, 1).into_iter().min().unwrap_or(0))
}

fn max_in_degree(s: &Structure, _: &[Arg]) -> Value {
    num(degrees(s, 1).into_iter().max().unwrap_or(0))
}

fn num_colors_used(s: &Structure, _: &[Arg]) -> Value {
    num(s.cells.iter().map(|c| c.label).collect::<BTreeSet<_>>().len())
}

fn num_monochromatic_triangles(s: &Structure, _: &[Arg]) -> Value {
    num(count_triangles(s, |a, b, c| a == b && b == c))
}

/// Number of pairs of vertices without a path whose colors all differ. `None` if that needs too
/// much memory. With `stop`, any positive number may stand for the true one.
pub fn pairs_without_rainbow_path(s: &Structure, stop: bool) -> Option<usize> {
    let mut uses: HashMap<i64, usize> = HashMap::new();
    s.cells.iter().for_each(|c| *uses.entry(c.label).or_default() += 1);
    // A color that occurs once cannot repeat on a path.
    let mut repeated: Vec<i64> = uses.into_iter().filter(|x| x.1 > 1).map(|x| x.0).collect();
    repeated.sort_unstable();
    let mut nbrs: Vec<Vec<(usize, Option<usize>)>> = vec![Vec::new(); s.n];
    for c in &s.cells {
        let (u, v) = pair(c);
        let color = repeated.binary_search(&c.label).ok();
        nbrs[u].push((v, color));
        nbrs[v].push((u, color));
    }
    check_vertex_count(repeated.len()).ok()?;
    with_row_type!(repeated.len(), B => rainbow_misses::<B>(&nbrs, stop))
}

fn rainbow_misses<B: Bits>(nbrs: &[Vec<(usize, Option<usize>)>], stop: bool) -> Option<usize> {
    let limit = MAX_TABLE_BYTES / std::mem::size_of::<(usize, B)>() / 2;
    let mut misses = 0;
    for from in 0..nbrs.len() {
        // The color sets with which each vertex can be reached, without supersets of others.
        let mut sets: Vec<Vec<B>> = vec![Vec::new(); nbrs.len()];
        sets[from].push(B::ZERO);
        let mut layer = vec![(from, B::ZERO)];
        // By symmetry, only later vertices count.
        let mut missing = nbrs.len() - from - 1;
        let mut stored = 0;
        while missing > 0 && !layer.is_empty() {
            let mut next = Vec::new();
            for (u, set) in layer {
                for &(v, color) in &nbrs[u] {
                    let mut grown = set;
                    if let Some(c) = color {
                        if set.has(c) {
                            continue;
                        }
                        grown |= B::bit(c);
                    }
                    if sets[v].iter().any(|&old| old & grown == old) {
                        continue;
                    }
                    missing -= usize::from(v > from && sets[v].is_empty());
                    sets[v].push(grown);
                    next.push((v, grown));
                    stored += 1;
                    if stored > limit {
                        return None;
                    }
                }
            }
            layer = next;
        }
        misses += missing;
        if stop && misses > 0 {
            break;
        }
    }
    Some(misses)
}

fn is_rainbow_connected(s: &Structure, _: &[Arg]) -> Value {
    pairs_without_rainbow_path(s, true).map_or(Value::TooLarge, |x| Value::Flag(x == 0))
}

fn max_multiplicity(s: &Structure, _: &[Arg]) -> Value {
    let mut uses: HashMap<&[u32], usize> = HashMap::new();
    for c in s.cells.iter().filter(|c| c.ends[0] != c.ends[1]) {
        *uses.entry(&c.ends).or_default() += 1;
    }
    num(uses.into_values().max().unwrap_or(0))
}

fn num_loops(s: &Structure, _: &[Arg]) -> Value {
    num(s.cells.iter().filter(|c| c.ends[0] == c.ends[1]).count())
}

type Eval = fn(&Structure, &[Arg]) -> Value;

/// A row of the table without arguments.
#[allow(clippy::too_many_arguments)]
const fn row(
    kind: Kind,
    number: u16,
    name: &'static str,
    label: &'static str,
    group: &'static str,
    cost: Cost,
    eval: Eval,
    description: &'static str,
) -> Parameter {
    Parameter { name, number, kind, label, group, description, accepts: &[], example: "", boolean: false, cost, eval }
}

/// A row for a true-or-false parameter.
const fn flag(mut p: Parameter) -> Parameter {
    p.boolean = true;
    p
}

use Cost::{High, Low};
use Kind::{Colored, Directed, Hyper, Multi, Signed, Temporal, Weighted};

pub const PARAMETERS: &[Parameter] = &[
    row(Directed, 2, "size", "Arcs", "Degrees", Low, size, "Number of arcs."),
    row(Directed, 243, "min_in_degree", "Minimum In-Degree", "Degrees", Low, min_in_degree, "Fewest arcs that end at one vertex."),
    row(Directed, 243, "max_in_degree", "Maximum In-Degree", "Degrees", Low, max_in_degree, "Most arcs that end at one vertex."),
    row(Directed, 243, "min_out_degree", "Minimum Out-Degree", "Degrees", Low, min_out_degree, "Fewest arcs that start at one vertex."),
    row(Directed, 243, "max_out_degree", "Maximum Out-Degree", "Degrees", Low, max_out_degree, "Most arcs that start at one vertex."),
    row(Directed, 244, "num_strong_components", "Strong Components", "Directed Cycles", Low, num_strong_components, "Number of classes of vertices that reach each other along arcs."),
    flag(row(Directed, 244, "is_strongly_connected", "Strongly Connected", "Directed Cycles", Low, is_strongly_connected, "Every vertex reaches every other along arcs.")),
    flag(row(Directed, 245, "is_acyclic", "Acyclic", "Directed Cycles", Low, is_acyclic, "There is no directed cycle; two opposite arcs are one.")),
    flag(row(Directed, 246, "is_tournament", "Tournament", "Degrees", Low, is_tournament, "Every two vertices are joined by exactly one arc.")),
    row(Directed, 247, "feedback_arc_number", "Feedback Arc Number", "Directed Cycles", High, feedback_arc_number, "Fewest arcs whose removal leaves no directed cycle."),
    row(Directed, 248, "dichromatic_number", "Dichromatic Number", "Directed Cycles", Low, dichromatic_number, "Fewest colors for the vertices such that no directed cycle has one color only."),
    row(Weighted, 252, "min_spanning_tree_weight", "Minimum Spanning Tree Weight", "Weights", Low, min_spanning_tree_weight, "Least total weight of a spanning tree; undefined if disconnected."),
    row(Weighted, 253, "weighted_diameter", "Weighted Diameter", "Weights", Low, weighted_diameter, "Largest weight of a shortest path between two vertices; undefined if disconnected or with a negative weight, which walks could repeat."),
    row(Weighted, 254, "global_min_cut", "Global Minimum Cut", "Weights", Low, global_min_cut, "Least total weight of the edges between two nonempty sides of a split of the vertices; undefined with a negative weight or fewer than 2 vertices."),
    row(Weighted, 255, "max_weight_matching", "Maximum Weight Matching", "Weights", Low, max_weight_matching, "Largest total weight of edges that pairwise share no end; the empty set counts as 0."),
    row(Weighted, 256, "shortest_hamiltonian_cycle", "Shortest Hamiltonian Cycle", "Weights", High, shortest_hamiltonian_cycle, "Least total weight of a cycle through every vertex; undefined if there is none."),
    flag(row(Weighted, 257, "has_negative_cycle", "Negative Cycle", "Weights", Low, has_negative_cycle, "Some undirected cycle, which uses no edge twice, has negative total weight.")),
    flag(row(Signed, 258, "is_balanced", "Balanced", "Balance", Low, is_balanced, "Every cycle has an even number of negative edges.")),
    row(Signed, 259, "num_unbalanced_triangles", "Unbalanced Triangles", "Balance", Low, num_unbalanced_triangles, "Number of triangles with 1 or 3 negative edges."),
    row(Signed, 260, "frustration_index", "Frustration Index", "Balance", High, frustration_index, "Fewest edges whose removal leaves every cycle with an even number of negative edges."),
    row(Signed, 261, "frustration_number", "Frustration Number", "Balance", High, frustration_number, "Fewest vertices whose removal leaves every cycle with an even number of negative edges."),
    row(Colored, 263, "num_colors_used", "Colors Used", "Colors", Low, num_colors_used, "Number of different edge colors."),
    row(Colored, 264, "num_monochromatic_triangles", "One-Colored Triangles", "Colors", Low, num_monochromatic_triangles, "Number of triangles whose three edges have the same color."),
    flag(row(Colored, 265, "is_rainbow_connected", "Rainbow Connected", "Colors", High, is_rainbow_connected, "Every two vertices are joined by a path that repeats no color.")),
    row(Multi, 2, "size", "Edges", "Repeats", Low, size, "Number of edges, with repeats and loops."),
    row(Multi, 266, "max_multiplicity", "Multiplicity", "Repeats", Low, max_multiplicity, "Most edges between the same two different vertices."),
    row(Multi, 267, "num_loops", "Loops", "Repeats", Low, num_loops, "Number of edges from a vertex to itself."),
    row(Hyper, 2, "size", "Hyperedges", "Hyperedges", Low, size, "Number of hyperedges."),
    row(Hyper, 268, "rank", "Rank", "Hyperedges", Low, rank, "Most vertices in one hyperedge; 0 without hyperedges."),
    row(Hyper, 268, "corank", "Co-Rank", "Hyperedges", Low, corank, "Fewest vertices in one hyperedge, equal to the rank if all have the same size; 0 without hyperedges."),
    row(Hyper, 269, "max_degree", "Maximum Degree", "Hyperedges", Low, max_degree, "Most hyperedges that contain one vertex."),
    row(Hyper, 270, "transversal_number", "Transversal Number", "Covering & Coloring", High, transversal_number, "Fewest vertices that meet every hyperedge."),
    row(Hyper, 271, "matching_number", "Matching Number", "Covering & Coloring", High, matching_number, "Most hyperedges that are pairwise disjoint."),
    row(Hyper, 272, "weak_chromatic_number", "Weak Chromatic Number", "Covering & Coloring", High, weak_chromatic_number, "Fewest colors for the vertices such that no hyperedge on two or more vertices has one color only."),
    row(Temporal, 2, "size", "Time Edges", "Time", Low, size, "Number of edges, counting each time at which an edge exists."),
    row(Temporal, 275, "lifetime", "Lifetime", "Time", Low, lifetime, "Number of time steps from the first edge to the last, both included; 0 without edges."),
    row(Temporal, 276, "temporal_diameter", "Temporal Diameter", "Time", Low, temporal_diameter, "Earliest time by which a journey that starts at time 1 and uses edges at strictly increasing times can reach any vertex from any other; undefined if some vertex cannot reach another."),
    row(Temporal, 277, "temporal_matching_number", "Temporal Matching Number", "Time", High, temporal_matching_number, "Most edges that pairwise share no vertex and all exist at different times."),
];

#[cfg(test)]
#[path = "kinds_tests.rs"]
mod tests;
