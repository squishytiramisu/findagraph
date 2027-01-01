//! Hypergraphs, and temporal graphs, whose matchings are matchings of a hypergraph.

use super::super::fold::{fold_term, Algebra, State};
use super::super::local::{optimum_on, Classes, Matching, Unmatched};
use super::super::minimum::{members, smallest_hitting_set};
use super::super::parameter::{Arg, Value};
use super::super::semiring::{Decide, Maximize, Minimize};
use super::super::structure::{Cell, Kind, Structure};
use super::super::term::Term;
use super::{fewest_classes, narrow, narrow_for_size, num, over_components, pair, total};
use crate::graph::bits::Bits;
use crate::graph::check_vertex_count;
use crate::with_row_type;
use std::cmp::Reverse;

/// Vertex sets that meet every cell. The cost is the size.
pub struct Transversal;

impl Algebra for Transversal {
    fn vertex<const W: usize>(&self, mut s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
        s.set(s.last(), 1);
        emit(s, 1, 1);
    }
    fn cell<const W: usize>(&self, s: State<W>, slots: &[u8], _: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        if slots.iter().any(|&x| s.get(x as usize) == 1) {
            emit(s, 0, 0);
        }
    }
    fn forget<const W: usize>(&self, s: State<W>, _: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
    }
}

pub fn rank(s: &Structure, _: &[Arg]) -> Value {
    num(s.cells.iter().map(|c| c.ends.len()).max().unwrap_or(0))
}

pub fn corank(s: &Structure, _: &[Arg]) -> Value {
    num(s.cells.iter().map(|c| c.ends.len()).min().unwrap_or(0))
}

fn hyperedges_at(s: &Structure) -> Vec<usize> {
    let mut out = vec![0; s.n];
    s.cells.iter().flat_map(|c| &c.ends).for_each(|&v| out[v as usize] += 1);
    out
}

pub fn max_degree(s: &Structure, _: &[Arg]) -> Value {
    num(hyperedges_at(s).into_iter().max().unwrap_or(0))
}

pub fn transversal_number(s: &Structure, _: &[Arg]) -> Value {
    total(s, |c| {
        // The search slows down exponentially with the number of vertices, the fold with the width.
        if let Some(term) = if c.n > 48 { narrow(c, 20) } else { None } {
            return optimum_on(&Transversal, &Minimize, c, &term, |x| x.0);
        }
        let sets: Vec<Vec<usize>> = c.cells.iter().map(|e| e.ends.iter().map(|&v| v as usize).collect()).collect();
        smallest_hitting_set(&sets, c.n).map_or(Value::Undefined, |set| num(set.len()))
    })
}

/// Every hyperedge as a set of bits.
fn edge_sets<B: Bits>(s: &Structure) -> Vec<B> {
    let set = |c: &Cell| {
        let mut out = B::ZERO;
        c.ends.iter().for_each(|&v| out |= B::bit(v as usize));
        out
    };
    s.cells.iter().map(set).collect()
}

pub fn matching_number(s: &Structure, _: &[Arg]) -> Value {
    total(s, |c| packing_number(c, c.n))
}

/// Matching number of a hypergraph. The vertices before `split` and those from it on may play
/// different roles, which gives better bounds.
fn packing_number(s: &Structure, split: usize) -> Value {
    match narrow_for_size(s, 12) {
        Some(term) => optimum_on(&Matching(Unmatched::Any), &Maximize, s, &term, |x| x.0),
        None if check_vertex_count(s.n).is_err() => Value::TooLarge,
        None => with_row_type!(s.n, B => num(most_disjoint::<B>(s, split))),
    }
}

/// Branches on the vertex with the fewest hyperedges left: one of them is used, or none.
pub fn most_disjoint<B: Bits>(s: &Structure, split: usize) -> usize {
    // If every hyperedge takes c vertices of a part, at most |part| / c can be disjoint.
    let parts = [B::first(s.n), B::first(split), !B::first(split)];
    let mut best = 0;
    let mut stack = vec![(0, edge_sets::<B>(s))];
    while let Some((size, left)) = stack.pop() {
        best = best.max(size);
        let mut degree = vec![0usize; s.n];
        let mut live = B::ZERO;
        let mut taken = [u32::MAX; 3];
        for &e in &left {
            members(e).for_each(|v| degree[v] += 1);
            live |= e;
            for (t, &part) in taken.iter_mut().zip(&parts) {
                *t = (*t).min((e & part).count_ones());
            }
        }
        let bounds = parts.iter().zip(taken).filter(|x| x.1 > 0).map(|(&p, t)| (live & p).count_ones() / t);
        if size + bounds.min().map_or(0, |b| left.len().min(b as usize)) <= best {
            continue;
        }
        let Some(v) = (0..s.n).filter(|&v| degree[v] > 0).min_by_key(|&v| degree[v]) else { continue };
        stack.push((size, left.iter().copied().filter(|e| !e.has(v)).collect()));
        let mut uses: Vec<B> = left.iter().copied().filter(|e| e.has(v)).collect();
        // The hyperedge that blocks the fewest others is tried first.
        uses.sort_by_cached_key(|&e| Reverse(members(e).map(|v| degree[v]).sum::<usize>()));
        for e in uses {
            stack.push((size + 1, left.iter().copied().filter(|&f| f & e == B::ZERO).collect()));
        }
    }
    best
}

/// The weak chromatic number by a fold. No hyperedge of `s` may have one vertex only.
pub fn colors_by_fold(s: &Structure, term: &Term) -> Value {
    let mut rule = Classes { most: 1, proper: true };
    loop {
        match fold_term(&rule, &Decide, s, term) {
            Err(e) => return e.into(),
            Ok(table) if table.is_empty() => rule.most += 1,
            Ok(_) => return num(rule.most as usize),
        }
    }
}

pub fn weak_chromatic_number(s: &Structure, _: &[Arg]) -> Value {
    // Hyperedges on one vertex do not count.
    let mut larger = s.clone();
    larger.cells.retain(|c| c.ends.len() > 1);
    over_components(&larger, 0.0, f64::max, |c| {
        if let Some(term) = narrow(c, 9) {
            return colors_by_fold(c, &term);
        }
        with_row_type!(c.n, B => num(weak_colors::<B>(c)))
    })
}

pub fn weak_colors<B: Bits>(s: &Structure) -> usize {
    // The other vertices of each hyperedge at a vertex.
    let mut at = vec![Vec::new(); s.n];
    for e in edge_sets::<B>(s) {
        members(e).for_each(|v| at[v].push(e & !B::bit(v)));
    }
    let mut order: Vec<usize> = (0..s.n).collect();
    order.sort_by_key(|&v| Reverse(at[v].len()));
    fewest_classes(&order, |class: &B, v| at[v].iter().all(|&e| e & *class != e))
}

pub fn lifetime(s: &Structure, _: &[Arg]) -> Value {
    let times = || s.cells.iter().map(|c| c.label);
    match (times().min(), times().max()) {
        (Some(first), Some(last)) => Value::Num((last - first + 1) as f64),
        _ => Value::Num(0.0),
    }
}

/// Earliest time by which every vertex can be reached from every other, and the number of ordered
/// pairs without a journey.
pub fn temporal_reach(s: &Structure) -> (i64, usize) {
    let mut edges: Vec<(i64, usize, usize)> = s.cells.iter().map(|c| (c.label, pair(c).0, pair(c).1)).collect();
    edges.sort_unstable();
    let (mut last, mut missing) = (0, 0);
    for from in 0..s.n {
        // An edge at time t can be used by whoever arrived before t.
        let mut arrival = vec![i64::MAX; s.n];
        arrival[from] = 0;
        for &(t, u, v) in &edges {
            for (a, b) in [(u, v), (v, u)] {
                if arrival[a] < t && t < arrival[b] {
                    arrival[b] = t;
                }
            }
        }
        for t in arrival {
            if t == i64::MAX {
                missing += 1;
            } else {
                last = last.max(t);
            }
        }
    }
    (last, missing)
}

pub fn temporal_diameter(s: &Structure, _: &[Arg]) -> Value {
    match temporal_reach(s) {
        (last, 0) => Value::Num(last as f64),
        _ => Value::Undefined,
    }
}

/// Time steps as further vertices, so that edges are disjoint exactly if they share neither a
/// vertex nor a time.
fn with_times(s: &Structure) -> Structure {
    let mut times: Vec<i64> = s.cells.iter().map(|c| c.label).collect();
    times.sort_unstable();
    times.dedup();
    let cells = s.cells.iter().map(|c| {
        let time = times.partition_point(|&t| t < c.label);
        Cell { ends: vec![c.ends[0], c.ends[1], (s.n + time) as u32], label: 1 }
    });
    Structure { kind: Kind::Hyper, n: s.n + times.len(), cells: cells.collect() }
}

pub fn temporal_matching_number(s: &Structure, _: &[Arg]) -> Value {
    packing_number(&with_times(s), s.n)
}
