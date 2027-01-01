//! Weighted graphs: spanning trees, distances, cuts, matchings and negative cycles.

use super::super::local::{optimum_on, Matching, Unmatched};
use super::super::parameter::{Arg, Value};
use super::super::semiring::Maximize;
use super::super::structure::{Cell, Structure};
use super::super::term::Term;
use super::matching::Blossoms;
use super::{components, labeled_neighbors, pair, square_fits, total};
use std::cmp::Reverse;
use std::collections::BinaryHeap;

pub fn min_spanning_tree_weight(s: &Structure, _: &[Arg]) -> Value {
    let mut edges: Vec<&Cell> = s.cells.iter().collect();
    edges.sort_by_key(|c| c.label);
    let mut parent: Vec<usize> = (0..s.n).collect();
    let mut sum = 0;
    let mut parts = s.n;
    for c in edges {
        let (u, v) = pair(c);
        let (u, v) = (root(&mut parent, u), root(&mut parent, v));
        if u != v {
            parent[u] = v;
            sum += c.label;
            parts -= 1;
        }
    }
    if parts > 1 { Value::Undefined } else { Value::Num(sum as f64) }
}

fn root(parent: &mut [usize], mut v: usize) -> usize {
    while parent[v] != v {
        parent[v] = parent[parent[v]];
        v = parent[v];
    }
    v
}

/// Least total of `|weight|` on a path from `from` to each vertex.
fn distances(nbrs: &[Vec<(usize, i64)>], from: usize) -> Vec<Option<i64>> {
    let mut out = vec![None; nbrs.len()];
    let mut heap = BinaryHeap::from([(Reverse(0i64), from)]);
    while let Some((Reverse(d), u)) = heap.pop() {
        if out[u].is_some() {
            continue;
        }
        out[u] = Some(d);
        heap.extend(nbrs[u].iter().filter(|x| out[x.0].is_none()).map(|&(v, w)| (Reverse(d + w.abs()), v)));
    }
    out
}

pub fn weighted_diameter(s: &Structure, _: &[Arg]) -> Value {
    if s.cells.iter().any(|c| c.label < 0) {
        return Value::Undefined;
    }
    let nbrs = labeled_neighbors(s);
    let mut largest = 0;
    for u in 0..s.n {
        for d in distances(&nbrs, u) {
            let Some(d) = d else { return Value::Undefined };
            largest = largest.max(d);
        }
    }
    Value::Num(largest as f64)
}

/// Stoer and Wagner: the last vertex of a maximum adjacency order is cut off cheapest alone, and
/// then merges with the one before it.
pub fn global_min_cut(s: &Structure, _: &[Arg]) -> Value {
    if s.n < 2 || s.cells.iter().any(|c| c.label < 0) {
        return Value::Undefined;
    }
    if s.components().len() > 1 {
        return Value::Num(0.0);
    }
    let n = s.n;
    if !square_fits::<i64>(n) {
        return Value::TooLarge;
    }
    let mut w = vec![0i64; n * n];
    for c in &s.cells {
        let (u, v) = pair(c);
        w[u * n + v] = c.label;
        w[v * n + u] = c.label;
    }
    let mut left: Vec<usize> = (0..n).collect();
    let mut best = i64::MAX;
    while left.len() > 1 {
        let mut pull = vec![0i64; n];
        let mut todo = left.clone();
        let (mut last, mut before) = (0, 0);
        while !todo.is_empty() {
            let i = (0..todo.len()).max_by_key(|&i| pull[todo[i]]).unwrap_or(0);
            before = last;
            last = todo.swap_remove(i);
            todo.iter().for_each(|&v| pull[v] += w[last * n + v]);
        }
        best = best.min(pull[last]);
        left.retain(|&v| v != last);
        for &v in &left {
            w[before * n + v] += w[last * n + v];
            w[v * n + before] = w[before * n + v];
        }
    }
    Value::Num(best as f64)
}

pub fn max_weight_matching(s: &Structure, _: &[Arg]) -> Value {
    total(s, |c| {
        if Blossoms::fits(c.n) {
            let edges = c.cells.iter().map(|e| (pair(e).0, pair(e).1, i128::from(e.label)));
            return Value::Num(Blossoms::new(c.n, edges).solve() as f64);
        }
        match Term::new(c) {
            Some(term) => optimum_on(&Matching(Unmatched::Any), &Maximize, c, &term, |x| x.0),
            None => Value::TooLarge,
        }
    })
}

/// Least total weight of an edge set with an even number of edges at every vertex. Such sets are
/// disjoint unions of cycles, so it is negative exactly if some cycle is. `None` if the vertices
/// with an odd number of negative edges are too many to match.
///
/// Swapping the use of every negative edge makes all weights `|w|` and asks for a set that is odd
/// at those vertices only: shortest paths between them, paired up as cheaply as possible.
pub fn lightest_even_set(s: &Structure) -> Option<i128> {
    let mut sum = 0i128;
    for c in components(s) {
        let nbrs = labeled_neighbors(&c);
        let negative = |v: usize| nbrs[v].iter().filter(|x| x.1 < 0).count();
        let odd: Vec<usize> = (0..c.n).filter(|&v| negative(v) % 2 == 1).collect();
        let base: i128 = c.cells.iter().map(|e| i128::from(e.label.min(0))).sum();
        if !Blossoms::fits(odd.len()) {
            return None;
        }
        let mut pairs = Vec::new();
        for (i, &u) in odd.iter().enumerate() {
            let far = distances(&nbrs, u);
            pairs.extend((i + 1..odd.len()).filter_map(|j| Some((i, j, i128::from(far[odd[j]]?)))));
        }
        // A bonus per edge that no saving in distance outweighs makes the matching perfect.
        let bonus = 1 + odd.len() as i128 * pairs.iter().map(|p| p.2).max().unwrap_or(0);
        let kept = Blossoms::new(odd.len(), pairs.into_iter().map(|(i, j, d)| (i, j, bonus - d))).solve();
        sum += base + bonus * (odd.len() / 2) as i128 - kept;
    }
    Some(sum)
}

pub fn has_negative_cycle(s: &Structure, _: &[Arg]) -> Value {
    if s.cells.iter().all(|c| c.label >= 0) {
        return Value::Flag(false);
    }
    lightest_even_set(s).map_or(Value::TooLarge, |x| Value::Flag(x < 0))
}
