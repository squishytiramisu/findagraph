//! Signed graphs: how far they are from balance.

use super::super::local::{optimum_on, Classes, Hom};
use super::super::parameter::{Arg, Value};
use super::super::semiring::{Maximize, Minimize};
use super::super::structure::Structure;
use super::super::term::Term;
use super::{count_triangles, labeled_neighbors, narrow_for_size, num, pair, total};
use crate::graph::check_vertex_count;
use crate::with_row_type;
use crate::props::cliques::independence_number;
use std::cmp::Reverse;

/// Number of edges that violate the split found by following a spanning forest: positive edges
/// stay on one side, negative ones change it. It is 0 exactly if the graph is balanced.
pub fn forest_frustration(s: &Structure) -> usize {
    let nbrs = labeled_neighbors(s);
    let mut side = vec![0i64; s.n];
    for start in 0..s.n {
        if side[start] != 0 {
            continue;
        }
        side[start] = 1;
        let mut todo = vec![start];
        while let Some(u) = todo.pop() {
            for &(v, sign) in &nbrs[u] {
                if side[v] == 0 {
                    side[v] = side[u] * sign;
                    todo.push(v);
                }
            }
        }
    }
    s.cells.iter().filter(|c| side[pair(c).0] * side[pair(c).1] != c.label).count()
}

pub fn is_balanced(s: &Structure, _: &[Arg]) -> Value {
    Value::Flag(forest_frustration(s) == 0)
}

pub fn num_unbalanced_triangles(s: &Structure, _: &[Arg]) -> Value {
    num(count_triangles(s, |a, b, c| a * b * c < 0))
}

/// A split into two sides violates the positive edges across and the negative ones inside, which is
/// the number of positive edges less the sum of the signs inside.
pub fn frustration_by_fold(s: &Structure, term: &Term) -> Value {
    let positive = s.cells.iter().filter(|c| c.label > 0).count() as i64;
    optimum_on(&Classes { most: 2, proper: false }, &Maximize, s, term, |inside| positive - inside.0)
}

pub fn frustration_index(s: &Structure, _: &[Arg]) -> Value {
    total(s, |c| match narrow_for_size(c, 13) {
        Some(term) => frustration_by_fold(c, &term),
        None => num(least_frustration(c)),
    })
}

/// Russian doll search for the frustration index: the values for the last vertices alone, found
/// first, bound what the search for more vertices can still save.
pub fn least_frustration(s: &Structure) -> usize {
    let n = s.n;
    let nbrs = s.neighbors();
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|&v| Reverse(nbrs[v].len()));
    let mut at = vec![0; n];
    order.iter().enumerate().for_each(|(i, &v)| at[v] = i);
    // Neighbors that come later, and whether the edge is negative.
    let mut later: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n];
    for c in &s.cells {
        let (u, v) = (at[pair(c).0], at[pair(c).1]);
        later[u.min(v)].push((u.max(v), usize::from(c.label < 0)));
    }
    // `alone[i]` is the value for the vertices from i on.
    let mut alone = vec![0usize; n + 1];
    // Edges from placed vertices that each vertex violates on either side.
    let mut hurt = vec![[0usize; 2]; n];
    let mut side = vec![0usize; n];
    let mut tried = vec![0usize; n];
    let mut spent = vec![0usize; n + 1];
    for first in (0..n).rev() {
        // The first vertex can always join with at most half of its edges violated.
        let mut best = alone[first + 1] + later[first].len() / 2 + 1;
        let mut open = 0;
        let mut i = first;
        tried[i] = 0;
        spent[i] = 0;
        loop {
            // The sides are alike, so the first vertex needs only one.
            if tried[i] == 2 || (i == first && tried[i] == 1) || best == alone[first + 1] {
                if i == first {
                    break;
                }
                i -= 1;
                unplace(&later[i], side[i], &mut hurt, &mut open);
                open += hurt[i][0].min(hurt[i][1]);
                continue;
            }
            let better = usize::from(hurt[i][1] < hurt[i][0]);
            side[i] = if tried[i] == 0 { better } else { 1 - better };
            tried[i] += 1;
            let cost = spent[i] + hurt[i][side[i]];
            open -= hurt[i][0].min(hurt[i][1]);
            for &(v, negative) in &later[i] {
                open -= hurt[v][0].min(hurt[v][1]);
                hurt[v][side[i] ^ negative ^ 1] += 1;
                open += hurt[v][0].min(hurt[v][1]);
            }
            if cost + open + alone[i + 1] < best {
                if i + 1 < n {
                    i += 1;
                    spent[i] = cost;
                    tried[i] = 0;
                    continue;
                }
                best = cost;
            }
            unplace(&later[i], side[i], &mut hurt, &mut open);
            open += hurt[i][0].min(hurt[i][1]);
        }
        alone[first] = best;
    }
    alone[0]
}

fn unplace(later: &[(usize, usize)], side: usize, hurt: &mut [[usize; 2]], open: &mut usize) {
    for &(v, negative) in later {
        *open -= hurt[v][0].min(hurt[v][1]);
        hurt[v][side ^ negative ^ 1] -= 1;
        *open += hurt[v][0].min(hurt[v][1]);
    }
}

/// One vertex per vertex `v` and side, as `v` and `v + n`, joined if both cannot hold in a split
/// that violates no edge. Independent sets are the balanced parts of `s` with such a split.
pub fn conflicts_of_signs(s: &Structure) -> Structure {
    let n = s.n;
    let edges = s.cells.iter().flat_map(|c| {
        let (u, v) = pair(c);
        if c.label > 0 { [(u, v + n), (u + n, v)] } else { [(u, v), (u + n, v + n)] }
    });
    Structure::simple(2 * n, edges.chain((0..n).map(|v| (v, v + n))))
}

/// Maps each vertex to one of two sides, or removes it at a cost of 1. Positive edges need their
/// ends on one side, and negative ones on both.
pub fn balancing() -> Hom {
    Hom {
        target: vec![vec![0, 2], vec![1, 2], vec![0, 1, 2]],
        cost: vec![0, 0, 1],
        negative: Some(vec![vec![1, 2], vec![0, 2], vec![0, 1, 2]]),
    }
}

pub fn frustration_number(s: &Structure, _: &[Arg]) -> Value {
    total(s, |c| {
        if let Some(term) = narrow_for_size(c, 9) {
            return optimum_on(&balancing(), &Minimize, c, &term, |x| x.0);
        }
        let conflicts = conflicts_of_signs(c);
        if check_vertex_count(conflicts.n).is_err() {
            return Value::TooLarge;
        }
        with_row_type!(conflicts.n, B => num(c.n - independence_number(&conflicts.to_graph::<B>())))
    })
}
