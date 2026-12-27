//! Fixing number: the fewest vertices whose joint fixing leaves only the identity.

use super::group::{Goal, Group, Orbits};
use super::partition::{Partition, Span, Trace};
use super::twins::Core;
use super::V;

/// A case of the search that waits for the answers of smaller ones.
enum Open {
    /// Independent pieces, each with its number of copies.
    Sum { pieces: Vec<(Vec<V>, usize)>, copies: usize, total: usize, limit: usize, cuts: usize },
    /// One piece: the best over a vertex to fix from every orbit. Once an orbit is done, sets that
    /// meet it are covered, so its vertices are barred from the cases of the later orbits.
    Choice {
        spans: Vec<Span>,
        /// Orbits by ascending size, tried from the last one; `tried` of them are done.
        orbits: Vec<Vec<V>>,
        tried: usize,
        log_order: f64,
        best: usize,
        cuts: usize,
    },
}

/// Fixing number of the graph that was collapsed to `core`.
pub fn fixing_number(core: &Core) -> usize {
    let inside: usize = core.units.iter().map(|u| u.fixing).sum();
    // The vertices fixed inside a unit also keep the unit itself in place.
    let colours = core.units.iter().map(|u| u.colour).max().unwrap_or(0);
    let mut part = Partition::new(core, |v| {
        let unit = core.units[v];
        if unit.fixing > 0 { colours + 1 + v as u32 } else { unit.colour }
    });

    let mut barred = vec![false; core.n()];
    // An explicit stack: every fixed vertex can open another case.
    let mut stack: Vec<Open> = Vec::new();
    let everything = vec![(0, core.n() as V)];
    // Fixing all vertices is always enough.
    let mut answer = open_case(&mut part, everything, core.n() + 1, &barred, &mut stack);
    loop {
        let Some(case) = stack.last_mut() else {
            return inside + answer.unwrap_or(0);
        };
        // The next smaller case, or the answer of this one. An answer at or above the limit a case
        // was given only says that the limit cannot be beaten, or that barred vertices are needed.
        let smaller = match case {
            Open::Sum { pieces, copies, total, limit, cuts } => {
                part.undo(*cuts);
                if let Some(value) = answer {
                    *total += *copies * value;
                }
                if *total >= *limit {
                    Err(*limit)
                } else if let Some((piece, count)) = pieces.pop() {
                    *copies = count;
                    Ok((part.separate(&piece), (*limit - *total).div_ceil(count)))
                } else {
                    Err(*total)
                }
            }
            Open::Choice { spans, orbits, tried, log_order, best, cuts } => {
                part.undo(*cuts);
                if let Some(value) = answer {
                    *best = (*best).min(value + 1);
                    for &v in &orbits[orbits.len() - *tried] {
                        barred[v as usize] = true;
                    }
                }
                let next = orbits.len().checked_sub(*tried + 1).map(|i| &orbits[i]);
                match next {
                    Some(orbit) if *best > least_fixed(*log_order, orbit.len()) => {
                        *tried += 1;
                        part.individualize(orbit[0] as usize, Trace::Ignore);
                        Ok((spans.clone(), *best - 1))
                    }
                    _ => {
                        for &v in orbits[orbits.len() - *tried..].iter().flatten() {
                            barred[v as usize] = false;
                        }
                        Err(*best)
                    }
                }
            }
        };
        answer = match smaller {
            Ok((spans, limit)) => open_case(&mut part, spans, limit, &barred, &mut stack),
            Err(value) => {
                stack.pop();
                Some(value)
            }
        };
    }
}

/// A lower bound: fixing one vertex divides the group order by at most the size of the largest
/// orbit that may be used.
fn least_fixed(log_order: f64, largest_orbit: usize) -> usize {
    ((log_order / (largest_orbit as f64).ln() - 1e-6).ceil() as usize).max(1)
}

/// Start on the group of the cells in `spans`. Returns the answer if it is clear, else pushes a
/// case and returns `None`.
fn open_case(
    part: &mut Partition,
    spans: Vec<Span>,
    limit: usize,
    barred: &[bool],
    stack: &mut Vec<Open>,
) -> Option<usize> {
    let mut group = Group::new(part, &spans, Goal::Group);
    if group.factors.is_empty() {
        return Some(0);
    }
    let cuts = part.cuts.len();
    let mut pieces = pieces(part, &spans, &mut group.orbits);
    if let [(only, 1)] = pieces.as_slice() {
        let mut keyed: Vec<(usize, usize, V)> = Vec::with_capacity(only.len());
        for &v in only {
            let size = group.orbits.size(v as usize);
            if size > 1 && !barred[v as usize] {
                keyed.push((size, group.orbits.find(v as usize), v));
            }
        }
        keyed.sort_unstable();
        let orbits = keyed
            .chunk_by(|a, b| a.1 == b.1)
            .map(|orbit| orbit.iter().map(|&(_, _, v)| v).collect())
            .collect();
        let log_order = group.factors.iter().map(|&f| (f as f64).ln()).sum();
        stack.push(Open::Choice { spans, orbits, tried: 0, log_order, best: limit, cuts });
        return None;
    }

    // Where the pieces themselves are rigid, all copies but one must be held in place.
    let mut total = 0;
    let mut stuck = false;
    pieces.retain(|(piece, copies)| {
        // A piece meets every orbit of its vertices in exactly one place if it is rigid.
        let rigid = piece.iter().all(|&v| group.orbits.size(v as usize) == *copies);
        if rigid {
            total += copies - 1;
            stuck |= *copies > 1 && piece.iter().all(|&v| barred[v as usize]);
        }
        !rigid
    });
    if stuck || total >= limit {
        return Some(limit);
    }
    stack.push(Open::Sum { pieces, copies: 0, total, limit, cuts });
    None
}

/// Pieces that the group moves as a whole, with the number of images of each; pieces without any
/// moved vertex are left out. They are the connected components after replacing the edges between
/// two cells, or inside one, by the non-edges wherever the edges are the majority. That keeps the
/// group, and it also pulls apart complements of disconnected graphs.
fn pieces(part: &mut Partition, spans: &[Span], orbits: &mut Orbits) -> Vec<(Vec<V>, usize)> {
    let core = part.core;
    let n = part.order.len();
    let mut reached = vec![true; n];
    for &(from, len) in spans {
        for at in from as usize..(from + len) as usize {
            let v = part.order[at] as usize;
            reached[v] = part.len[part.cell[v] as usize] == 1;
        }
    }
    // `(least orbit root, vertices)`: images of a piece meet the same orbits, others do not.
    let mut found: Vec<(usize, Vec<V>)> = Vec::new();
    let mut adjacent = vec![V::MAX; n];
    let mut near: Vec<V> = Vec::new();
    for start in 0..n {
        if std::mem::replace(&mut reached[start], true) {
            continue;
        }
        let mut piece = vec![start as V];
        let mut head = 0;
        while head < piece.len() {
            let v = piece[head];
            head += 1;
            adjacent[v as usize] = v;
            for &w in core.nbrs(v as usize) {
                adjacent[w as usize] = v;
                let cell = part.cell[w as usize];
                if part.hits[cell as usize] == 0 {
                    near.push(cell);
                }
                part.hits[cell as usize] += 1;
            }
            for cell in near.drain(..) {
                let hits = std::mem::take(&mut part.hits[cell as usize]) as usize;
                let own = usize::from(part.cell[v as usize] == cell);
                let flipped = 2 * hits > part.len[cell as usize] as usize - own;
                for &w in part.members(cell) {
                    let joined = w != v && (adjacent[w as usize] == v) != flipped;
                    if joined && !std::mem::replace(&mut reached[w as usize], true) {
                        piece.push(w);
                    }
                }
            }
        }
        if piece.iter().all(|&v| orbits.size(v as usize) == 1) {
            continue;
        }
        let key = piece.iter().map(|&v| orbits.find(v as usize)).min().unwrap_or(0);
        found.push((key, piece));
    }
    found.sort_unstable();
    let mut out: Vec<(Vec<V>, usize)> = Vec::new();
    let mut last = None;
    for (key, piece) in found {
        match out.last_mut() {
            Some((_, copies)) if last == Some(key) => *copies += 1,
            _ => out.push((piece, 1)),
        }
        last = Some(key);
    }
    out
}
