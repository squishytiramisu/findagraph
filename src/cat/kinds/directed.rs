//! Directed graphs: strong components, feedback arcs and acyclic colorings.

use super::super::fold::{Algebra, State};
use super::super::local::optimum_on;
use super::super::parameter::{Arg, Value};
use super::super::semiring::Minimize;
use super::super::structure::Structure;
use super::super::term::Term;
use super::{degrees, fewest_classes, narrow, num, pair};
use crate::graph::bits::Bits;
use crate::with_row_type;
use std::cmp::Reverse;

/// Linear orders of the vertices. The cost is the number of arcs that point backwards. A slot
/// holds the rank of its vertex among the open ones, so this optimizes but does not count.
pub struct Ranking;

impl Algebra for Ranking {
    fn vertex<const W: usize>(&self, s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        for rank in 0..s.len() as u16 {
            let mut t = s;
            t.slots_mut().iter_mut().filter(|x| **x >= rank).for_each(|x| *x += 1);
            t.set(s.last(), rank);
            emit(t, 0, 0);
        }
    }
    fn cell<const W: usize>(&self, s: State<W>, slots: &[u8], _: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, i64::from(s.get(slots[0] as usize) > s.get(slots[1] as usize)), 0);
    }
    fn forget<const W: usize>(&self, mut s: State<W>, slot: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let rank = s.get(slot);
        s.slots_mut().iter_mut().filter(|x| **x > rank).for_each(|x| *x -= 1);
        emit(s, 0, 0);
    }
}

/// Vertex sets of the strong components.
pub fn strong_components(s: &Structure) -> Vec<Vec<usize>> {
    let mut arcs = [vec![Vec::new(); s.n], vec![Vec::new(); s.n]];
    for c in &s.cells {
        let (u, v) = pair(c);
        arcs[0][u].push(v);
        arcs[1][v].push(u);
    }
    // Kosaraju: finish times forwards, then searches backwards from the last to finish.
    let mut finished = Vec::with_capacity(s.n);
    let mut seen = vec![false; s.n];
    let mut stack: Vec<(usize, usize)> = Vec::new();
    for root in 0..s.n {
        if std::mem::replace(&mut seen[root], true) {
            continue;
        }
        stack.push((root, 0));
        while let Some((u, i)) = stack.last_mut() {
            match arcs[0][*u].get(*i) {
                Some(&v) => {
                    *i += 1;
                    if !std::mem::replace(&mut seen[v], true) {
                        stack.push((v, 0));
                    }
                }
                None => {
                    finished.push(*u);
                    stack.pop();
                }
            }
        }
    }
    let mut out = Vec::new();
    for &root in finished.iter().rev() {
        if !std::mem::replace(&mut seen[root], false) {
            continue;
        }
        let mut comp = vec![root];
        let mut i = 0;
        while i < comp.len() {
            for &v in &arcs[1][comp[i]] {
                if std::mem::replace(&mut seen[v], false) {
                    comp.push(v);
                }
            }
            i += 1;
        }
        out.push(comp);
    }
    out
}

pub fn num_strong_components(s: &Structure, _: &[Arg]) -> Value {
    num(strong_components(s).len())
}

pub fn is_strongly_connected(s: &Structure, _: &[Arg]) -> Value {
    Value::Flag(strong_components(s).len() <= 1)
}

pub fn is_acyclic(s: &Structure, _: &[Arg]) -> Value {
    Value::Flag(strong_components(s).len() == s.n)
}

/// Number of pairs of vertices that are not joined by exactly one arc.
pub fn tournament_defects(s: &Structure) -> usize {
    let joined = s.underlying().cells.len();
    let twice = s.cells.len() - joined;
    s.n * s.n.saturating_sub(1) / 2 - joined + twice
}

pub fn is_tournament(s: &Structure, _: &[Arg]) -> Value {
    Value::Flag(tournament_defects(s) == 0)
}

/// Out-neighbors as rows of bits.
fn out_rows<B: Bits>(s: &Structure) -> Vec<B> {
    let mut out = vec![B::ZERO; s.n];
    for c in &s.cells {
        let (u, v) = pair(c);
        out[u] |= B::bit(v);
    }
    out
}

pub fn feedback_arc_number(s: &Structure, _: &[Arg]) -> Value {
    let mut sum = 0.0;
    for part in strong_components(s).iter().filter(|part| part.len() > 1) {
        let c = s.induced(part);
        let term = if c.n > 12 { narrow(&c, 8) } else { None };
        let value = match term {
            Some(term) => optimum_on(&Ranking, &Minimize, &c, &term, |x| x.0),
            None if c.n <= 27 => num(usize::from(feedback_table(&c))),
            None => match Term::new(&c) {
                Some(term) => optimum_on(&Ranking, &Minimize, &c, &term, |x| x.0),
                None => Value::TooLarge,
            },
        };
        match value {
            Value::Num(x) => sum += x,
            other => return other,
        }
    }
    Value::Num(sum)
}

/// Fewest backward arcs over all vertex orders, from the best value for each set of vertices that
/// can come first.
pub fn feedback_table(s: &Structure) -> u16 {
    let out: Vec<u32> = out_rows::<u128>(s).into_iter().map(|row| row as u32).collect();
    let mut best = vec![0u16; 1 << s.n];
    for set in 1..best.len() as u32 {
        let mut least = u16::MAX;
        let mut rest = set;
        while rest != 0 {
            let last = rest.trailing_zeros() as usize;
            rest &= rest - 1;
            let before = best[(set & !(1 << last)) as usize];
            least = least.min(before + (out[last] & set).count_ones() as u16);
        }
        best[set as usize] = least;
    }
    best[best.len() - 1]
}

pub fn dichromatic_number(s: &Structure, _: &[Arg]) -> Value {
    let largest = strong_components(s).iter().map(|part| dichromatic(&s.induced(part))).max();
    num(largest.unwrap_or(0))
}

fn dichromatic(s: &Structure) -> usize {
    with_row_type!(s.n, B => {
        let out = out_rows::<B>(s);
        let (outs, ins) = (degrees(s, 0), degrees(s, 1));
        let mut order: Vec<usize> = (0..s.n).collect();
        order.sort_by_key(|&v| Reverse(outs[v].min(ins[v])));
        fewest_classes(&order, |class: &B, v| {
            // Whether v reaches itself through the class.
            let mut reached = out[v] & *class;
            let mut todo = reached;
            while todo != B::ZERO {
                let u = todo.trailing_zeros() as usize;
                todo.clear_lowest();
                if out[u].has(v) {
                    return false;
                }
                let new = out[u] & *class & !reached;
                reached |= new;
                todo |= new;
            }
            true
        })
    })
}
