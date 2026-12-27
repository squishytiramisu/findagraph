//! A structure as a composite of generators.
//!
//! Structures with a list of open vertices are the arrows of a monoidal category that is generated
//! by three things: a new isolated vertex, a cell on open vertices, and closing an open vertex so
//! that nothing more can attach to it. Every structure is a composite of generators, in many ways:
//! one for each order of its vertices. An algebra gives a meaning to each generator, and the laws
//! it obeys make the meaning of the composite independent of the order. The order only decides the
//! cost, which grows with the largest number of vertices open at once (the width).

use super::structure::Structure;

#[derive(Clone, Copy, Debug)]
pub enum Op {
    /// Open a vertex, in a new last slot.
    Vertex(u32),
    /// Attach a cell to the slots `cell_slots[from..to]`.
    Cell { id: u32, from: u32, to: u32 },
    /// Close the vertex in this slot. Later slots move down by one.
    Forget { slot: u8, vertex: u32 },
}

/// Operations up to and including one new vertex, its cells, and the vertices this closes.
#[derive(Clone, Debug)]
pub struct Step {
    pub ops: std::ops::Range<usize>,
    /// `classes[i] == classes[j]` if swapping the vertices now in slots `i` and `j` leaves
    /// everything that is still to come unchanged. Empty if no two slots share a class.
    pub classes: Vec<u8>,
}

#[derive(Clone, Debug)]
pub struct Term {
    pub ops: Vec<Op>,
    pub cell_slots: Vec<u8>,
    pub steps: Vec<Step>,
    /// Largest number of slots in use at once.
    pub width: usize,
}

/// Most slots a term can use.
pub const MAX_WIDTH: usize = 128;

impl Term {
    /// Compile a structure, in an order that keeps few vertices open. `None` if more than
    /// [`MAX_WIDTH`] would be open at once.
    pub fn new(s: &Structure) -> Option<Term> {
        let nbrs = s.neighbors();
        Self::with_order(s, &narrow_order(&nbrs)?)
    }

    /// Compile a structure with its vertices in the given order.
    pub fn with_order(s: &Structure, order: &[usize]) -> Option<Term> {
        let mut at = vec![0usize; s.n];
        for (i, &v) in order.iter().enumerate() {
            at[v] = i;
        }
        // A cell is attached when its last vertex opens. A vertex closes after its last cell.
        let mut cells_at = vec![Vec::new(); s.n];
        let mut closes_at: Vec<usize> = at.clone();
        let mut cells_of = vec![Vec::new(); s.n];
        for (id, c) in s.cells.iter().enumerate() {
            let last = c.ends.iter().map(|&v| at[v as usize]).max().unwrap_or(0);
            if let Some(list) = cells_at.get_mut(last) {
                list.push(id);
            }
            for (i, &v) in c.ends.iter().enumerate() {
                closes_at[v as usize] = closes_at[v as usize].max(last);
                if !c.ends[..i].contains(&v) {
                    cells_of[v as usize].push(id);
                }
            }
        }
        let mut open: Vec<usize> = Vec::new();
        let mut term = Term { ops: Vec::new(), cell_slots: Vec::new(), steps: Vec::new(), width: 0 };
        for (now, &v) in order.iter().enumerate() {
            let start = term.ops.len();
            open.push(v);
            term.width = term.width.max(open.len());
            if term.width > MAX_WIDTH {
                return None;
            }
            term.ops.push(Op::Vertex(v as u32));
            for &id in &cells_at[now] {
                let from = term.cell_slots.len() as u32;
                for &u in &s.cells[id].ends {
                    let slot = open.iter().position(|&w| w == u as usize)?;
                    term.cell_slots.push(slot as u8);
                }
                term.ops.push(Op::Cell { id: id as u32, from, to: term.cell_slots.len() as u32 });
            }
            let mut slot = 0;
            while slot < open.len() {
                if closes_at[open[slot]] <= now {
                    term.ops.push(Op::Forget { slot: slot as u8, vertex: open[slot] as u32 });
                    open.remove(slot);
                } else {
                    slot += 1;
                }
            }
            let classes = twin_classes(s, &open, &cells_of, |id| {
                s.cells[id].ends.iter().any(|&u| at[u as usize] > now)
            });
            term.steps.push(Step { ops: start..term.ops.len(), classes });
        }
        Some(term)
    }
}

/// Classes of open vertices whose cells still to come are the same apart from the vertex itself.
fn twin_classes(
    s: &Structure,
    open: &[usize],
    cells_of: &[Vec<usize>],
    to_come: impl Fn(usize) -> bool,
) -> Vec<u8> {
    let mut futures: Vec<Vec<(i64, usize, Vec<u32>)>> = Vec::with_capacity(open.len());
    for &v in open {
        let mut future: Vec<_> = cells_of[v]
            .iter()
            .filter(|&&id| to_come(id))
            .map(|&id| {
                let c = &s.cells[id];
                let place = if s.kind.oriented() { c.ends.iter().position(|&u| u as usize == v) } else { None };
                let others = c.ends.iter().copied().filter(|&u| u as usize != v).collect();
                (c.label, place.unwrap_or(0), others)
            })
            .collect();
        future.sort_unstable();
        futures.push(future);
    }
    let mut classes: Vec<u8> = Vec::with_capacity(open.len());
    let mut firsts: Vec<usize> = Vec::new();
    for i in 0..open.len() {
        let class = firsts.iter().position(|&j| futures[j] == futures[i]).unwrap_or(firsts.len());
        if class == firsts.len() {
            firsts.push(i);
        }
        classes.push(class as u8);
    }
    if firsts.len() == open.len() {
        classes.clear();
    }
    classes
}

/// A vertex order with few vertices open at any time. Exact minimization is NP-hard, so this takes
/// the best of several greedy orders. `None` if more than [`MAX_WIDTH`] stay open.
fn narrow_order(nbrs: &[Vec<usize>]) -> Option<Vec<usize>> {
    let n = nbrs.len();
    let mut order = Vec::with_capacity(n);
    let mut seen = vec![false; n];
    let mut state = Greedy { nbrs, placed: vec![false; n], ahead: nbrs.iter().map(Vec::len).collect() };
    for s in 0..n {
        if seen[s] {
            continue;
        }
        let mut comp = vec![s];
        seen[s] = true;
        let mut i = 0;
        while i < comp.len() {
            for &v in &nbrs[comp[i]] {
                if !std::mem::replace(&mut seen[v], true) {
                    comp.push(v);
                }
            }
            i += 1;
        }
        // The last vertex that a breadth-first search reaches is at one end of the component.
        let far = comp[comp.len() - 1];
        let mut starts = comp.clone();
        if comp.len() > 40 {
            starts.sort_by_key(|&v| nbrs[v].len());
            starts.truncate(4);
            starts.push(far);
        }
        let mut best: Option<(f64, Vec<usize>)> = None;
        for start in starts {
            let bound = best.as_ref().map_or(f64::INFINITY, |b| b.0);
            if let Some(found) = state.run(&comp, start, bound) {
                best = Some(found);
            }
        }
        order.append(&mut best?.1);
    }
    Some(order)
}

struct Greedy<'a> {
    nbrs: &'a [Vec<usize>],
    placed: Vec<bool>,
    /// Number of neighbors not placed yet.
    ahead: Vec<usize>,
}

impl Greedy<'_> {
    /// Place `comp` from `start` on. Returns the cost and the order if the cost is below `bound`.
    fn run(&mut self, comp: &[usize], start: usize, bound: f64) -> Option<(f64, Vec<usize>)> {
        let mut order = Vec::with_capacity(comp.len());
        let mut open = 0usize;
        let mut cost = 0.0;
        // Unplaced vertices next to a placed one. In a small component, any vertex may come next.
        let mut fringe: Vec<usize> = if comp.len() <= 40 { comp.to_vec() } else { Vec::new() };
        let mut queued: Vec<usize> = Vec::new();
        let mut in_fringe = std::collections::HashSet::new();
        let mut next = Some(start);
        while let Some(v) = next {
            let closing = self.closing(v);
            self.placed[v] = true;
            order.push(v);
            for &u in &self.nbrs[v] {
                self.ahead[u] -= 1;
                if comp.len() > 40 && !self.placed[u] && in_fringe.insert(u) {
                    queued.push(u);
                }
            }
            cost += 2f64.powi(open as i32 + 1);
            open = open + usize::from(self.ahead[v] > 0) - closing;
            if cost >= bound || open >= MAX_WIDTH {
                break;
            }
            fringe.append(&mut queued);
            fringe.retain(|&u| !self.placed[u]);
            next = fringe.iter().copied().min_by_key(|&u| {
                let behind = self.nbrs[u].len() - self.ahead[u];
                let grows = i64::from(self.ahead[u] > 0) - self.closing(u) as i64;
                (grows, std::cmp::Reverse(behind), self.ahead[u])
            });
        }
        for &v in &order {
            self.placed[v] = false;
            for &u in &self.nbrs[v] {
                self.ahead[u] += 1;
            }
        }
        (order.len() == comp.len() && cost < bound).then_some((cost, order))
    }

    /// Number of open vertices that placing `v` would close.
    fn closing(&self, v: usize) -> usize {
        self.nbrs[v].iter().filter(|&&u| self.placed[u] && self.ahead[u] == 1).count()
    }
}
