//! Parameters of directed, signed, weighted, edge-colored, multi-, hyper- and temporal graphs.
//!
//! Hard parameters on structures that a narrow [`Term`] can express are folds. On small dense
//! structures every term is wide, so those go to a search with a bound instead. Where a parameter
//! is another one of a construction, it is computed that way: see [`conflicts_of_signs`] and
//! [`with_times`].

use super::fold::{fold, fold_term, Algebra, State, MAX_TABLE_BYTES};
use super::parameter::{Arg, Cost, Parameter, Value};
use super::semiring::{Decide, Interpretation, Maximize, Minimize};
use super::structure::{Cell, Kind, Structure};
use super::term::Term;
use crate::bits::Bits;
use crate::graph::check_vertex_count;
use crate::with_row_type;
use crate::witness::independence_number;
use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap, HashMap};

// Algebras

/// Splits of the vertices into two sides. An edge costs `same(label)` or `across(label)`.
struct Split {
    same: fn(i64) -> i64,
    across: fn(i64) -> i64,
}

impl Algebra for Split {
    fn vertex<const W: usize>(&self, mut s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
        s.set(s.last(), 1);
        emit(s, 0, 1);
    }
    fn cell<const W: usize>(&self, s: State<W>, slots: &[u8], label: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let together = s.get(slots[0] as usize) == s.get(slots[1] as usize);
        emit(s, if together { (self.same)(label) } else { (self.across)(label) }, 0);
    }
    fn forget<const W: usize>(&self, s: State<W>, _: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
    }
}

/// The edges that a split of the vertices of a signed graph frustrates.
const FRUSTRATED: Split = Split { same: |sign| i64::from(sign < 0), across: |sign| i64::from(sign > 0) };

/// Vertex sets whose removal balances a signed graph, with the sides of the vertices left. The cost
/// is the number removed.
struct Balancing;

const REMOVED: u16 = 2;

impl Algebra for Balancing {
    fn vertex<const W: usize>(&self, mut s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
        s.set(s.last(), 1);
        emit(s, 0, 0);
        s.set(s.last(), REMOVED);
        emit(s, 1, 1);
    }
    fn cell<const W: usize>(&self, s: State<W>, slots: &[u8], label: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let (x, y) = (s.get(slots[0] as usize), s.get(slots[1] as usize));
        if x == REMOVED || y == REMOVED || (x == y) == (label > 0) {
            emit(s, 0, 0);
        }
    }
    fn forget<const W: usize>(&self, s: State<W>, _: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
    }
}

/// Sets of pairwise disjoint cells. The cost is their total weight, or their number.
struct Packing {
    weighted: bool,
}

impl Algebra for Packing {
    const BRANCHING: bool = true;

    fn vertex<const W: usize>(&self, s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
    }
    fn cell<const W: usize>(&self, mut s: State<W>, slots: &[u8], label: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
        if slots.iter().all(|&x| s.get(x as usize) == 0) {
            slots.iter().for_each(|&x| s.set(x as usize, 1));
            emit(s, if self.weighted { label } else { 1 }, 1);
        }
    }
    fn forget<const W: usize>(&self, s: State<W>, _: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
    }
}

/// Vertex sets that meet every cell. The cost is the size.
struct Transversal;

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

/// Colorings with at most this many colors in which no cell on two or more vertices has one color
/// only. Color names are forgotten, so this decides but does not count.
struct WeakColoring(usize);

impl Algebra for WeakColoring {
    const BLOCKS: bool = true;

    fn vertex<const W: usize>(&self, mut s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let mut seen = [false; 256];
        let mut colors = 0;
        for i in 0..s.last() {
            let b = s.block(i);
            if !std::mem::replace(&mut seen[b as usize], true) {
                colors += 1;
                s.set_block(s.last(), b);
                emit(s, 0, 0);
            }
        }
        if colors < self.0 {
            s.set_block(s.last(), 0);
            s.set_block(s.last(), s.fresh_block());
            emit(s, 0, 0);
        }
    }
    fn cell<const W: usize>(&self, s: State<W>, slots: &[u8], _: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        let first = s.block(slots[0] as usize);
        if slots.len() == 1 || slots.iter().any(|&x| s.block(x as usize) != first) {
            emit(s, 0, 0);
        }
    }
    fn forget<const W: usize>(&self, s: State<W>, _: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
    }
}

/// Linear orders of the vertices. The cost is the number of arcs that point backwards. A slot
/// holds the rank of its vertex among the open ones, so this optimizes but does not count.
struct Ranking;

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

/// Cycles through every vertex. The cost is the total weight.
///
/// The chosen edges form paths. A slot is untouched (0), inside a path, or the end of one, and the
/// two ends of a path share a block.
struct Tour;

const INSIDE: u16 = 1 << 8;

impl Algebra for Tour {
    const BLOCKS: bool = true;
    const BRANCHING: bool = true;

    fn vertex<const W: usize>(&self, s: State<W>, emit: &mut impl FnMut(State<W>, i64, u8)) {
        // `extra` is 1 once the cycle is closed.
        if s.extra == 0 {
            emit(s, 0, 0);
        }
    }
    fn cell<const W: usize>(&self, mut s: State<W>, slots: &[u8], label: i64, emit: &mut impl FnMut(State<W>, i64, u8)) {
        emit(s, 0, 0);
        let (a, b) = (slots[0] as usize, slots[1] as usize);
        let (x, y) = (s.get(a), s.get(b));
        if x == INSIDE || y == INSIDE {
            return;
        }
        match (x, y) {
            (0, 0) => {
                let path = u16::from(s.fresh_block());
                s.set(a, path);
                s.set(b, path);
            }
            (0, path) => {
                s.set(a, path);
                s.set(b, INSIDE);
            }
            (path, 0) => {
                s.set(b, path);
                s.set(a, INSIDE);
            }
            _ => {
                s.set(a, INSIDE);
                s.set(b, INSIDE);
                if x != y {
                    s.union(x as u8, y as u8);
                } else if s.slots().iter().all(|&z| z == INSIDE) {
                    s.extra = 1;
                } else {
                    return;
                }
            }
        }
        emit(s, label, 1);
    }
    fn forget<const W: usize>(&self, s: State<W>, slot: usize, emit: &mut impl FnMut(State<W>, i64, u8)) {
        if s.get(slot) == INSIDE {
            emit(s, 0, 0);
        }
    }
}

// Shared helpers

fn num(x: usize) -> Value {
    Value::Num(x as f64)
}

/// The best cost over all solutions; undefined if there is none.
fn optimum<A: Algebra, I: Interpretation>(
    algebra: &A,
    goal: &I,
    s: &Structure,
    term: &Term,
    cost: impl Fn(&I::Value) -> i64,
) -> Value {
    match fold_term(algebra, goal, s, term) {
        Err(e) => e.into(),
        Ok(table) => table.values().next_back().map_or(Value::Undefined, |x| Value::Num(cost(x) as f64)),
    }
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

// Directed graphs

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

fn num_strong_components(s: &Structure, _: &[Arg]) -> Value {
    num(strong_components(s).len())
}

fn is_strongly_connected(s: &Structure, _: &[Arg]) -> Value {
    Value::Flag(strong_components(s).len() <= 1)
}

fn is_acyclic(s: &Structure, _: &[Arg]) -> Value {
    Value::Flag(strong_components(s).len() == s.n)
}

/// Number of pairs of vertices that are not joined by exactly one arc.
pub fn tournament_defects(s: &Structure) -> usize {
    let joined = s.underlying().cells.len();
    let twice = s.cells.len() - joined;
    s.n * s.n.saturating_sub(1) / 2 - joined + twice
}

fn is_tournament(s: &Structure, _: &[Arg]) -> Value {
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

fn feedback_arc_number(s: &Structure, _: &[Arg]) -> Value {
    let mut sum = 0.0;
    for part in strong_components(s).iter().filter(|part| part.len() > 1) {
        let c = s.induced(part);
        let term = if c.n > 12 { narrow(&c, 8) } else { None };
        let value = match term {
            Some(term) => optimum(&Ranking, &Minimize, &c, &term, |x| x.0),
            None if c.n <= 27 => num(usize::from(feedback_table(&c))),
            None => match fold(&Ranking, &Minimize, &c) {
                Err(e) => e.into(),
                Ok(table) => Value::Num(table[&0].0 as f64),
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
fn feedback_table(s: &Structure) -> u16 {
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

fn dichromatic_number(s: &Structure, _: &[Arg]) -> Value {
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

// Weighted graphs

fn min_spanning_tree_weight(s: &Structure, _: &[Arg]) -> Value {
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

fn weighted_diameter(s: &Structure, _: &[Arg]) -> Value {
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
fn global_min_cut(s: &Structure, _: &[Arg]) -> Value {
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

fn max_weight_matching(s: &Structure, _: &[Arg]) -> Value {
    total(s, |c| {
        if Blossoms::fits(c.n) {
            let edges = c.cells.iter().map(|e| (pair(e).0, pair(e).1, i128::from(e.label)));
            return Value::Num(Blossoms::new(c.n, edges).solve() as f64);
        }
        match fold(&Packing { weighted: true }, &Maximize, c) {
            Err(e) => e.into(),
            Ok(table) => Value::Num(table[&0].0 as f64),
        }
    })
}

/// Edge between two nodes, remembered by the vertices it joins.
#[derive(Clone, Copy, Default)]
struct Link {
    from: usize,
    to: usize,
    weight: i128,
}

#[derive(Clone, Copy, PartialEq)]
enum Layer {
    Free,
    Outer,
    Inner,
}

/// Edmonds' maximum weight matching by the primal-dual method, in O(n^3).
///
/// Nodes are the vertices 1 to `n` and, above them, blossoms: odd cycles contracted to one node,
/// possibly nested. 0 means "none". Only edges of positive weight are used.
struct Blossoms {
    n: usize,
    /// Number of nodes that have been in use.
    nodes: usize,
    side: usize,
    /// Cheapest edge between any two nodes.
    links: Vec<Link>,
    /// Dual values, doubled so that they stay whole.
    dual: Vec<i128>,
    mate: Vec<usize>,
    slack: Vec<usize>,
    /// The outermost node that holds each node.
    top: Vec<usize>,
    parent: Vec<usize>,
    layer: Vec<Layer>,
    /// The nodes on the cycle of each blossom, starting with its base.
    cycle: Vec<Vec<usize>>,
    /// `inside[b * side + v]` is the node on the cycle of `b` that holds the vertex `v`.
    inside: Vec<u32>,
    queue: std::collections::VecDeque<usize>,
}

impl Blossoms {
    fn side(n: usize) -> usize {
        n + n / 2 + 2
    }

    fn fits(n: usize) -> bool {
        square_fits::<(Link, u32)>(Self::side(n))
    }

    fn new(n: usize, edges: impl Iterator<Item = (usize, usize, i128)>) -> Self {
        let side = Self::side(n);
        let mut links = vec![Link::default(); side * side];
        for u in 1..=n {
            for v in 1..=n {
                links[u * side + v] = Link { from: u, to: v, weight: 0 };
            }
        }
        for (u, v, weight) in edges.filter(|e| e.2 > 0) {
            links[(u + 1) * side + v + 1].weight = weight;
            links[(v + 1) * side + u + 1].weight = weight;
        }
        let largest = links.iter().map(|l| l.weight).max().unwrap_or(0);
        let mut inside = vec![0; side * side];
        (1..=n).for_each(|v| inside[v * side + v] = v as u32);
        let mut dual = vec![0; side];
        dual[1..=n].fill(largest);
        Blossoms {
            n,
            nodes: n,
            side,
            links,
            dual,
            mate: vec![0; side],
            slack: vec![0; side],
            top: (0..side).map(|x| if x <= n { x } else { 0 }).collect(),
            parent: vec![0; side],
            layer: vec![Layer::Free; side],
            cycle: vec![Vec::new(); side],
            inside,
            queue: Default::default(),
        }
    }

    /// Weight of a maximum weight matching.
    fn solve(mut self) -> i128 {
        while self.phase() {}
        (1..=self.n).filter(|&v| self.mate[v] > v).map(|v| self.link(v, self.mate[v]).weight).sum()
    }

    fn link(&self, u: usize, v: usize) -> Link {
        self.links[u * self.side + v]
    }

    /// How far the edge is from being tight.
    fn gap(&self, l: Link) -> i128 {
        self.dual[l.from] + self.dual[l.to] - 2 * self.link(l.from, l.to).weight
    }

    fn offer_slack(&mut self, u: usize, x: usize) {
        if self.slack[x] == 0 || self.gap(self.link(u, x)) < self.gap(self.link(self.slack[x], x)) {
            self.slack[x] = u;
        }
    }

    fn reset_slack(&mut self, x: usize) {
        self.slack[x] = 0;
        for u in 1..=self.n {
            if self.link(u, x).weight > 0 && self.top[u] != x && self.layer[self.top[u]] == Layer::Outer {
                self.offer_slack(u, x);
            }
        }
    }

    /// Every vertex inside a node.
    fn vertices(&self, x: usize) -> Vec<usize> {
        let mut out = vec![x];
        let mut i = 0;
        while i < out.len() {
            if out[i] > self.n {
                let blossom = out.swap_remove(i);
                out.extend(&self.cycle[blossom]);
            } else {
                i += 1;
            }
        }
        out
    }

    fn enqueue(&mut self, x: usize) {
        let vertices = self.vertices(x);
        self.queue.extend(vertices);
    }

    fn set_top(&mut self, x: usize, top: usize) {
        let mut todo = vec![x];
        while let Some(y) = todo.pop() {
            self.top[y] = top;
            if y > self.n {
                todo.extend(&self.cycle[y]);
            }
        }
    }

    /// Position of `x` on the cycle of `b`, which is turned around if needed to make it even.
    fn even_position(&mut self, b: usize, x: usize) -> usize {
        let cycle = &mut self.cycle[b];
        let at = cycle.iter().position(|&y| y == x).unwrap_or(0);
        if at % 2 == 0 {
            return at;
        }
        cycle[1..].reverse();
        cycle.len() - at
    }

    /// Match node `u` along its edge to `v`, and rotate the blossoms inside `u` to fit.
    fn set_mate(&mut self, u: usize, v: usize) {
        let mut todo = vec![(u, v)];
        while let Some((u, v)) = todo.pop() {
            let link = self.link(u, v);
            self.mate[u] = link.to;
            if u <= self.n {
                continue;
            }
            let entry = self.inside[u * self.side + link.from] as usize;
            let at = self.even_position(u, entry);
            for i in 0..at {
                todo.push((self.cycle[u][i], self.cycle[u][i ^ 1]));
            }
            todo.push((entry, v));
            self.cycle[u].rotate_left(at);
        }
    }

    /// Flip the alternating path that starts with the edge from `u` to `v` and leads to the root.
    fn augment(&mut self, mut u: usize, mut v: usize) {
        loop {
            let next = self.top[self.mate[u]];
            self.set_mate(u, v);
            if next == 0 {
                return;
            }
            let above = self.top[self.parent[next]];
            self.set_mate(next, above);
            (u, v) = (above, next);
        }
    }

    /// The outer nodes from `x` to the root of its tree.
    fn path_to_root(&self, mut x: usize) -> Vec<usize> {
        let mut out = vec![x];
        while self.mate[x] != 0 {
            x = self.top[self.parent[self.top[self.mate[x]]]];
            out.push(x);
        }
        out
    }

    fn contract(&mut self, u: usize, base: usize, v: usize) {
        let b = (self.n + 1..=self.nodes).find(|&b| self.top[b] == 0).unwrap_or(self.nodes + 1);
        self.nodes = self.nodes.max(b);
        self.dual[b] = 0;
        self.layer[b] = Layer::Outer;
        self.mate[b] = self.mate[base];
        let mut cycle = vec![base];
        for start in [u, v] {
            let mut x = start;
            while x != base {
                let y = self.top[self.mate[x]];
                cycle.push(x);
                cycle.push(y);
                self.enqueue(y);
                x = self.top[self.parent[y]];
            }
            if start == u {
                cycle[1..].reverse();
            }
        }
        self.cycle[b] = cycle.clone();
        self.set_top(b, b);
        for x in 1..=self.nodes {
            self.links[b * self.side + x].weight = 0;
            self.links[x * self.side + b].weight = 0;
        }
        self.inside[b * self.side..(b + 1) * self.side].fill(0);
        for c in cycle {
            for x in 1..=self.nodes {
                let new = self.link(c, x);
                if new.weight > 0 && (self.link(b, x).weight == 0 || self.gap(new) < self.gap(self.link(b, x))) {
                    self.links[b * self.side + x] = new;
                    self.links[x * self.side + b] = self.link(x, c);
                }
            }
            for x in 1..=self.n {
                if self.inside[c * self.side + x] != 0 {
                    self.inside[b * self.side + x] = c as u32;
                }
            }
        }
        self.reset_slack(b);
    }

    fn expand(&mut self, b: usize) {
        for c in self.cycle[b].clone() {
            self.set_top(c, c);
        }
        let entry = self.inside[b * self.side + self.link(b, self.parent[b]).from] as usize;
        let at = self.even_position(b, entry);
        let cycle = std::mem::take(&mut self.cycle[b]);
        for i in (0..at).step_by(2) {
            let (inner, outer) = (cycle[i], cycle[i + 1]);
            self.parent[inner] = self.link(outer, inner).from;
            self.layer[inner] = Layer::Inner;
            self.layer[outer] = Layer::Outer;
            self.slack[inner] = 0;
            self.reset_slack(outer);
            self.enqueue(outer);
        }
        self.layer[entry] = Layer::Inner;
        self.parent[entry] = self.parent[b];
        for &c in &cycle[at + 1..] {
            self.layer[c] = Layer::Free;
            self.reset_slack(c);
        }
        self.top[b] = 0;
    }

    /// Use a tight edge from an outer node. Returns whether the matching grew.
    fn use_tight(&mut self, l: Link) -> bool {
        let (u, v) = (self.top[l.from], self.top[l.to]);
        match self.layer[v] {
            Layer::Free => {
                self.parent[v] = l.from;
                self.layer[v] = Layer::Inner;
                let next = self.top[self.mate[v]];
                self.slack[v] = 0;
                self.slack[next] = 0;
                self.layer[next] = Layer::Outer;
                self.enqueue(next);
            }
            Layer::Outer => {
                let (a, b) = (self.path_to_root(u), self.path_to_root(v));
                match a.iter().find(|x| b.contains(x)) {
                    Some(&base) => self.contract(u, base, v),
                    None => {
                        self.augment(u, v);
                        self.augment(v, u);
                        return true;
                    }
                }
            }
            Layer::Inner => {}
        }
        false
    }

    /// Grow alternating trees from the free nodes until one more edge can be matched. False if the
    /// matching is already as heavy as possible.
    fn phase(&mut self) -> bool {
        self.layer.fill(Layer::Free);
        self.slack.fill(0);
        self.queue.clear();
        for x in 1..=self.nodes {
            if self.top[x] == x && self.mate[x] == 0 {
                self.parent[x] = 0;
                self.layer[x] = Layer::Outer;
                self.enqueue(x);
            }
        }
        if self.queue.is_empty() {
            return false;
        }
        loop {
            while let Some(u) = self.queue.pop_front() {
                if self.layer[self.top[u]] == Layer::Inner {
                    continue;
                }
                for v in 1..=self.n {
                    let l = self.link(u, v);
                    if l.weight == 0 || self.top[u] == self.top[v] {
                        continue;
                    }
                    if self.gap(l) > 0 {
                        self.offer_slack(u, self.top[v]);
                    } else if self.use_tight(l) {
                        return true;
                    }
                }
            }
            if !self.adjust_duals() {
                return false;
            }
            for x in 1..=self.nodes {
                let u = self.slack[x];
                if self.top[x] == x && u != 0 && self.top[u] != x {
                    let l = self.link(u, x);
                    if self.gap(l) == 0 && self.use_tight(l) {
                        return true;
                    }
                }
            }
            for b in self.n + 1..=self.nodes {
                if self.top[b] == b && self.layer[b] == Layer::Inner && self.dual[b] == 0 {
                    self.expand(b);
                }
            }
        }
    }

    /// Move the dual values as far as they go. False if a free vertex would become worthless.
    fn adjust_duals(&mut self) -> bool {
        let blossoms = self.n + 1..=self.nodes;
        let mut step = i128::MAX;
        for b in blossoms.clone().filter(|&b| self.top[b] == b && self.layer[b] == Layer::Inner) {
            step = step.min(self.dual[b] / 2);
        }
        for x in (1..=self.nodes).filter(|&x| self.top[x] == x && self.slack[x] != 0) {
            let gap = self.gap(self.link(self.slack[x], x));
            match self.layer[x] {
                Layer::Free => step = step.min(gap),
                Layer::Outer => step = step.min(gap / 2),
                Layer::Inner => {}
            }
        }
        if (1..=self.n).any(|u| self.layer[self.top[u]] == Layer::Outer && self.dual[u] <= step) {
            return false;
        }
        for u in 1..=self.n {
            match self.layer[self.top[u]] {
                Layer::Outer => self.dual[u] -= step,
                Layer::Inner => self.dual[u] += step,
                Layer::Free => {}
            }
        }
        for b in blossoms.filter(|&b| self.top[b] == b) {
            match self.layer[b] {
                Layer::Outer => self.dual[b] += 2 * step,
                Layer::Inner => self.dual[b] -= 2 * step,
                Layer::Free => {}
            }
        }
        true
    }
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

fn has_negative_cycle(s: &Structure, _: &[Arg]) -> Value {
    if s.cells.iter().all(|c| c.label >= 0) {
        return Value::Flag(false);
    }
    lightest_even_set(s).map_or(Value::TooLarge, |x| Value::Flag(x < 0))
}

fn shortest_hamiltonian_cycle(s: &Structure, _: &[Arg]) -> Value {
    if s.n < 3 || s.components().len() > 1 {
        return Value::Undefined;
    }
    if let Some(term) = narrow(s, 9) {
        return optimum(&Tour, &Minimize, s, &term, |x| x.0);
    }
    if !square_fits::<(i64, i64)>(s.n) {
        return Value::TooLarge;
    }
    TourSearch::new(s).solve().map_or(Value::Undefined, |x| Value::Num(x as f64))
}

/// Held and Karp's branch and bound for the cheapest Hamiltonian cycle.
///
/// A cycle through every vertex is a spanning tree of the vertices other than 0, plus two edges at
/// 0, in which every degree is 2. Dropping the last condition gives a bound that is quick to
/// compute, and a price per vertex on degrees above 2 makes it nearly tight. All numbers are
/// whole, so no rounding can cut off the best cycle.
struct TourSearch {
    n: usize,
    /// Scaled weights, all at least 0; `NONE` where there is no edge.
    cost: Vec<i64>,
    /// Subtracted from the weight of every edge.
    shift: i64,
    /// Scaled weight of the best cycle so far. Before there is one, more than any cycle can weigh,
    /// so that a bound above it proves that there is none.
    best: i64,
    found: bool,
}

const NONE: i64 = i64::MAX;
/// Scale of the prices, so that they can be finer than the weights.
const SCALE: i64 = 256;
/// Weight reduction that puts an edge before all others.
const FORCED: i64 = 1 << 60;

/// A part of the search: edges that must or must not be used, and the prices found so far.
struct Branch {
    fixed: Vec<(usize, usize, bool)>,
    price: Vec<i64>,
}

#[derive(Clone, Copy, PartialEq)]
enum Use {
    Open,
    Must,
    Never,
}

impl TourSearch {
    fn new(s: &Structure) -> Self {
        let n = s.n;
        let shift = s.cells.iter().map(|c| c.label).min().unwrap_or(0);
        let mut cost = vec![NONE; n * n];
        for c in &s.cells {
            let (u, v) = pair(c);
            cost[u * n + v] = (c.label - shift) * SCALE;
            cost[v * n + u] = cost[u * n + v];
        }
        let largest = cost.iter().filter(|&&c| c != NONE).max().map_or(0, |&c| c);
        TourSearch { n, cost, shift, best: largest * n as i64 + SCALE, found: false }
    }

    fn solve(mut self) -> Option<i64> {
        self.guess();
        let mut stack = vec![Branch { fixed: Vec::new(), price: vec![0; self.n] }];
        while let Some(branch) = stack.pop() {
            self.explore(branch, &mut stack);
        }
        self.found.then(|| self.best / SCALE + self.shift * self.n as i64)
    }

    /// Improve nearest-neighbor tours by reversing stretches, for a first good cycle.
    fn guess(&mut self) {
        let n = self.n;
        // Missing edges are allowed at a price that a good cycle avoids.
        let missing = self.cost.iter().filter(|&&c| c != NONE).max().map_or(1, |&c| c * 4 + SCALE);
        let at = |u: usize, v: usize| if self.cost[u * n + v] == NONE { missing } else { self.cost[u * n + v] };
        let mut best = None;
        for start in 0..n.min(8) {
            let mut tour = vec![start];
            let mut left: Vec<usize> = (0..n).filter(|&v| v != start).collect();
            while !left.is_empty() {
                let u = tour[tour.len() - 1];
                let i = (0..left.len()).min_by_key(|&i| at(u, left[i])).unwrap_or(0);
                tour.push(left.swap_remove(i));
            }
            let mut improved = true;
            while improved {
                improved = false;
                for i in 0..n - 1 {
                    for j in i + 2..n {
                        let (a, b, c, d) = (tour[i], tour[i + 1], tour[j], tour[(j + 1) % n]);
                        if a != d && at(a, c) + at(b, d) < at(a, b) + at(c, d) {
                            tour[i + 1..=j].reverse();
                            improved = true;
                        }
                    }
                }
            }
            let edges = || (0..n).map(|i| (tour[i], tour[(i + 1) % n]));
            if edges().all(|(u, v)| self.cost[u * n + v] != NONE) {
                let length = edges().map(|(u, v)| at(u, v)).sum();
                best = Some(best.map_or(length, |b: i64| b.min(length)));
            }
        }
        if let Some(best) = best {
            self.best = best;
            self.found = true;
        }
    }

    /// What the fixed edges imply for the others: two edges per vertex, no more and no less.
    fn propagate(&self, fixed: &[(usize, usize, bool)]) -> Option<Vec<Use>> {
        let n = self.n;
        let mut state: Vec<Use> =
            self.cost.iter().map(|&c| if c == NONE { Use::Never } else { Use::Open }).collect();
        for &(u, v, used) in fixed {
            let to = if used { Use::Must } else { Use::Never };
            state[u * n + v] = to;
            state[v * n + u] = to;
        }
        let mut todo: Vec<usize> = (0..n).collect();
        while let Some(u) = todo.pop() {
            let row = &state[u * n..(u + 1) * n];
            let must = row.iter().filter(|&&x| x == Use::Must).count();
            let open = row.iter().filter(|&&x| x == Use::Open).count();
            if must > 2 || must + open < 2 {
                return None;
            }
            let to = match (must, must + open) {
                (_, _) if open == 0 => continue,
                (2, _) => Use::Never,
                (_, 2) => Use::Must,
                _ => continue,
            };
            for v in 0..n {
                if state[u * n + v] == Use::Open {
                    state[u * n + v] = to;
                    state[v * n + u] = to;
                    todo.push(v);
                }
            }
        }
        Some(state)
    }

    /// Whether no cycle of scaled weight at least `bound` beats the best one.
    fn hopeless(&self, bound: i64) -> bool {
        bound > self.best - SCALE
    }

    fn explore(&mut self, branch: Branch, stack: &mut Vec<Branch>) {
        let n = self.n;
        let Some(state) = self.propagate(&branch.fixed) else { return };
        let required = state.iter().filter(|&&x| x == Use::Must).count() / 2;
        let mut price = branch.price;
        // The best bound, with its prices and tree.
        let mut top = (i64::MIN, Vec::new(), Vec::new());
        let rounds = if branch.fixed.is_empty() { 40 + 4 * n } else { 12 + n / 2 };
        for round in 0..rounds {
            let Some(tree) = self.one_tree(&state, &price) else { return };
            if tree.iter().filter(|&&(u, v)| state[u * n + v] == Use::Must).count() < required {
                // The required edges close a cycle too early.
                return;
            }
            let mut degree = vec![0i64; n];
            tree.iter().for_each(|&(u, v)| {
                degree[u] += 1;
                degree[v] += 1;
            });
            let real: i64 = tree.iter().map(|&(u, v)| self.cost[u * n + v]).sum();
            let bound = real + (0..n).map(|v| price[v] * (degree[v] - 2)).sum::<i64>();
            if self.hopeless(bound) {
                return;
            }
            let excess: i64 = degree.iter().map(|d| (d - 2) * (d - 2)).sum();
            if excess == 0 {
                self.best = real;
                self.found = true;
                return;
            }
            let gap = (self.best - bound) as f64;
            let step = 2.0 * (1.0 - round as f64 / rounds as f64) * gap / excess as f64;
            if bound > top.0 {
                top = (bound, price.clone(), tree);
            }
            let step = step as i64;
            if step == 0 {
                break;
            }
            for v in 0..n {
                price[v] = (price[v] + step * (degree[v] - 2)).clamp(-(1 << 48), 1 << 48);
            }
        }
        let (_, price, tree) = top;
        let mut degree = vec![0usize; n];
        tree.iter().for_each(|&(u, v)| {
            degree[u] += 1;
            degree[v] += 1;
        });
        // Some vertex has degree 3 or more. At most one of its tree edges is required, or the
        // others would be ruled out.
        let Some(v) = (0..n).filter(|&v| degree[v] > 2).min_by_key(|&v| degree[v]) else { return };
        let mut open = tree.iter().copied().filter(|&(a, b)| (a == v || b == v) && state[a * n + b] == Use::Open);
        let (Some(e), Some(f)) = (open.next(), open.next()) else { return };
        for choice in [vec![(e, false)], vec![(e, true), (f, false)], vec![(e, true), (f, true)]] {
            let mut fixed = branch.fixed.clone();
            fixed.extend(choice.into_iter().map(|((a, b), used)| (a, b, used)));
            stack.push(Branch { fixed, price: price.clone() });
        }
    }

    /// The cheapest spanning tree on the vertices other than 0, and the two cheapest edges at 0.
    fn one_tree(&self, state: &[Use], price: &[i64]) -> Option<Vec<(usize, usize)>> {
        let n = self.n;
        let key = |u: usize, v: usize| match state[u * n + v] {
            Use::Never => NONE,
            Use::Open => self.cost[u * n + v] + price[u] + price[v],
            Use::Must => self.cost[u * n + v] + price[u] + price[v] - FORCED,
        };
        let mut near = vec![(NONE, 0usize); n];
        let mut left: Vec<usize> = (2..n).collect();
        let mut tree = Vec::with_capacity(n);
        let mut last = 1;
        while !left.is_empty() {
            let mut pick = 0;
            for (i, &v) in left.iter().enumerate() {
                let k = key(last, v);
                if k < near[v].0 {
                    near[v] = (k, last);
                }
                if near[v].0 < near[left[pick]].0 {
                    pick = i;
                }
            }
            last = left.swap_remove(pick);
            if near[last].0 == NONE {
                return None;
            }
            tree.push((near[last].1, last));
        }
        let mut ends: Vec<(i64, usize)> = (1..n).map(|v| (key(0, v), v)).filter(|x| x.0 != NONE).collect();
        ends.sort_unstable();
        tree.extend([(0, ends.first()?.1), (0, ends.get(1)?.1)]);
        Some(tree)
    }
}

// Signed graphs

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

fn is_balanced(s: &Structure, _: &[Arg]) -> Value {
    Value::Flag(forest_frustration(s) == 0)
}

fn num_unbalanced_triangles(s: &Structure, _: &[Arg]) -> Value {
    num(count_triangles(s, |a, b, c| a * b * c < 0))
}

fn frustration_index(s: &Structure, _: &[Arg]) -> Value {
    total(s, |c| match narrow_for_size(c, 13) {
        Some(term) => optimum(&FRUSTRATED, &Minimize, c, &term, |x| x.0),
        None => num(least_frustration(c)),
    })
}

/// Russian doll search for the frustration index: the values for the last vertices alone, found
/// first, bound what the search for more vertices can still save.
fn least_frustration(s: &Structure) -> usize {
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
fn conflicts_of_signs(s: &Structure) -> Structure {
    let n = s.n;
    let edges = s.cells.iter().flat_map(|c| {
        let (u, v) = pair(c);
        if c.label > 0 { [(u, v + n), (u + n, v)] } else { [(u, v), (u + n, v + n)] }
    });
    Structure::simple(2 * n, edges.chain((0..n).map(|v| (v, v + n))))
}

fn frustration_number(s: &Structure, _: &[Arg]) -> Value {
    total(s, |c| {
        if let Some(term) = narrow_for_size(c, 9) {
            return optimum(&Balancing, &Minimize, c, &term, |x| x.0);
        }
        let conflicts = conflicts_of_signs(c);
        if check_vertex_count(conflicts.n).is_err() {
            return Value::TooLarge;
        }
        with_row_type!(conflicts.n, B => num(c.n - independence_number(&conflicts.to_graph::<B>())))
    })
}

// Edge-colored graphs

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

// Multigraphs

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

// Hypergraphs

fn rank(s: &Structure, _: &[Arg]) -> Value {
    num(s.cells.iter().map(|c| c.ends.len()).max().unwrap_or(0))
}

fn corank(s: &Structure, _: &[Arg]) -> Value {
    num(s.cells.iter().map(|c| c.ends.len()).min().unwrap_or(0))
}

fn hyperedges_at(s: &Structure) -> Vec<usize> {
    let mut out = vec![0; s.n];
    s.cells.iter().flat_map(|c| &c.ends).for_each(|&v| out[v as usize] += 1);
    out
}

fn max_degree(s: &Structure, _: &[Arg]) -> Value {
    num(hyperedges_at(s).into_iter().max().unwrap_or(0))
}

fn transversal_number(s: &Structure, _: &[Arg]) -> Value {
    total(s, |c| match narrow_for_size(c, 12) {
        Some(term) => optimum(&Transversal, &Minimize, c, &term, |x| x.0),
        None => with_row_type!(c.n, B => num(fewest_hitting::<B>(c))),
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

fn fewest_hitting<B: Bits>(s: &Structure) -> usize {
    let edges = edge_sets::<B>(s);
    let mut best = s.n;
    // Vertices in the set, and vertices kept out of it.
    let mut stack = vec![(B::ZERO, B::ZERO)];
    while let Some((chosen, banned)) = stack.pop() {
        let size = chosen.count_ones() as usize;
        let mut left: Vec<B> = edges.iter().filter(|&&e| e & chosen == B::ZERO).map(|&e| e & !banned).collect();
        if left.is_empty() {
            best = best.min(size);
            continue;
        }
        left.sort_by_key(|e| e.count_ones());
        if left[0] == B::ZERO {
            continue;
        }
        // Disjoint hyperedges need a vertex each.
        let (mut covered, mut disjoint) = (B::ZERO, 0);
        for &e in left.iter().filter(|_| size + 1 < best) {
            if e & covered == B::ZERO {
                covered |= e;
                disjoint += 1;
            }
        }
        if size + disjoint.max(1) >= best {
            continue;
        }
        // No k vertices meet more hyperedges than the k best do one by one.
        let mut degree = vec![0usize; s.n];
        for &e in &left {
            each(e, |v| degree[v] += 1);
        }
        let mut sorted = degree.clone();
        sorted.sort_unstable_by_key(|&d| Reverse(d));
        if sorted.iter().take(best - size - 1).sum::<usize>() < left.len() {
            continue;
        }
        let mut ends = Vec::new();
        each(left[0], |v| ends.push(v));
        ends.sort_by_key(|&v| Reverse(degree[v]));
        // Each branch keeps out the vertices of the branches before it.
        let mut out = banned;
        let mut branches = Vec::new();
        for v in ends {
            branches.push((chosen | B::bit(v), out));
            out |= B::bit(v);
        }
        stack.extend(branches.into_iter().rev());
    }
    best
}

fn matching_number(s: &Structure, _: &[Arg]) -> Value {
    total(s, |c| packing_number(c, c.n))
}

/// Matching number of a hypergraph. The vertices before `split` and those from it on may play
/// different roles, which gives better bounds.
fn packing_number(s: &Structure, split: usize) -> Value {
    match narrow_for_size(s, 12) {
        Some(term) => optimum(&Packing { weighted: false }, &Maximize, s, &term, |x| x.0),
        None if check_vertex_count(s.n).is_err() => Value::TooLarge,
        None => with_row_type!(s.n, B => num(most_disjoint::<B>(s, split))),
    }
}

/// Branches on the vertex with the fewest hyperedges left: one of them is used, or none.
fn most_disjoint<B: Bits>(s: &Structure, split: usize) -> usize {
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
            each(e, |v| degree[v] += 1);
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
        uses.sort_by_cached_key(|&e| {
            let mut blocked = 0;
            each(e, |v| blocked += degree[v]);
            Reverse(blocked)
        });
        for e in uses {
            stack.push((size + 1, left.iter().copied().filter(|&f| f & e == B::ZERO).collect()));
        }
    }
    best
}

/// Call `f` with every element of a set.
fn each<B: Bits>(mut set: B, mut f: impl FnMut(usize)) {
    while set != B::ZERO {
        f(set.trailing_zeros() as usize);
        set.clear_lowest();
    }
}

fn weak_chromatic_number(s: &Structure, _: &[Arg]) -> Value {
    over_components(s, 0.0, f64::max, |c| {
        if let Some(term) = narrow(c, 9) {
            for k in 1.. {
                match fold_term(&WeakColoring(k), &Decide, c, &term) {
                    Err(e) => return e.into(),
                    Ok(table) if table.is_empty() => {}
                    Ok(_) => return num(k),
                }
            }
        }
        with_row_type!(c.n, B => num(weak_colors::<B>(c)))
    })
}

fn weak_colors<B: Bits>(s: &Structure) -> usize {
    // The other vertices of each hyperedge at a vertex.
    let mut at = vec![Vec::new(); s.n];
    for e in edge_sets::<B>(s).into_iter().filter(|e| e.count_ones() > 1) {
        each(e, |v| at[v].push(e & !B::bit(v)));
    }
    let mut order: Vec<usize> = (0..s.n).collect();
    order.sort_by_key(|&v| Reverse(at[v].len()));
    fewest_classes(&order, |class: &B, v| at[v].iter().all(|&e| e & *class != e))
}

// Temporal graphs

fn lifetime(s: &Structure, _: &[Arg]) -> Value {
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

fn temporal_diameter(s: &Structure, _: &[Arg]) -> Value {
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

fn temporal_matching_number(s: &Structure, _: &[Arg]) -> Value {
    packing_number(&with_times(s), s.n)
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
mod tests {
    use super::super::fold::check_laws;
    use super::*;
    use crate::builders::Rng;

    fn orders(n: usize) -> [Vec<usize>; 3] {
        [(0..n).collect(), (0..n).rev().collect(), (0..n).map(|i| i / 2 + i % 2 * n.div_ceil(2)).collect()]
    }

    fn random(kind: Kind, n: usize, p: f64, rng: &mut Rng, label: impl Fn(&mut Rng) -> i64) -> Structure {
        let mut s = Structure::empty(kind, n);
        for u in 0..n as u32 {
            for v in u + 1..n as u32 {
                if rng.next_f64() < p {
                    let label = label(rng);
                    s.cells.push(Cell { ends: vec![u, v], label });
                }
            }
        }
        s
    }

    fn sign(rng: &mut Rng) -> i64 {
        1 - 2 * rng.next_usize(2) as i64
    }

    #[test]
    fn values_do_not_depend_on_the_order() {
        let mut rng = Rng::new(5);
        let signed = random(Kind::Signed, 7, 0.6, &mut rng, sign);
        check_laws(&FRUSTRATED, &signed, &orders(7));
        check_laws(&Balancing, &signed, &orders(7));
        let weighted = random(Kind::Weighted, 6, 0.7, &mut rng, |rng| rng.next_usize(4) as i64);
        check_laws(&Packing { weighted: true }, &weighted, &orders(6));
        check_laws(&Tour, &weighted, &orders(6));
        let fano = Structure::parse("hypergraph 7: 0-1-2 0-3-4 0-5-6 1-3-5 1-4-6 2-3-6 2-4-5").unwrap();
        check_laws(&Transversal, &fano, &orders(7));
        check_laws(&Packing { weighted: false }, &fano, &orders(7));
        // The other two do not count, but what they find must not depend on the order either.
        let digraph = random(Kind::Directed, 7, 0.8, &mut rng, |_| 1);
        for order in orders(7) {
            let term = Term::with_order(&digraph, &order).unwrap();
            assert_eq!(optimum(&Ranking, &Minimize, &digraph, &term, |x| x.0), feedback_arc_number(&digraph, &[]));
            let term = Term::with_order(&fano, &order).unwrap();
            for k in 1..4 {
                assert_eq!(fold_term(&WeakColoring(k), &Decide, &fano, &term).unwrap().is_empty(), k < 3);
            }
        }
    }

    // Folds and searches are independent of each other, so each checks the other.

    #[test]
    fn hypergraph_folds_agree_with_searches() {
        let mut rng = Rng::new(3);
        for round in 0..60 {
            let mut h = Structure::empty(Kind::Hyper, 9);
            for _ in 0..6 + round % 12 {
                let ends: BTreeSet<u32> = (0..2 + rng.next_usize(3)).map(|_| rng.next_usize(9) as u32).collect();
                h.cells.push(Cell { ends: ends.into_iter().collect(), label: 1 });
            }
            h.cells.sort();
            h.cells.dedup();
            let term = Term::new(&h).unwrap();
            let met = optimum(&Transversal, &Minimize, &h, &term, |x| x.0);
            assert_eq!(met, num(fewest_hitting::<u128>(&h)), "{h}");
            let packed = optimum(&Packing { weighted: false }, &Maximize, &h, &term, |x| x.0);
            assert_eq!(packed, num(most_disjoint::<u128>(&h, h.n)), "{h}");
            let colors = (1..).find(|&k| !fold_term(&WeakColoring(k), &Decide, &h, &term).unwrap().is_empty());
            assert_eq!(colors.map(num).unwrap(), num(weak_colors::<u128>(&h)), "{h}");
        }
    }

    #[test]
    fn folds_agree_with_searches() {
        let mut rng = Rng::new(9);
        for round in 0..60 {
            let p = [0.3, 0.5, 0.9][round % 3];
            let s = random(Kind::Signed, 10, p, &mut rng, sign);
            let term = Term::new(&s).unwrap();
            assert_eq!(optimum(&FRUSTRATED, &Minimize, &s, &term, |x| x.0), num(least_frustration(&s)), "{s}");
            let independent = independence_number(&conflicts_of_signs(&s).to_graph::<u128>());
            assert_eq!(optimum(&Balancing, &Minimize, &s, &term, |x| x.0), num(s.n - independent), "{s}");

            let w = random(Kind::Weighted, 9, p, &mut rng, |rng| rng.next_usize(40) as i64 - 8);
            let term = Term::new(&w).unwrap();
            let packed = optimum(&Packing { weighted: true }, &Maximize, &w, &term, |x| x.0);
            assert_eq!(max_weight_matching(&w, &[]), packed, "{w}");
            let toured = optimum(&Tour, &Minimize, &w, &term, |x| x.0);
            let searched = TourSearch::new(&w).solve().map_or(Value::Undefined, |x| Value::Num(x as f64));
            assert_eq!(searched, toured, "{w}");

            let mut d = random(Kind::Directed, 8, p, &mut rng, |_| 1);
            d.cells.iter_mut().filter(|_| rng.next_usize(2) == 0).for_each(|c| c.ends.reverse());
            let term = Term::new(&d).unwrap();
            assert_eq!(optimum(&Ranking, &Minimize, &d, &term, |x| x.0), num(feedback_table(&d).into()), "{d}");
        }
    }
}
