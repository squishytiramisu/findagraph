//! Tree decompositions: treewidth and other prices of a bag.
//!
//! Every tree decomposition can be read off an elimination order: eliminating a vertex joins its
//! remaining neighbors to each other, and it makes a bag with them. After the set `S` is
//! eliminated, the bag of `v` is `v` with the vertices outside `S` that it reaches through `S`,
//! whatever the order inside `S` was. So this is a linear layout, priced by bags:
//!
//! `best(S + v) = min over v of max(best(S), price(bag(S, v)))`.
//!
//! That search is fast on dense graphs. On sparse graphs it is better to grow the tree from its
//! leaves. The two take turns with growing budgets, so the faster one decides the time.

use super::grow::{grow, Grown, Growth, Union, NONE};
use super::line::{greedy_layout, layout_within, Border, Next, Prices, Stop};
use super::set::{
    component, components, induced, is_clique, largest_clique, neighborhood, restrict, Set, SetMap, MAX_BYTES,
};
use std::rc::Rc;

/// What a bag costs. It must not cost less than a part of it, and a clique must be cheapest among
/// the bags that contain it.
pub trait Bags<const W: usize> {
    /// Whether the price is the size minus 1. Allows more shortcuts.
    const SIZE: bool;

    fn within(&mut self, bag: &Set<W>, limit: u32) -> bool;

    /// The same prices on the subgraph on these vertices, renumbered in this order.
    fn restrict(&self, vertices: &[usize]) -> Self;
}

pub struct Size;

impl<const W: usize> Bags<W> for Size {
    const SIZE: bool = true;

    #[inline]
    fn within(&mut self, bag: &Set<W>, limit: u32) -> bool {
        bag.len() <= limit as usize + 1
    }

    fn restrict(&self, _: &[usize]) -> Self {
        Size
    }
}

/// The largest distance in the whole graph between two vertices of the bag.
pub struct Diameter<const W: usize> {
    /// The whole graph, and its vertices that are left here.
    graph: Rc<Vec<Set<W>>>,
    names: Vec<usize>,
    /// For the limits asked for, the vertices left here that are at most that far from each.
    balls: Vec<(u32, Vec<Set<W>>)>,
}

impl<const W: usize> Diameter<W> {
    pub fn new(rows: &[Set<W>]) -> Self {
        Diameter { graph: Rc::new(rows.to_vec()), names: (0..rows.len()).collect(), balls: Vec::new() }
    }

    fn ball(&self, v: usize, radius: u32) -> Set<W> {
        let mut ball = Set::one(v);
        let mut fresh = ball;
        for _ in 0..radius {
            fresh = neighborhood(&self.graph, &fresh) - ball;
            if fresh.is_empty() {
                break;
            }
            ball = ball | fresh;
        }
        ball
    }
}

impl<const W: usize> Bags<W> for Diameter<W> {
    const SIZE: bool = false;

    fn within(&mut self, bag: &Set<W>, limit: u32) -> bool {
        let at = self.balls.iter().position(|b| b.0 == limit).unwrap_or_else(|| {
            let balls = self.names.iter().map(|&v| self.ball(v, limit));
            let left = |ball: Set<W>| (0..self.names.len()).filter(|&i| ball.has(self.names[i])).collect();
            let balls = balls.map(left).collect();
            // Searches use neighboring limits, one after another.
            if self.balls.len() == 4 {
                self.balls.remove(0);
            }
            self.balls.push((limit, balls));
            self.balls.len() - 1
        });
        let balls = &self.balls[at].1;
        bag.iter().all(|v| bag.within(&balls[v]))
    }

    fn restrict(&self, vertices: &[usize]) -> Self {
        let names = vertices.iter().map(|&v| self.names[v]).collect();
        Diameter { graph: Rc::clone(&self.graph), names, balls: Vec::new() }
    }
}

/// The largest number of vertices in the bag of which no two are joined.
pub struct Independence<const W: usize> {
    rows: Vec<Set<W>>,
    known: SetMap<Set<W>, u32>,
}

impl<const W: usize> Independence<W> {
    pub fn new(rows: &[Set<W>]) -> Self {
        Independence { rows: rows.to_vec(), known: SetMap::default() }
    }
}

impl<const W: usize> Bags<W> for Independence<W> {
    const SIZE: bool = false;

    fn within(&mut self, bag: &Set<W>, limit: u32) -> bool {
        if bag.len() <= limit as usize {
            return true;
        }
        if let Some(&size) = self.known.get(bag) {
            return size <= limit;
        }
        let mut best = 0;
        let mut stack = vec![(*bag, 0)];
        while let Some((mut open, mut size)) = stack.pop() {
            // A vertex with at most one open neighbor can always be taken.
            while let Some(v) = open.iter().find(|&v| (self.rows[v] & open).len() <= 1) {
                open = open.without(v) - self.rows[v];
                size += 1;
            }
            best = best.max(size);
            if size + open.len() as u32 <= best {
                continue;
            }
            let Some(v) = open.iter().max_by_key(|&v| (self.rows[v] & open).len()) else { continue };
            stack.push((open.without(v), size));
            stack.push((open.without(v) - self.rows[v], size + 1));
        }
        // Only a shortcut, so it can be dropped when it grows large.
        if self.known.len() * 16 * W > MAX_BYTES / 4 {
            self.known.clear();
        }
        self.known.insert(*bag, best);
        best <= limit
    }

    fn restrict(&self, vertices: &[usize]) -> Self {
        Independence::new(&induced(&self.rows, vertices))
    }
}

/// Eliminate `v`: join its neighbors to each other and take it out.
pub fn eliminate<const W: usize>(rows: &mut [Set<W>], v: usize) {
    let bag = rows[v];
    for u in bag.iter() {
        rows[u] = (rows[u] | bag).without(u).without(v);
    }
    rows[v] = Set::EMPTY;
}

/// Lower bound on the treewidth: contracting edges cannot raise it, and it is at least the least
/// degree. Contracts a vertex of least degree into the neighbor it shares the fewest others with.
pub fn contraction_bound<const W: usize>(rows: &[Set<W>]) -> u32 {
    let mut rows = rows.to_vec();
    let mut degree: Vec<usize> = rows.iter().map(Set::len).collect();
    let mut bound = 0;
    for _ in 0..rows.len() {
        let Some(v) = (0..rows.len()).filter(|&v| degree[v] < usize::MAX).min_by_key(|&v| degree[v]) else {
            break;
        };
        bound = bound.max(degree[v]);
        degree[v] = usize::MAX;
        let row = rows[v];
        let Some(into) = row.iter().min_by_key(|&u| (rows[u] & row).len()) else { continue };
        for u in row.iter() {
            rows[u] = rows[u].without(v);
            if u != into {
                rows[u] = rows[u].with(into);
                rows[into] = rows[into].with(u);
            }
        }
        row.iter().for_each(|u| degree[u] = rows[u].len());
    }
    bound as u32
}

/// Greedy elimination order. The next vertex has the fewest missing edges between its neighbors,
/// or the fewest neighbors.
fn greedy_order<const W: usize>(rows: &[Set<W>], by_fill: bool) -> Vec<usize> {
    let mut rows = rows.to_vec();
    let n = rows.len();
    let key = |rows: &[Set<W>], v: usize| {
        let row = rows[v];
        let fill: usize = if by_fill { row.iter().map(|u| (row - rows[u]).len() - 1).sum() } else { 0 };
        (fill, row.len())
    };
    let mut keys: Vec<_> = (0..n).map(|v| key(&rows, v)).collect();
    let mut order = Vec::with_capacity(n);
    let mut left = Set::<W>::first(n);
    while let Some(v) = left.iter().min_by_key(|&v| keys[v]) {
        left = left.without(v);
        order.push(v);
        let bag = rows[v];
        eliminate(&mut rows, v);
        let changed = if by_fill { bag | neighborhood(&rows, &bag) } else { bag };
        changed.iter().for_each(|u| keys[u] = key(&rows, u));
    }
    order
}

/// The vertices of a connected graph by distance from `start`.
fn breadth_first<const W: usize>(rows: &[Set<W>], start: usize) -> Vec<usize> {
    let mut order = vec![start];
    let mut seen = Set::one(start);
    let mut at = 0;
    while at < order.len() {
        let fresh = rows[order[at]] - seen;
        seen = seen | fresh;
        order.extend(fresh.iter());
        at += 1;
    }
    order
}

/// Elimination orders priced by bags.
struct Elimination<'a, const W: usize, B> {
    rows: &'a [Set<W>],
    bags: &'a mut B,
    /// A clique, which can be last in an order of least cost.
    last: Set<W>,
    /// Remaining neighbors of each vertex in the graph after the eliminations so far.
    now: Vec<Set<W>>,
}

impl<const W: usize, B: Bags<W>> Elimination<'_, W, B> {
    fn update(&mut self, placed: &Set<W>, rest: &Set<W>) {
        for v in rest.iter() {
            self.now[v] = self.rows[v] & *rest;
        }
        for part in components(self.rows, *placed) {
            let border = neighborhood(self.rows, &part) & *rest;
            border.iter().for_each(|v| self.now[v] = self.now[v] | border);
        }
        rest.iter().for_each(|v| self.now[v] = self.now[v].without(v));
    }

    /// Whether eliminating `v` next is certainly right, given that its bag fits.
    fn is_forced(&self, v: usize) -> bool {
        let bag = self.now[v];
        let missing = |v: usize, set: &Set<W>| (*set - self.now[v]).without(v);
        for u in bag.iter() {
            if let Some(w) = missing(u, &bag).min() {
                // A bag of which all but one vertex is a clique is free as well: joining the odd
                // vertex to the others is what contracting it with `v` would do.
                return B::SIZE
                    && [u, w].into_iter().any(|odd| {
                        let others = bag.without(odd);
                        others.iter().all(|x| missing(x, &others).is_empty())
                    });
            }
        }
        true
    }
}

impl<const W: usize, B: Bags<W>> Prices<W> for Elimination<'_, W, B> {
    fn next(&mut self, placed: &Set<W>, limit: u32, out: &mut Vec<(u32, usize)>) -> Next {
        let rest = Set::first(self.rows.len()) - *placed;
        if self.bags.within(&rest, limit) {
            return Next::Done;
        }
        self.update(placed, &rest);
        for v in (rest - self.last).iter() {
            if !self.bags.within(&self.now[v].with(v), limit) {
                continue;
            }
            if self.is_forced(v) {
                out.clear();
                out.push((0, v));
                return Next::Try;
            }
            out.push((self.now[v].len() as u32, v));
        }
        out.sort_unstable_by(|a, b| b.cmp(a));
        Next::Try
    }
}

/// Tree decompositions grown from their leaves. It is enough to consider bags that are the border
/// of a union, or that border with the outside neighbors of one of its vertices: any bag of a
/// minimal triangulation has this form for the pieces below it.
struct Bagged<'a, const W: usize, B> {
    rows: &'a [Set<W>],
    bags: &'a mut B,
    limit: u32,
    /// A clique, which some bag contains. The tree is rooted there.
    root: Set<W>,
}

impl<const W: usize, B: Bags<W>> Bagged<'_, W, B> {
    fn bag(&self, union: &Union<W>, closer: u32) -> Set<W> {
        if closer == NONE {
            union.border
        } else {
            (union.border | self.rows[closer as usize]) - union.set
        }
    }
}

impl<const W: usize, B: Bags<W>> Growth<W> for Bagged<'_, W, B> {
    const STEP: u32 = 0;
    const SHARED: usize = 0;

    fn room(&self, _: u32) -> usize {
        if B::SIZE {
            self.limit as usize + 1
        } else {
            usize::MAX
        }
    }

    #[inline]
    fn fits(&mut self, border: &Set<W>, _: u32) -> bool {
        self.bags.within(border, self.limit)
    }

    fn finishes(&mut self, rest: &Set<W>, _: u32) -> bool {
        self.bags.within(rest, self.limit)
    }

    fn close(&mut self, union: &Union<W>, emit: &mut impl FnMut(Set<W>, u32)) {
        for closer in std::iter::once(NONE).chain(union.border.iter().map(|v| v as u32)) {
            let bag = self.bag(union, closer);
            if closer != NONE && (bag == union.border || !self.bags.within(&bag, self.limit)) {
                continue;
            }
            let inside = union.set | bag;
            let done: Set<W> = bag.iter().filter(|&v| self.rows[v].within(&inside)).collect();
            if !done.is_empty() {
                emit(union.set | done, closer);
            }
        }
    }

    fn accepts(&mut self, set: &Set<W>, border: &Set<W>) -> bool {
        if set.meets(&self.root) {
            return false;
        }
        if set.len() == 1 {
            return set.min().is_some_and(|v| self.bags.within(&border.with(v), self.limit));
        }
        let outside = Set::first(self.rows.len()) - *set - *border;
        set.min().is_some_and(|v| component(self.rows, set, v) == *set)
            && components(self.rows, outside).any(|c| border.within(&neighborhood(self.rows, &c)))
    }
}

/// An elimination order that makes only the bags of a grown decomposition, or parts of them.
fn order_of<const W: usize, B: Bags<W>>(rule: &Bagged<W, B>, grown: &Grown<W>) -> Vec<usize> {
    let n = rule.rows.len();
    let mut filled = rule.rows.to_vec();
    let mut join = |bag: Set<W>| bag.iter().for_each(|v| filled[v] = (filled[v] | bag).without(v));
    let mut todo = vec![grown.last];
    join(Set::first(n) - grown.unions[grown.last as usize].set);
    while let Some(at) = todo.pop() {
        let union = &grown.unions[at as usize];
        if union.piece == NONE {
            continue;
        }
        todo.push(union.before);
        let piece = &grown.pieces[union.piece as usize];
        let below = &grown.unions[piece.union as usize];
        join(rule.bag(below, piece.closer) | if below.piece == NONE { piece.set } else { Set::EMPTY });
        todo.push(piece.union);
    }
    perfect_order(&filled)
}

/// Elimination order of a chordal graph that adds no edges: the reverse of an order that always
/// takes a vertex with the most neighbors taken before.
fn perfect_order<const W: usize>(rows: &[Set<W>]) -> Vec<usize> {
    let mut taken = vec![0usize; rows.len()];
    let mut left = Set::<W>::first(rows.len());
    let mut order = Vec::with_capacity(rows.len());
    while let Some(v) = left.iter().max_by_key(|&v| taken[v]) {
        left = left.without(v);
        order.push(v);
        (rows[v] & left).iter().for_each(|u| taken[u] += 1);
    }
    order.reverse();
    order
}

/// Vertex sets of the maximal subgraphs that no single vertex separates.
pub fn blocks<const W: usize>(rows: &[Set<W>]) -> Vec<Set<W>> {
    let n = rows.len();
    let (mut depth, mut low) = (vec![0usize; n], vec![0usize; n]);
    let mut out = Vec::new();
    for root in 0..n {
        if depth[root] > 0 {
            continue;
        }
        depth[root] = 1;
        low[root] = 1;
        let mut path = vec![(root, rows[root])];
        let mut open = vec![root];
        if rows[root].is_empty() {
            out.push(Set::one(root));
        }
        while let Some((v, rest)) = path.last_mut() {
            let v = *v;
            if let Some(u) = rest.min() {
                *rest = rest.without(u);
                if depth[u] == 0 {
                    depth[u] = path.len() + 1;
                    low[u] = depth[u];
                    open.push(u);
                    path.push((u, rows[u]));
                } else {
                    low[v] = low[v].min(depth[u]);
                }
                continue;
            }
            path.pop();
            let Some(&(parent, _)) = path.last() else { break };
            low[parent] = low[parent].min(low[v]);
            if low[v] >= depth[parent] {
                let mut block = Set::one(parent);
                while let Some(u) = open.pop() {
                    block = block.with(u);
                    if u == v {
                        break;
                    }
                }
                out.push(block);
            }
        }
    }
    out
}

/// The least possible price of the most expensive bag, at least `lower`, and an elimination order
/// that attains it.
pub fn decompose<const W: usize, B: Bags<W>>(
    rows: &[Set<W>],
    bags: &mut B,
    lower: u32,
) -> Result<(u32, Vec<usize>), Stop> {
    let n = rows.len();
    let mut rows = rows.to_vec();
    let mut lower = if B::SIZE { lower.max(contraction_bound(&rows)) } else { lower };
    let mut order = Vec::with_capacity(n);
    // Take out vertices whose bag is certainly right, until none is left.
    let mut queue: Vec<usize> = (0..n).rev().collect();
    let mut queued = Set::<W>::first(n);
    let mut left = queued;
    while let Some(v) = queue.pop() {
        queued = queued.without(v);
        let bag = rows[v];
        let odd = bag.iter().find_map(|u| Some((u, (bag - rows[u]).without(u).min()?)));
        let free = match odd {
            None => true,
            Some((u, w)) => {
                B::SIZE
                    && bag.len() as u32 <= lower
                    && [u, w].into_iter().any(|x| is_clique(&rows, &bag.without(x)))
            }
        };
        if !free {
            continue;
        }
        while !bags.within(&bag.with(v), lower) {
            lower += 1;
        }
        order.push(v);
        left = left.without(v);
        eliminate(&mut rows, v);
        for u in (bag | neighborhood(&rows, &bag)).iter().filter(|&u| !queued.has(u)).collect::<Vec<_>>() {
            queued = queued.with(u);
            queue.push(u);
        }
    }
    let (core, names) = restrict(&rows, &left);
    let core_bags = bags.restrict(&names);
    let mut filled = core.clone();
    let mut parts = blocks(&core);
    parts.sort_by_key(|part| std::cmp::Reverse(part.len()));
    for part in parts {
        let (block, inner) = restrict(&core, &part);
        let mut block_bags = core_bags.restrict(&inner);
        let (width, block_order) = decompose_block(&block, &mut block_bags, lower)?;
        lower = lower.max(width);
        let mut rows = block;
        for v in block_order {
            let bag = rows[v].with(v);
            let named: Set<W> = bag.iter().map(|u| inner[u]).collect();
            named.iter().for_each(|u| filled[u] = (filled[u] | named).without(u));
            eliminate(&mut rows, v);
        }
    }
    order.extend(perfect_order(&filled).into_iter().map(|v| names[v]));
    Ok((lower, order))
}

fn price_of<const W: usize, B: Bags<W>>(rows: &[Set<W>], bags: &mut B, order: &[usize], lower: u32) -> u32 {
    let mut rows = rows.to_vec();
    let mut price = lower;
    for &v in order {
        while !bags.within(&rows[v].with(v), price) {
            price += 1;
        }
        eliminate(&mut rows, v);
    }
    price
}

fn decompose_block<const W: usize, B: Bags<W>>(
    rows: &[Set<W>],
    bags: &mut B,
    lower: u32,
) -> Result<(u32, Vec<usize>), Stop> {
    let n = rows.len();
    let mut best = (u32::MAX, Vec::new());
    for by_fill in [true, false] {
        let order = greedy_order(rows, by_fill);
        let price = price_of(rows, bags, &order, lower);
        if price < best.0 {
            best = (price, order);
        }
        if best.0 <= lower {
            return Ok(best);
        }
    }
    let far = breadth_first(rows, 0)[n - 1];
    let starts = [far, 0].into_iter().chain((0..n).step_by(n.div_ceil(8)));
    let line = greedy_layout(n, &mut Border::new(rows), 0, starts).1;
    let price = price_of(rows, bags, &line, lower);
    if price < best.0 {
        best = (price, line);
    }
    let mut lower = lower;
    if n > 64 && best.0 > lower {
        // A long graph is often no harder than a piece of it, which is faster to solve.
        let order = breadth_first(rows, far);
        for half in [&order[..n / 2], &order[n / 2..]] {
            if best.0 <= lower {
                return Ok(best);
            }
            let (part, names) = restrict(rows, &half.iter().copied().collect());
            lower = lower.max(decompose(&part, &mut bags.restrict(&names), lower)?.0);
        }
    }
    let clique = largest_clique(rows);
    while !bags.within(&clique, lower) {
        lower += 1;
    }
    for limit in lower..best.0 {
        if let Some(order) = decompose_within(rows, bags, limit, clique)? {
            return Ok((limit, order));
        }
    }
    Ok(best)
}

fn decompose_within<const W: usize, B: Bags<W>>(
    rows: &[Set<W>],
    bags: &mut B,
    limit: u32,
    clique: Set<W>,
) -> Result<Option<Vec<usize>>, Stop> {
    let mut stopped = [None; 2];
    let mut budget = 1u64 << 9;
    loop {
        for (method, stop) in stopped.iter_mut().enumerate() {
            if *stop == Some(Stop::Memory) {
                continue;
            }
            let mut left = budget;
            let answer = if method == 0 {
                let mut prices = Elimination { rows, bags, last: clique, now: vec![Set::EMPTY; rows.len()] };
                layout_within(rows.len(), &mut prices, limit, &mut left)
            } else {
                let mut rule = Bagged { rows, bags, limit, root: clique };
                grow(rows, &mut rule, &mut left).map(|found| found.map(|grown| order_of(&rule, &grown)))
            };
            match answer {
                Ok(found) => return Ok(found),
                Err(why) => *stop = Some(why),
            }
        }
        if stopped == [Some(Stop::Memory); 2] {
            return Err(Stop::Memory);
        }
        budget *= 4;
    }
}
