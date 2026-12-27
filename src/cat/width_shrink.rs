//! Widths that fit neither scheme exactly: treedepth, bandwidth and twin-width.

use super::forest;
use super::grow::{grow, Growth, Union};
use super::line::Stop;
use super::set::{components, earlier_twins, neighborhood, restrict, Set, MAX_BYTES};
use std::cmp::Reverse;
use std::collections::HashSet;

/// Rooted trees in which every edge joins a vertex to one above it. The tree over the set `C`
/// has height `1 + min over v of max height(D)`, over the components `D` of `C - v`. All
/// outside neighbors of `C` are above it, so `height(C) + |border(C)|` cannot exceed the limit.
struct Height<'a, const W: usize> {
    rows: &'a [Set<W>],
    limit: u32,
}

impl<const W: usize> Growth<W> for Height<'_, W> {
    const STEP: u32 = 1;
    const SHARED: usize = 1;

    fn room(&self, height: u32) -> usize {
        (self.limit - height) as usize
    }

    #[inline]
    fn fits(&mut self, border: &Set<W>, height: u32) -> bool {
        border.len() as u32 + height <= self.limit
    }

    fn finishes(&mut self, rest: &Set<W>, height: u32) -> bool {
        rest.len() as u32 + height <= self.limit
    }

    fn close(&mut self, union: &Union<W>, emit: &mut impl FnMut(Set<W>, u32)) {
        for root in union.shared.iter() {
            let more = (self.rows[root] - union.set - union.border).len() as u32;
            if union.border.len() as u32 + more + union.grade <= self.limit {
                emit(union.set.with(root), root as u32);
            }
        }
    }

    fn accepts(&mut self, _: &Set<W>, _: &Set<W>) -> bool {
        true
    }
}

/// Height of a tree found by cutting out a vertex that leaves the smallest largest component.
fn greedy_height<const W: usize>(rows: &[Set<W>]) -> u32 {
    let mut best = 0;
    let mut todo = vec![(Set::<W>::first(rows.len()), 0u32)];
    while let Some((set, above)) = todo.pop() {
        let len = set.len();
        let ends: usize = set.iter().map(|v| (rows[v] & set).len()).sum();
        if ends == len * (len - 1) {
            best = best.max(above + len as u32);
            continue;
        }
        if ends == 2 * (len - 1) {
            let (inner, _) = restrict(rows, &set);
            let nbrs: Vec<Vec<usize>> = inner.iter().map(|r| r.iter().collect()).collect();
            best = best.max(above + forest::treedepth(&nbrs, 0));
            continue;
        }
        let split = |v: usize| components(rows, set.without(v)).map(|c| c.len()).max();
        let candidates = set.iter().step_by(len.div_ceil(128));
        let Some(v) = candidates.min_by_key(|&v| (split(v), Reverse((rows[v] & set).len()))) else {
            continue;
        };
        todo.extend(components(rows, set.without(v)).map(|c| (c, above + 1)));
    }
    best
}

/// Lower bound on the treedepth from a long path, or a long cycle that it contains.
fn path_height<const W: usize>(rows: &[Set<W>]) -> u32 {
    let walk = |start: usize| {
        let mut path = vec![start];
        let mut left = Set::first(rows.len()).without(start);
        while let Some(v) = (rows[path[path.len() - 1]] & left).iter().min_by_key(|&v| (rows[v] & left).len())
        {
            left = left.without(v);
            path.push(v);
        }
        path
    };
    let first = walk(0);
    let path = walk(first[first.len() - 1]);
    let end = path[path.len() - 1];
    let cycle = path.len() - path.iter().position(|&v| rows[end].has(v)).unwrap_or(0);
    let on_path = usize::BITS - path.len().leading_zeros();
    // A cycle of length c leaves a path of c - 1 vertices.
    let on_cycle = if cycle >= 3 { 1 + usize::BITS - (cycle - 1).leading_zeros() } else { 0 };
    on_path.max(on_cycle)
}

/// Treedepth of a connected graph with a cycle.
pub fn treedepth<const W: usize>(rows: &[Set<W>], lower: u32) -> Result<u32, Stop> {
    let best = greedy_height(rows);
    for limit in lower.max(path_height(rows))..best {
        if grow(rows, &mut Height { rows, limit }, &mut u64::MAX.clone())?.is_some() {
            return Ok(limit);
        }
    }
    Ok(best)
}

/// Bandwidth: the longest edge of the best layout. Placing vertices from left to right, a vertex
/// must come at most `limit` places after each of its placed neighbors, and so it has a deadline;
/// its unplaced neighbors must come at most `limit` places after that. What can still happen
/// depends only on the placed set and the deadlines, so failures are remembered by these.
struct Deadlines<'a, const W: usize> {
    rows: &'a [Set<W>],
    twins: Vec<Set<W>>,
    limit: usize,
    failed: HashSet<(Set<W>, Vec<u16>)>,
}

impl<const W: usize> Deadlines<'_, W> {
    /// Tighten the deadlines of the vertices in `rest`, of which the next takes place `at`.
    /// Returns the vertices that can take it, or `None` if some deadline cannot be met.
    fn tighten(&self, rest: &Set<W>, at: usize, deadline: &mut [u16]) -> Option<Set<W>> {
        let n = self.rows.len();
        let mut due = vec![Set::<W>::EMPTY; n];
        rest.iter().for_each(|v| due[deadline[v] as usize] = due[deadline[v] as usize].with(v));
        let mut open = *rest;
        let mut before = 0;
        let mut now = None;
        let mut early = Set::EMPTY;
        for time in at..n {
            let list = due[time] & open;
            open = open - list;
            let later = time + self.limit;
            if later < n {
                for v in (neighborhood(self.rows, &list) & open).iter() {
                    if deadline[v] as usize > later {
                        due[deadline[v] as usize] = due[deadline[v] as usize].without(v);
                        deadline[v] = later as u16;
                        due[later] = due[later].with(v);
                    }
                }
            }
            before += list.len();
            early = early | list;
            if before > time + 1 - at {
                return None;
            }
            // As many deadlines as places up to here: these vertices fill them.
            if before == time + 1 - at && now.is_none() {
                now = Some(early);
            }
        }
        if open.is_empty() {
            now.or(Some(*rest))
        } else {
            None
        }
    }

    fn solve(&mut self) -> Result<bool, Stop> {
        let n = self.rows.len();
        struct Node<const W: usize> {
            rest: Set<W>,
            deadline: Vec<u16>,
            choices: Vec<usize>,
        }
        let open = |this: &Self, rest: Set<W>, mut deadline: Vec<u16>| {
            let now = this.tighten(&rest, n - rest.len(), &mut deadline)?;
            if this.failed.contains(&(rest, deadline.clone())) {
                return None;
            }
            let mut choices: Vec<usize> = now.iter().filter(|&v| !this.twins[v].meets(&rest)).collect();
            choices.sort_by_key(|&v| Reverse((deadline[v], (this.rows[v] & rest).len())));
            Some(Node { rest, deadline, choices })
        };
        let mut path: Vec<Node<W>> = open(self, Set::first(n), vec![n as u16 - 1; n]).into_iter().collect();
        while let Some(node) = path.last_mut() {
            let Some(v) = node.choices.pop() else {
                let node = path.pop().map(|node| (node.rest, node.deadline));
                self.failed.extend(node);
                if self.failed.len() * (8 * W + 2 * n + 40) > MAX_BYTES {
                    return Err(Stop::Memory);
                }
                continue;
            };
            let rest = node.rest.without(v);
            if rest.is_empty() {
                return Ok(true);
            }
            let mut deadline = node.deadline.clone();
            let latest = (n - node.rest.len() + self.limit).min(n - 1) as u16;
            deadline[v] = 0;
            (self.rows[v] & rest).iter().for_each(|u| deadline[u] = deadline[u].min(latest));
            path.extend(open(self, rest, deadline));
        }
        Ok(false)
    }
}

/// Lower bound on the bandwidth, from 1 up to `enough`: the vertices at most `d` steps from one
/// vertex lie within `d` times the bandwidth on both sides of it, or on one side of an end.
fn ball_bound<const W: usize>(rows: &[Set<W>], enough: usize) -> usize {
    let n = rows.len();
    let mut bound = 1;
    let mut from_end = usize::MAX;
    for v in 0..n {
        let mut ball = Set::one(v);
        let mut fresh = ball;
        let mut own = 1;
        for d in 1.. {
            fresh = neighborhood(rows, &fresh) - ball;
            if fresh.is_empty() {
                break;
            }
            ball = ball | fresh;
            let others = ball.len() - 1;
            bound = bound.max(others.div_ceil(2 * d));
            own = own.max(others.div_ceil(d));
        }
        // Some vertex is at an end of the layout.
        from_end = from_end.min(own);
        if bound >= enough {
            return enough;
        }
    }
    bound.max(from_end).min(enough)
}

/// Longest edge if the vertices are taken by distance from `start`, and those at the same
/// distance in the order of their earliest neighbors.
fn breadth_first_bandwidth<const W: usize>(rows: &[Set<W>], start: usize) -> (usize, usize) {
    let mut order = vec![start];
    let mut place = vec![usize::MAX; rows.len()];
    place[start] = 0;
    let mut longest = 0;
    let mut at = 0;
    while at < order.len() {
        let mut next: Vec<usize> = rows[order[at]].iter().filter(|&u| place[u] == usize::MAX).collect();
        next.sort_by_key(|&u| rows[u].len());
        for u in next {
            place[u] = order.len();
            order.push(u);
        }
        longest = rows[order[at]].iter().map(|u| place[u].saturating_sub(at)).fold(longest, usize::max);
        at += 1;
    }
    (longest, order[at - 1])
}

/// Bandwidth of a connected graph.
pub fn bandwidth<const W: usize>(rows: &[Set<W>]) -> Result<u32, Stop> {
    let n = rows.len();
    let end = breadth_first_bandwidth(rows, 0).1;
    let starts = [end].into_iter().chain((0..n).step_by(n.div_ceil(64)));
    let best = starts.map(|v| breadth_first_bandwidth(rows, v).0).min().unwrap_or(n - 1);
    for limit in ball_bound(rows, best)..best {
        let mut search = Deadlines { rows, twins: earlier_twins(rows), limit, failed: HashSet::new() };
        if search.solve()? {
            return Ok(limit as u32);
        }
    }
    Ok(best as u32)
}

/// A graph in the middle of merging its vertices. Two parts are joined by a black edge if all
/// pairs between them are edges, and by a red one if only some are.
#[derive(Clone)]
struct Parts<const W: usize> {
    black: Vec<Set<W>>,
    red: Vec<Set<W>>,
    alive: Set<W>,
    /// The first vertex of the part of each vertex.
    part: Vec<u16>,
}

impl<const W: usize> Parts<W> {
    fn new(rows: &[Set<W>]) -> Self {
        let n = rows.len();
        Parts {
            black: rows.to_vec(),
            red: vec![Set::EMPTY; n],
            alive: Set::first(n),
            part: (0..n as u16).collect(),
        }
    }

    /// Red neighbors of the part that merges `u` and `v`.
    #[inline]
    fn merged_red(&self, u: usize, v: usize) -> Set<W> {
        let (a, b) = (self.black[u], self.black[v]);
        (((a | b) - (a & b)) | self.red[u] | self.red[v]).without(u).without(v)
    }

    fn merge(&mut self, u: usize, v: usize) {
        let red = self.merged_red(u, v);
        let black = (self.black[u] & self.black[v]).without(u).without(v);
        for w in (self.black[u] | self.black[v] | self.red[u] | self.red[v]).iter() {
            self.black[w] = self.black[w].without(u).without(v);
            self.red[w] = self.red[w].without(u).without(v);
        }
        self.black[v] = Set::EMPTY;
        self.red[v] = Set::EMPTY;
        self.black[u] = black;
        self.red[u] = red;
        black.iter().for_each(|w| self.black[w] = self.black[w].with(u));
        red.iter().for_each(|w| self.red[w] = self.red[w].with(u));
        self.alive = self.alive.without(v);
        let (u, v) = (u.min(v) as u16, u.max(v) as u16);
        self.part.iter_mut().filter(|p| **p == v).for_each(|p| *p = u);
    }

    /// The merges that keep all red degrees within the limit, the best last. A merge that adds no
    /// red edge to either of the two is right in any case, and then it is the only one listed.
    fn merges(&self, limit: usize) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        for u in self.alive.iter() {
            for v in (self.alive - Set::first(u + 1)).iter() {
                let red = self.merged_red(u, v);
                if red.within(&self.red[u]) || red.within(&self.red[v]) {
                    return vec![(u, v)];
                }
                let fresh = red - (self.red[u] | self.red[v]);
                if red.len() <= limit && fresh.iter().all(|w| self.red[w].len() < limit) {
                    out.push((red.len(), fresh.len(), u, v));
                }
            }
        }
        out.sort_unstable_by(|a, b| b.cmp(a));
        out.into_iter().map(|(_, _, u, v)| (u, v)).collect()
    }
}

/// Whether all vertices can be merged into one, two parts at a time, with no more than `limit`
/// red edges at any part on the way. What can still happen depends only on the parts.
fn merges_within<const W: usize>(rows: &[Set<W>], limit: usize) -> Result<bool, Stop> {
    let mut seen: HashSet<Vec<u16>> = HashSet::new();
    let start = Parts::new(rows);
    let choices = start.merges(limit);
    let mut path = vec![(start, choices)];
    while let Some((parts, choices)) = path.last_mut() {
        if parts.alive.len() <= limit + 1 {
            return Ok(true);
        }
        let Some((u, v)) = choices.pop() else {
            path.pop();
            continue;
        };
        let mut next = parts.clone();
        next.merge(u, v);
        if !seen.insert(next.part.clone()) {
            continue;
        }
        if seen.len() * (2 * rows.len() + 48) > MAX_BYTES {
            return Err(Stop::Memory);
        }
        let choices = next.merges(limit);
        path.push((next, choices));
    }
    Ok(false)
}

/// A set of 2 to `n - 1` vertices that no outside vertex tells apart, if there is one.
fn module<const W: usize>(rows: &[Set<W>]) -> Option<Set<W>> {
    let all = Set::<W>::first(rows.len());
    for u in 0..rows.len() {
        for v in u + 1..rows.len() {
            let mut set = Set::one(u).with(v);
            let (mut some, mut every) = (rows[u] | rows[v], rows[u] & rows[v]);
            loop {
                let split = (some - every) - set;
                if split.is_empty() {
                    break;
                }
                set = set | split;
                some = some | neighborhood(rows, &split);
                every = split.iter().fold(every, |acc, w| acc & rows[w]);
            }
            if set != all {
                return Some(set);
            }
        }
    }
    None
}

/// Twin-width: the least number of red edges that some part has at worst while the vertices are
/// merged one by one. A module can be merged first, so graph and module are solved separately.
pub fn twin_width<const W: usize>(rows: &[Set<W>]) -> Result<u32, Stop> {
    let mut width = 0;
    let mut todo = vec![rows.to_vec()];
    while let Some(rows) = todo.pop() {
        if rows.len() <= width as usize + 1 {
            continue;
        }
        if let Some(set) = module(&rows) {
            let first = set.min();
            let rest = Set::first(rows.len()) - set;
            todo.push(restrict(&rows, &set).0);
            todo.push(restrict(&rows, &first.map_or(rest, |v| rest.with(v))).0);
            continue;
        }
        while !merges_within(&rows, width as usize)? {
            width += 1;
        }
    }
    Ok(width)
}
