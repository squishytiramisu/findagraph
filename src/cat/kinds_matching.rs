//! Maximum weight matching in any graph.

use super::square_fits;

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
pub struct Blossoms {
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

    pub fn fits(n: usize) -> bool {
        square_fits::<(Link, u32)>(Self::side(n))
    }

    pub fn new(n: usize, edges: impl Iterator<Item = (usize, usize, i128)>) -> Self {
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
    pub fn solve(mut self) -> i128 {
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
