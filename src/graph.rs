use crate::bits::Bits;

/// Largest vertex count accepted from users. An adjacency matrix this size takes 32 MB, and
/// memory grows with the square of the vertex count.
pub const MAX_VERTICES: usize = 16_000;

/// Reject a requested vertex count the solver cannot represent, with a message fit for users.
pub fn check_vertex_count(n: usize) -> Result<(), String> {
    if n > MAX_VERTICES {
        return Err(format!(
            "n={n} is too large: graphs are limited to {MAX_VERTICES} vertices"
        ));
    }
    Ok(())
}

/// Undirected simple graph with one [`Bits`] adjacency row per vertex (`n <= B::CAPACITY`).
/// Gives O(1) edge queries, O(1) 2-switches, and O(1) common-neighbor counts via POPCNT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Graph<B: Bits> {
    n: usize,
    adj: Vec<B>,
    edges: usize,
}

/// Compact graph on up to 128 vertices.
pub type BitGraph = Graph<u128>;

impl<B: Bits> Graph<B> {
    pub fn empty(n: usize) -> Self {
        assert!(n <= B::CAPACITY, "this graph type supports n <= {}", B::CAPACITY);
        Self {
            n,
            adj: vec![B::ZERO; n],
            edges: 0,
        }
    }

    /// The graph with these neighbor bitsets, which must be symmetric and without loops.
    pub fn from_rows(adj: Vec<B>) -> Self {
        let ends: usize = adj.iter().map(|row| row.count_ones() as usize).sum();
        Self { n: adj.len(), edges: ends / 2, adj }
    }

    #[inline]
    pub fn n(&self) -> usize {
        self.n
    }

    #[inline]
    pub fn m(&self) -> usize {
        self.edges
    }

    #[inline]
    pub fn row(&self, u: usize) -> B {
        self.adj[u]
    }

    /// Neighbor bitsets of all vertices, indexed by vertex.
    #[inline]
    pub fn rows(&self) -> &[B] {
        &self.adj
    }

    #[inline]
    pub fn has_edge(&self, u: usize, v: usize) -> bool {
        self.adj[u].has(v)
    }

    #[inline]
    pub fn degree(&self, u: usize) -> usize {
        self.adj[u].count_ones() as usize
    }

    pub fn degrees(&self) -> Vec<usize> {
        self.adj.iter().map(|r| r.count_ones() as usize).collect()
    }

    pub fn add_edge(&mut self, u: usize, v: usize) -> bool {
        if u == v || self.has_edge(u, v) {
            return false;
        }
        self.adj[u] |= B::bit(v);
        self.adj[v] |= B::bit(u);
        self.edges += 1;
        true
    }

    pub fn remove_edge(&mut self, u: usize, v: usize) -> bool {
        if !self.has_edge(u, v) {
            return false;
        }
        self.adj[u] &= !B::bit(v);
        self.adj[v] &= !B::bit(u);
        self.edges -= 1;
        true
    }

    /// O(1) count of common neighbors between u and v.
    #[inline]
    pub fn common_neighbors(&self, u: usize, v: usize) -> usize {
        (self.adj[u] & self.adj[v]).count_ones() as usize
    }

    /// Number of triangles incident to edge (u, v) (assuming u and v are adjacent).
    #[inline]
    pub fn edge_triangles(&self, u: usize, v: usize) -> usize {
        self.common_neighbors(u, v)
    }

    /// Degree-preserving 2-switch: replace (u, v), (x, y) with (u, y), (x, v).
    /// Returns false if preconditions fail (not simple / missing edges / duplicate vertices).
    pub fn two_switch(&mut self, u: usize, v: usize, x: usize, y: usize) -> bool {
        if u == v || u == x || u == y || v == x || v == y || x == y {
            return false;
        }
        if !self.has_edge(u, v) || !self.has_edge(x, y) {
            return false;
        }
        if self.has_edge(u, y) || self.has_edge(x, v) {
            return false;
        }
        self.remove_edge(u, v);
        self.remove_edge(x, y);
        self.add_edge(u, y);
        self.add_edge(x, v);
        true
    }

    pub fn edge_list(&self) -> Vec<(usize, usize)> {
        let mut out = Vec::with_capacity(self.edges);
        for u in 0..self.n {
            if u + 1 >= self.n {
                continue;
            }
            let mut mask = self.adj[u] & B::at_least(u + 1);
            while mask != B::ZERO {
                let v = mask.trailing_zeros() as usize;
                out.push((u, v));
                mask.clear_lowest();
            }
        }
        out
    }

    pub fn total_triangles(&self) -> u64 {
        let mut sum = 0u64;
        for (u, v) in self.edge_list() {
            sum += self.common_neighbors(u, v) as u64;
        }
        sum / 3
    }

    /// Number of 4-cycles: every pair of vertices with `c` common neighbors closes `c(c-1)/2`.
    pub fn total_c4(&self) -> u64 {
        // Paths of length two to walk in the sparse count, against row pairs in the dense one.
        let two_paths: usize = (0..self.n).map(|u| self.degree(u).pow(2)).sum();
        if two_paths < self.n * self.n / 4 {
            self.total_c4_sparse()
        } else {
            self.total_c4_dense()
        }
    }

    fn total_c4_dense(&self) -> u64 {
        let mut sum = 0u64;
        for u in 0..self.n {
            let row_u = self.adj[u];
            if row_u == B::ZERO {
                continue;
            }
            for v in (u + 1)..self.n {
                let c = (row_u & self.adj[v]).count_ones() as u64;
                sum += (c * c.saturating_sub(1)) / 2;
            }
        }
        sum / 2
    }

    /// Counts common neighbors by walking `u - w - v` paths, so cost follows the edge count
    /// rather than `n^2`.
    fn total_c4_sparse(&self) -> u64 {
        let mut starts = Vec::with_capacity(self.n + 1);
        let mut nbrs = Vec::with_capacity(2 * self.edges);
        for row in &self.adj {
            starts.push(nbrs.len());
            let mut mask = *row;
            while mask != B::ZERO {
                nbrs.push(mask.trailing_zeros() as usize);
                mask.clear_lowest();
            }
        }
        starts.push(nbrs.len());

        let mut sum = 0u64;
        // `(last u that touched v, common neighbors of u and v found so far)`
        let mut common = vec![(usize::MAX, 0u64); self.n];
        for u in 0..self.n {
            for &w in &nbrs[starts[u]..starts[u + 1]] {
                for &v in &nbrs[starts[w]..starts[w + 1]] {
                    if v >= u {
                        break;
                    }
                    let slot = &mut common[v];
                    if slot.0 != u {
                        *slot = (u, 0);
                    }
                    sum += slot.1;
                    slot.1 += 1;
                }
            }
        }
        sum / 2
    }

    pub fn is_connected(&self) -> bool {
        if self.n <= 1 {
            return true;
        }
        let mut visited = B::bit(0);
        let mut frontier = B::bit(0);
        while frontier != B::ZERO {
            let mut next = B::ZERO;
            let mut f = frontier;
            while f != B::ZERO {
                let u = f.trailing_zeros() as usize;
                next |= self.adj[u];
                f.clear_lowest();
            }
            next &= !visited;
            visited |= next;
            frontier = next;
        }
        visited.count_ones() as usize == self.n
    }

    pub fn is_bipartite(&self) -> bool {
        let mut color = vec![0u8; self.n]; // 0 = unvisited, 1/2 = sides
        let mut stack = Vec::new();
        for start in 0..self.n {
            if color[start] != 0 {
                continue;
            }
            color[start] = 1;
            stack.push(start);
            while let Some(u) = stack.pop() {
                let next_c = 3 - color[u];
                let mut mask = self.adj[u];
                while mask != B::ZERO {
                    let v = mask.trailing_zeros() as usize;
                    if color[v] == 0 {
                        color[v] = next_c;
                        stack.push(v);
                    } else if color[v] != next_c {
                        return false;
                    }
                    mask.clear_lowest();
                }
            }
        }
        true
    }

    /// Returns the shortest cycle length, or `None` if acyclic (forest).
    pub fn girth(&self) -> Option<usize> {
        let mut best = usize::MAX;
        let mut dist = vec![usize::MAX; self.n];
        let mut parent = vec![usize::MAX; self.n];
        let mut queue = Vec::with_capacity(self.n);
        for s in 0..self.n {
            dist.fill(usize::MAX);
            parent.fill(usize::MAX);
            queue.clear();
            dist[s] = 0;
            queue.push(s);
            let mut head = 0;
            while head < queue.len() {
                let u = queue[head];
                head += 1;
                if dist[u] * 2 >= best {
                    break;
                }
                let mut mask = self.adj[u];
                while mask != B::ZERO {
                    let v = mask.trailing_zeros() as usize;
                    if dist[v] == usize::MAX {
                        dist[v] = dist[u] + 1;
                        parent[v] = u;
                        queue.push(v);
                    } else if parent[u] != v {
                        best = best.min(dist[u] + dist[v] + 1);
                    }
                    mask.clear_lowest();
                }
            }
            if best == 3 {
                break;
            }
        }
        if best == usize::MAX { None } else { Some(best) }
    }

    /// Returns graph diameter, or `None` if disconnected (for n > 1).
    pub fn diameter(&self) -> Option<usize> {
        if self.n <= 1 {
            return Some(0);
        }
        let mut diam = 0usize;
        let mut dist = vec![usize::MAX; self.n];
        let mut queue = Vec::with_capacity(self.n);
        for s in 0..self.n {
            queue.clear();
            dist[s] = 0;
            queue.push(s);
            let mut unvisited = B::first(self.n) & !B::bit(s);
            let mut head = 0;
            while head < queue.len() {
                let u = queue[head];
                head += 1;
                let mut mask = self.adj[u] & unvisited;
                unvisited &= !mask;
                while mask != B::ZERO {
                    let v = mask.trailing_zeros() as usize;
                    dist[v] = dist[u] + 1;
                    diam = diam.max(dist[v]);
                    queue.push(v);
                    mask.clear_lowest();
                }
            }
            if queue.len() < self.n {
                return None;
            }
        }
        Some(diam)
    }
}

/// What [`LowpointDfs::run`] meets on its way.
pub(crate) enum DfsEvent {
    /// Edge `(u, v)` leads to the new vertex `v`.
    Tree(usize, usize),
    /// Edge `(u, v)` leads to `v`, discovered before `u` and not its parent.
    Back(usize, usize),
    /// The subtree of `v`, a child of `u`, is finished, so `low[v]` is final.
    Finished(usize, usize),
}

/// Tarjan's depth-first search with discovery times and lowpoints. Keeps its own stack, because a
/// recursion as deep as the vertex count does not fit the call stack that browsers give to
/// WebAssembly.
pub(crate) struct LowpointDfs {
    /// Discovery time from 1, or 0 for a vertex not reached yet.
    pub disc: Vec<u32>,
    pub low: Vec<u32>,
    timer: u32,
}

impl LowpointDfs {
    pub fn new(n: usize) -> Self {
        LowpointDfs {
            disc: vec![0; n],
            low: vec![0; n],
            timer: 0,
        }
    }

    pub fn reset(&mut self) {
        self.disc.fill(0);
        self.timer = 0;
    }

    /// Number of vertices reached so far.
    pub fn reached(&self) -> usize {
        self.timer as usize
    }

    fn enter(&mut self, u: usize) {
        self.timer += 1;
        self.disc[u] = self.timer;
        self.low[u] = self.timer;
    }

    /// Search the vertices of `alive` reachable from `root`, neighbors in ascending order. Stops
    /// early and returns `false` once `visit` does.
    #[inline]
    pub fn run<B: Bits>(
        &mut self,
        rows: &[B],
        alive: B,
        root: usize,
        mut visit: impl FnMut(&Self, DfsEvent) -> bool,
    ) -> bool {
        self.enter(root);
        // Vertex, its parent, and its neighbors still to look at.
        let mut stack = vec![(root, usize::MAX, rows[root] & alive)];
        while let Some((u, parent, rest)) = stack.last_mut() {
            let (u, parent) = (*u, *parent);
            if *rest == B::ZERO {
                stack.pop();
                if parent != usize::MAX {
                    self.low[parent] = self.low[parent].min(self.low[u]);
                    if !visit(self, DfsEvent::Finished(parent, u)) {
                        return false;
                    }
                }
                continue;
            }
            let v = rest.trailing_zeros() as usize;
            rest.clear_lowest();
            if self.disc[v] == 0 {
                self.enter(v);
                stack.push((v, u, rows[v] & alive));
                if !visit(self, DfsEvent::Tree(u, v)) {
                    return false;
                }
            } else if v != parent && self.disc[v] < self.disc[u] {
                self.low[u] = self.low[u].min(self.disc[v]);
                if !visit(self, DfsEvent::Back(u, v)) {
                    return false;
                }
            }
        }
        true
    }
}
