/// Largest vertex count the solver supports (one `u128` adjacency row per vertex).
pub const MAX_VERTICES: usize = 128;

/// Reject a requested vertex count the solver cannot represent, with a message fit for users.
pub fn check_vertex_count(n: usize) -> Result<(), String> {
    if n > MAX_VERTICES {
        return Err(format!(
            "n={n} is too large: graphs are limited to {MAX_VERTICES} vertices"
        ));
    }
    Ok(())
}

/// Compact undirected simple graph using `u128` adjacency bitsets (supports n <= 128).
/// Gives O(1) edge queries, O(1) 2-switches, and O(1) common-neighbor counts via POPCNT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitGraph {
    n: usize,
    adj: Vec<u128>,
    edges: usize,
}

impl BitGraph {
    pub fn empty(n: usize) -> Self {
        assert!(n <= MAX_VERTICES, "BitGraph currently supports n <= {MAX_VERTICES}");
        Self {
            n,
            adj: vec![0; n],
            edges: 0,
        }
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
    pub fn row(&self, u: usize) -> u128 {
        self.adj[u]
    }

    #[inline]
    pub fn has_edge(&self, u: usize, v: usize) -> bool {
        (self.adj[u] >> v) & 1 == 1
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
        self.adj[u] |= 1u128 << v;
        self.adj[v] |= 1u128 << u;
        self.edges += 1;
        true
    }

    pub fn remove_edge(&mut self, u: usize, v: usize) -> bool {
        if !self.has_edge(u, v) {
            return false;
        }
        self.adj[u] &= !(1u128 << v);
        self.adj[v] &= !(1u128 << u);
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
            let mut mask = self.adj[u] & (!0u128 << (u + 1));
            while mask != 0 {
                let v = mask.trailing_zeros() as usize;
                out.push((u, v));
                mask &= mask - 1;
            }
        }
        out
    }

    pub fn total_triangles(&self) -> usize {
        let mut sum = 0usize;
        for (u, v) in self.edge_list() {
            sum += self.common_neighbors(u, v);
        }
        sum / 3
    }

    pub fn total_c4(&self) -> usize {
        let mut sum = 0usize;
        for u in 0..self.n {
            for v in (u + 1)..self.n {
                let c = self.common_neighbors(u, v);
                if c >= 2 {
                    sum += c * (c - 1) / 2;
                }
            }
        }
        sum / 2
    }

    pub fn is_connected(&self) -> bool {
        if self.n <= 1 {
            return true;
        }
        let mut visited: u128 = 1;
        let mut frontier: u128 = 1;
        while frontier != 0 {
            let mut next = 0u128;
            let mut f = frontier;
            while f != 0 {
                let u = f.trailing_zeros() as usize;
                next |= self.adj[u];
                f &= f - 1;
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
                while mask != 0 {
                    let v = mask.trailing_zeros() as usize;
                    if color[v] == 0 {
                        color[v] = next_c;
                        stack.push(v);
                    } else if color[v] != next_c {
                        return false;
                    }
                    mask &= mask - 1;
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
                while mask != 0 {
                    let v = mask.trailing_zeros() as usize;
                    if dist[v] == usize::MAX {
                        dist[v] = dist[u] + 1;
                        parent[v] = u;
                        queue.push(v);
                    } else if parent[u] != v {
                        best = best.min(dist[u] + dist[v] + 1);
                    }
                    mask &= mask - 1;
                }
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
            dist.fill(usize::MAX);
            queue.clear();
            dist[s] = 0;
            queue.push(s);
            let mut head = 0;
            while head < queue.len() {
                let u = queue[head];
                head += 1;
                let mut mask = self.adj[u];
                while mask != 0 {
                    let v = mask.trailing_zeros() as usize;
                    if dist[v] == usize::MAX {
                        dist[v] = dist[u] + 1;
                        diam = diam.max(dist[v]);
                        queue.push(v);
                    }
                    mask &= mask - 1;
                }
            }
            if queue.len() < self.n {
                return None;
            }
        }
        Some(diam)
    }
}
