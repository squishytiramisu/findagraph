//! Beyond-simple graph domains from `VISION.md` in pure Rust `std` (`n <= 128`):
//! - `SignedGraph`: undirected graphs with edge signs `+1` / `-1` and structural balance.
//! - `EdgeColoredGraph`: `k`-edge-colored graphs with O(1) Δ Ramsey triangle minimization.
//! - `WeightedGraph`: `i64`-weighted graphs with Bellman–Ford negative-cycle detection.
//! - `HyperGraph`: bitset hypergraphs with uniformity and exact 2-colorability (Property B).

use crate::builders::Rng;

#[inline]
fn all_mask(n: usize) -> u128 {
    if n == 128 {
        !0u128
    } else {
        (1u128 << n) - 1
    }
}

/// Undirected simple graph whose edges carry signs `+1` or `-1` (`n <= 128`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedGraph {
    n: usize,
    pos_adj: Vec<u128>,
    neg_adj: Vec<u128>,
    edges: usize,
}

impl SignedGraph {
    pub fn empty(n: usize) -> Self {
        assert!(n <= 128, "SignedGraph supports n <= 128");
        Self {
            n,
            pos_adj: vec![0; n],
            neg_adj: vec![0; n],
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

    /// Add or update an undirected signed edge with `sign` in `{-1, +1}`.
    pub fn add_signed_edge(&mut self, u: usize, v: usize, sign: i8) -> bool {
        if u == v || u >= self.n || v >= self.n || (sign != 1 && sign != -1) {
            return false;
        }
        let existed = self.sign(u, v).is_some();
        let bit_u = 1u128 << u;
        let bit_v = 1u128 << v;
        self.pos_adj[u] &= !bit_v;
        self.pos_adj[v] &= !bit_u;
        self.neg_adj[u] &= !bit_v;
        self.neg_adj[v] &= !bit_u;
        if sign == 1 {
            self.pos_adj[u] |= bit_v;
            self.pos_adj[v] |= bit_u;
        } else {
            self.neg_adj[u] |= bit_v;
            self.neg_adj[v] |= bit_u;
        }
        if !existed {
            self.edges += 1;
        }
        true
    }

    #[inline]
    pub fn sign(&self, u: usize, v: usize) -> Option<i8> {
        if u >= self.n || v >= self.n {
            return None;
        }
        if ((self.pos_adj[u] >> v) & 1) == 1 {
            Some(1)
        } else if ((self.neg_adj[u] >> v) & 1) == 1 {
            Some(-1)
        } else {
            None
        }
    }

    /// Count triangles with negative sign product (1 or 3 negative edges).
    pub fn unbalanced_triangles(&self) -> usize {
        let mut count = 0usize;
        for u in 0..self.n {
            let nbrs_u = (self.pos_adj[u] | self.neg_adj[u]) & if u + 1 < 128 { !0u128 << (u + 1) } else { 0 };
            let mut m1 = nbrs_u;
            while m1 != 0 {
                let v = m1.trailing_zeros() as usize;
                m1 &= m1 - 1;
                let s_uv = if ((self.neg_adj[u] >> v) & 1) == 1 { -1i8 } else { 1i8 };
                let nbrs_v = (self.pos_adj[v] | self.neg_adj[v]) & if v + 1 < 128 { !0u128 << (v + 1) } else { 0 };
                let mut common = nbrs_u & nbrs_v;
                while common != 0 {
                    let w = common.trailing_zeros() as usize;
                    common &= common - 1;
                    let s_uw = if ((self.neg_adj[u] >> w) & 1) == 1 { -1i8 } else { 1i8 };
                    let s_vw = if ((self.neg_adj[v] >> w) & 1) == 1 { -1i8 } else { 1i8 };
                    if s_uv * s_uw * s_vw < 0 {
                        count += 1;
                    }
                }
            }
        }
        count
    }

    /// Exact structural balance test (Harary's theorem): checks whether there
    /// exists a 2-partition of vertices such that all `+1` edges lie inside a
    /// part and all `-1` edges cross between the two parts.
    pub fn is_structurally_balanced(&self) -> bool {
        let mut color = vec![0i8; self.n]; // 0 = unvisited, +1 / -1 = partition
        let mut stack = Vec::new();
        for start in 0..self.n {
            if color[start] != 0 {
                continue;
            }
            color[start] = 1;
            stack.push(start);
            while let Some(u) = stack.pop() {
                let cu = color[u];
                let mut pm = self.pos_adj[u];
                while pm != 0 {
                    let v = pm.trailing_zeros() as usize;
                    pm &= pm - 1;
                    if color[v] == 0 {
                        color[v] = cu;
                        stack.push(v);
                    } else if color[v] != cu {
                        return false;
                    }
                }
                let mut nm = self.neg_adj[u];
                while nm != 0 {
                    let v = nm.trailing_zeros() as usize;
                    nm &= nm - 1;
                    if color[v] == 0 {
                        color[v] = -cu;
                        stack.push(v);
                    } else if color[v] != -cu {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Upper bound on the frustration index (minimum number of edges to delete
    /// or flip to make the graph structurally balanced), via BFS initialization
    /// followed by greedy single-vertex partition flips.
    pub fn frustration_index_upper_bound(&self) -> usize {
        let mut color = vec![0i8; self.n];
        let mut stack = Vec::new();
        for start in 0..self.n {
            if color[start] != 0 {
                continue;
            }
            color[start] = 1;
            stack.push(start);
            while let Some(u) = stack.pop() {
                let cu = color[u];
                let mut pm = self.pos_adj[u];
                while pm != 0 {
                    let v = pm.trailing_zeros() as usize;
                    pm &= pm - 1;
                    if color[v] == 0 {
                        color[v] = cu;
                        stack.push(v);
                    }
                }
                let mut nm = self.neg_adj[u];
                while nm != 0 {
                    let v = nm.trailing_zeros() as usize;
                    nm &= nm - 1;
                    if color[v] == 0 {
                        color[v] = -cu;
                        stack.push(v);
                    }
                }
            }
        }

        // Greedy local improvement on partition signs.
        loop {
            let mut improved = false;
            for u in 0..self.n {
                let cu = color[u];
                let mut bad = 0usize;
                let mut good = 0usize;
                let mut pm = self.pos_adj[u];
                while pm != 0 {
                    let v = pm.trailing_zeros() as usize;
                    pm &= pm - 1;
                    if color[v] == cu {
                        good += 1;
                    } else {
                        bad += 1;
                    }
                }
                let mut nm = self.neg_adj[u];
                while nm != 0 {
                    let v = nm.trailing_zeros() as usize;
                    nm &= nm - 1;
                    if color[v] != cu {
                        good += 1;
                    } else {
                        bad += 1;
                    }
                }
                if bad > good {
                    color[u] = -cu;
                    improved = true;
                }
            }
            if !improved {
                break;
            }
        }

        let mut frustrated = 0usize;
        for u in 0..self.n {
            let cu = color[u];
            let mask_gt = if u + 1 < 128 { !0u128 << (u + 1) } else { 0 };
            let mut pm = self.pos_adj[u] & mask_gt;
            while pm != 0 {
                let v = pm.trailing_zeros() as usize;
                pm &= pm - 1;
                if color[v] != cu {
                    frustrated += 1;
                }
            }
            let mut nm = self.neg_adj[u] & mask_gt;
            while nm != 0 {
                let v = nm.trailing_zeros() as usize;
                nm &= nm - 1;
                if color[v] == cu {
                    frustrated += 1;
                }
            }
        }
        frustrated
    }

    fn edge_list(&self) -> Vec<(usize, usize)> {
        let mut out = Vec::with_capacity(self.edges);
        for u in 0..self.n {
            let mask_gt = if u + 1 < 128 { !0u128 << (u + 1) } else { 0 };
            let mut mask = (self.pos_adj[u] | self.neg_adj[u]) & mask_gt;
            while mask != 0 {
                let v = mask.trailing_zeros() as usize;
                mask &= mask - 1;
                out.push((u, v));
            }
        }
        out
    }

    /// Simulated annealing flipping edge signs to minimize frustrated triangles.
    /// Returns the final number of unbalanced triangles.
    pub fn balance_graph_sa(&mut self, max_iters: usize, seed: u64) -> usize {
        let edges = self.edge_list();
        if edges.is_empty() {
            return 0;
        }
        let mut cur = self.unbalanced_triangles();
        if cur == 0 && self.is_structurally_balanced() {
            return 0;
        }

        let mut rng = Rng::new(seed);
        let mut best_pos = self.pos_adj.clone();
        let mut best_neg = self.neg_adj.clone();
        let mut best = cur;
        let t_start = 2.0f64;
        let t_end = 0.05f64;

        for iter in 0..max_iters {
            let (u, v) = edges[rng.next_usize(edges.len())];
            let old_sign = self.sign(u, v).unwrap();
            let new_sign = -old_sign;
            self.add_signed_edge(u, v, new_sign);
            let next = self.unbalanced_triangles();
            let delta = next as f64 - cur as f64;
            let progress = iter as f64 / max_iters.max(1) as f64;
            let temp = t_start * (t_end / t_start).powf(progress);

            if delta <= 0.0 || rng.next_f64() < (-delta / temp).exp() {
                cur = next;
                if cur < best {
                    best = cur;
                    best_pos = self.pos_adj.clone();
                    best_neg = self.neg_adj.clone();
                }
                if cur == 0 && self.is_structurally_balanced() {
                    return 0;
                }
            } else {
                self.add_signed_edge(u, v, old_sign);
            }
        }

        self.pos_adj = best_pos;
        self.neg_adj = best_neg;
        best
    }
}

/// Undirected graph with edges colored in `0..k` (`n <= 128`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EdgeColoredGraph {
    n: usize,
    k: usize,
    color_adj: Vec<Vec<u128>>,
}

impl EdgeColoredGraph {
    pub fn empty(n: usize, k: usize) -> Self {
        assert!(n <= 128, "EdgeColoredGraph supports n <= 128");
        assert!(k >= 1, "EdgeColoredGraph requires k >= 1 colors");
        Self {
            n,
            k,
            color_adj: vec![vec![0; n]; k],
        }
    }

    pub fn complete_with_color(n: usize, k: usize, color: usize) -> Self {
        assert!(color < k);
        let mut g = Self::empty(n, k);
        for u in 0..n {
            for v in (u + 1)..n {
                g.set_color(u, v, color);
            }
        }
        g
    }

    #[inline]
    pub fn n(&self) -> usize {
        self.n
    }

    #[inline]
    pub fn k(&self) -> usize {
        self.k
    }

    pub fn set_color(&mut self, u: usize, v: usize, color: usize) -> bool {
        if u == v || u >= self.n || v >= self.n || color >= self.k {
            return false;
        }
        let bit_u = 1u128 << u;
        let bit_v = 1u128 << v;
        for adj in &mut self.color_adj {
            adj[u] &= !bit_v;
            adj[v] &= !bit_u;
        }
        self.color_adj[color][u] |= bit_v;
        self.color_adj[color][v] |= bit_u;
        true
    }

    pub fn color(&self, u: usize, v: usize) -> Option<usize> {
        if u >= self.n || v >= self.n {
            return None;
        }
        for c in 0..self.k {
            if ((self.color_adj[c][u] >> v) & 1) == 1 {
                return Some(c);
            }
        }
        None
    }

    /// Count monochromatic triangles of the given `color`.
    pub fn monochromatic_triangles(&self, color: usize) -> usize {
        if color >= self.k {
            return 0;
        }
        let adj = &self.color_adj[color];
        let mut sum = 0usize;
        for u in 0..self.n {
            let mask_gt = if u + 1 < 128 { !0u128 << (u + 1) } else { 0 };
            let mut m = adj[u] & mask_gt;
            while m != 0 {
                let v = m.trailing_zeros() as usize;
                m &= m - 1;
                sum += (adj[u] & adj[v]).count_ones() as usize;
            }
        }
        sum / 3
    }

    pub fn total_monochromatic_triangles(&self) -> usize {
        (0..self.k).map(|c| self.monochromatic_triangles(c)).sum()
    }

    /// Find a `k`-edge-coloring of `K_n` with zero monochromatic triangles via
    /// simulated annealing with O(1) bitset POPCNT Δ updates.
    pub fn find_ramsey_edge_coloring(
        n: usize,
        k: usize,
        max_iters: usize,
        seed: u64,
    ) -> Option<EdgeColoredGraph> {
        if n > 128 || k == 0 {
            return None;
        }
        if n < 3 {
            return Some(Self::complete_with_color(n, k, 0));
        }

        let mut rng = Rng::new(seed);
        let mut g = Self::empty(n, k);
        let mut edges = Vec::with_capacity(n * (n - 1) / 2);
        for u in 0..n {
            for v in (u + 1)..n {
                let c = rng.next_usize(k);
                g.set_color(u, v, c);
                edges.push((u, v));
            }
        }

        let mut cur = g.total_monochromatic_triangles() as isize;
        if cur == 0 {
            return Some(g);
        }
        if k == 1 {
            return None;
        }

        let t_start = 2.5f64;
        let t_end = 0.05f64;
        for iter in 0..max_iters {
            let (u, v) = edges[rng.next_usize(edges.len())];
            let old_c = g.color(u, v).unwrap();
            let offset = 1 + rng.next_usize(k - 1);
            let new_c = (old_c + offset) % k;

            let removed = (g.color_adj[old_c][u] & g.color_adj[old_c][v]).count_ones() as isize;
            let added = (g.color_adj[new_c][u] & g.color_adj[new_c][v]).count_ones() as isize;
            let delta = added - removed;

            let progress = iter as f64 / max_iters.max(1) as f64;
            let temp = t_start * (t_end / t_start).powf(progress);

            if delta <= 0 || rng.next_f64() < (-(delta as f64) / temp).exp() {
                g.set_color(u, v, new_c);
                cur += delta;
                if cur == 0 {
                    return Some(g);
                }
            }
        }

        None
    }
}

/// Undirected simple graph with `i64` edge weights (`n <= 128`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WeightedGraph {
    n: usize,
    adj: Vec<u128>,
    edges: Vec<(usize, usize, i64)>,
}

impl WeightedGraph {
    pub fn empty(n: usize) -> Self {
        assert!(n <= 128, "WeightedGraph supports n <= 128");
        Self {
            n,
            adj: vec![0; n],
            edges: Vec::new(),
        }
    }

    #[inline]
    pub fn n(&self) -> usize {
        self.n
    }

    #[inline]
    pub fn m(&self) -> usize {
        self.edges.len()
    }

    /// Add or update an undirected edge `(u, v)` with `weight`.
    pub fn add_edge(&mut self, u: usize, v: usize, weight: i64) -> bool {
        if u == v || u >= self.n || v >= self.n {
            return false;
        }
        let (a, b) = if u < v { (u, v) } else { (v, u) };
        if ((self.adj[a] >> b) & 1) == 1 {
            for e in &mut self.edges {
                if e.0 == a && e.1 == b {
                    e.2 = weight;
                    break;
                }
            }
            return true;
        }
        self.adj[a] |= 1u128 << b;
        self.adj[b] |= 1u128 << a;
        self.edges.push((a, b, weight));
        true
    }

    pub fn weight(&self, u: usize, v: usize) -> Option<i64> {
        if u >= self.n || v >= self.n {
            return None;
        }
        let (a, b) = if u < v { (u, v) } else { (v, u) };
        if ((self.adj[a] >> b) & 1) == 0 {
            return None;
        }
        self.edges
            .iter()
            .find(|e| e.0 == a && e.1 == b)
            .map(|e| e.2)
    }

    /// Detect whether the graph contains any negative-weight cycle using
    /// Bellman–Ford (treating each undirected edge as both directed arcs).
    /// Uses `i128` distances to prevent overflow on extreme `i64` weights.
    pub fn has_negative_cycle(&self) -> bool {
        if self.n == 0 || self.edges.is_empty() {
            return false;
        }
        let mut dist = vec![0i128; self.n];
        for _ in 0..self.n.saturating_sub(1) {
            let mut updated = false;
            for &(u, v, w) in &self.edges {
                let wi = w as i128;
                if dist[u] + wi < dist[v] {
                    dist[v] = dist[u] + wi;
                    updated = true;
                }
                if dist[v] + wi < dist[u] {
                    dist[u] = dist[v] + wi;
                    updated = true;
                }
            }
            if !updated {
                return false;
            }
        }
        for &(u, v, w) in &self.edges {
            let wi = w as i128;
            if dist[u] + wi < dist[v] || dist[v] + wi < dist[u] {
                return true;
            }
        }
        false
    }
}

/// Hypergraph on `n <= 128` vertices stored as a list of `u128` hyperedge masks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HyperGraph {
    n: usize,
    edges: Vec<u128>,
}

impl HyperGraph {
    pub fn empty(n: usize) -> Self {
        assert!(n <= 128, "HyperGraph supports n <= 128");
        Self {
            n,
            edges: Vec::new(),
        }
    }

    #[inline]
    pub fn n(&self) -> usize {
        self.n
    }

    pub fn add_edge(&mut self, mask: u128) -> bool {
        if mask == 0 || (mask & !all_mask(self.n)) != 0 {
            return false;
        }
        if self.edges.contains(&mask) {
            return false;
        }
        self.edges.push(mask);
        true
    }

    #[inline]
    pub fn edge_count(&self) -> usize {
        self.edges.len()
    }

    pub fn vertex_degree(&self, u: usize) -> usize {
        if u >= self.n {
            return 0;
        }
        let bit = 1u128 << u;
        self.edges.iter().filter(|&&e| (e & bit) != 0).count()
    }

    /// Returns `Some(r)` if every hyperedge has size `r`, or `None` if empty or non-uniform.
    pub fn is_uniform(&self) -> Option<usize> {
        let first = *self.edges.first()?;
        let r = first.count_ones() as usize;
        if self.edges.iter().all(|&e| e.count_ones() as usize == r) {
            Some(r)
        } else {
            None
        }
    }

    /// Exact 2-colorability (Property B) check via backtracking.
    ///
    /// Returns `Some(side_a)` if there exists a bipartition `(side_a, !side_a)`
    /// such that no hyperedge is monochromatic, or `None` otherwise.
    pub fn is_bipartite_2colorable(&self) -> Option<u128> {
        if self.edges.iter().any(|&e| e.count_ones() < 2) {
            return None;
        }
        if self.edges.is_empty() {
            return Some(0);
        }

        // Collect only vertices that actually appear in at least one hyperedge.
        let mut active_mask = 0u128;
        for &e in &self.edges {
            active_mask |= e;
        }
        let mut active = Vec::new();
        let mut m = active_mask;
        while m != 0 {
            let v = m.trailing_zeros() as usize;
            m &= m - 1;
            active.push(v);
        }

        fn backtrack(
            idx: usize,
            active: &[usize],
            edges: &[u128],
            assigned: u128,
            color_a: u128,
        ) -> Option<u128> {
            // Prune immediately if any hyperedge is already fully monochromatic.
            for &e in edges {
                if (e & assigned) == e {
                    let in_a = e & color_a;
                    if in_a == 0 || in_a == e {
                        return None;
                    }
                }
            }
            if idx == active.len() {
                return Some(color_a);
            }
            let v = active[idx];
            let bit = 1u128 << v;
            // Symmetry breaking: fix the first active vertex to side A.
            if idx == 0 {
                return backtrack(idx + 1, active, edges, assigned | bit, color_a | bit);
            }
            if let Some(sol) = backtrack(idx + 1, active, edges, assigned | bit, color_a | bit) {
                return Some(sol);
            }
            backtrack(idx + 1, active, edges, assigned | bit, color_a)
        }

        backtrack(0, &active, &self.edges, 0, 0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_graph_balance_and_sa() {
        let mut balanced = SignedGraph::empty(3);
        balanced.add_signed_edge(0, 1, 1);
        balanced.add_signed_edge(1, 2, -1);
        balanced.add_signed_edge(0, 2, -1);
        assert_eq!(balanced.unbalanced_triangles(), 0);
        assert!(balanced.is_structurally_balanced());
        assert_eq!(balanced.frustration_index_upper_bound(), 0);

        let mut frustrated = SignedGraph::empty(3);
        frustrated.add_signed_edge(0, 1, -1);
        frustrated.add_signed_edge(1, 2, -1);
        frustrated.add_signed_edge(0, 2, -1);
        assert_eq!(frustrated.unbalanced_triangles(), 1);
        assert!(!frustrated.is_structurally_balanced());
        assert_eq!(frustrated.frustration_index_upper_bound(), 1);

        let final_unbal = frustrated.balance_graph_sa(1_000, 42);
        assert_eq!(final_unbal, 0);
        assert!(frustrated.is_structurally_balanced());
    }

    #[test]
    fn edge_colored_ramsey_k5_2color() {
        let g = EdgeColoredGraph::find_ramsey_edge_coloring(5, 2, 10_000, 42)
            .expect("K_5 has a 2-coloring with zero monochromatic triangles");
        assert_eq!(g.n(), 5);
        assert_eq!(g.k(), 2);
        assert_eq!(g.monochromatic_triangles(0), 0);
        assert_eq!(g.monochromatic_triangles(1), 0);
        assert_eq!(g.total_monochromatic_triangles(), 0);
    }

    #[test]
    fn weighted_graph_negative_cycle_detection() {
        let mut pos = WeightedGraph::empty(4);
        pos.add_edge(0, 1, 2);
        pos.add_edge(1, 2, 3);
        pos.add_edge(2, 3, 4);
        assert_eq!(pos.weight(1, 0), Some(2));
        assert!(!pos.has_negative_cycle());

        let mut neg = WeightedGraph::empty(3);
        neg.add_edge(0, 1, 2);
        neg.add_edge(1, 2, -1);
        neg.add_edge(0, 2, 2);
        assert!(neg.has_negative_cycle());
    }

    #[test]
    fn hypergraph_uniform_and_2colorability() {
        // K_3 as a 2-uniform hypergraph is NOT 2-colorable.
        let mut k3 = HyperGraph::empty(3);
        k3.add_edge((1 << 0) | (1 << 1));
        k3.add_edge((1 << 1) | (1 << 2));
        k3.add_edge((1 << 0) | (1 << 2));
        assert_eq!(k3.edge_count(), 3);
        assert_eq!(k3.is_uniform(), Some(2));
        assert_eq!(k3.vertex_degree(0), 2);
        assert!(k3.is_bipartite_2colorable().is_none());

        // C_4 as a 2-uniform hypergraph IS 2-colorable.
        let mut c4 = HyperGraph::empty(4);
        c4.add_edge((1 << 0) | (1 << 1));
        c4.add_edge((1 << 1) | (1 << 2));
        c4.add_edge((1 << 2) | (1 << 3));
        c4.add_edge((1 << 3) | (1 << 0));
        assert_eq!(c4.is_uniform(), Some(2));
        let side_a = c4.is_bipartite_2colorable().expect("C_4 is 2-colorable");
        for e in &c4.edges {
            let in_a = e & side_a;
            assert!(in_a != 0 && in_a != *e);
        }

        // Fano plane (7 vertices, 7 lines of size 3) is 3-uniform and NOT 2-colorable!
        let mut fano = HyperGraph::empty(7);
        let lines = [
            [0, 1, 2],
            [0, 3, 4],
            [0, 5, 6],
            [1, 3, 5],
            [1, 4, 6],
            [2, 3, 6],
            [2, 4, 5],
        ];
        for [a, b, c] in lines {
            fano.add_edge((1 << a) | (1 << b) | (1 << c));
        }
        assert_eq!(fano.is_uniform(), Some(3));
        assert_eq!(fano.vertex_degree(0), 3);
        assert!(fano.is_bipartite_2colorable().is_none());
    }
}
