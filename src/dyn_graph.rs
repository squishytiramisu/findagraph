use crate::graph::BitGraph;

/// Dynamically sized undirected simple graph using flat word-packed `Vec<u64>` adjacency rows.
/// Supports arbitrary `n` (lifting `BitGraph`'s `n <= 128` ceiling) while keeping fast
/// word-level bitwise operations and `u64::count_ones` POPCNT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DynGraph {
    n: usize,
    words_per_row: usize,
    adj: Vec<u64>,
    edges: usize,
}

impl DynGraph {
    pub fn empty(n: usize) -> Self {
        let words_per_row = n.div_ceil(64);
        Self {
            n,
            words_per_row,
            adj: vec![0u64; n * words_per_row],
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
    fn row(&self, u: usize) -> &[u64] {
        let start = u * self.words_per_row;
        &self.adj[start..start + self.words_per_row]
    }

    #[inline]
    fn row_mut(&mut self, u: usize) -> &mut [u64] {
        let start = u * self.words_per_row;
        &mut self.adj[start..start + self.words_per_row]
    }

    #[inline]
    pub fn has_edge(&self, u: usize, v: usize) -> bool {
        let word = v / 64;
        let bit = v % 64;
        (self.row(u)[word] >> bit) & 1 == 1
    }

    pub fn add_edge(&mut self, u: usize, v: usize) -> bool {
        if u == v || self.has_edge(u, v) {
            return false;
        }
        let (uw, ub) = (u / 64, u % 64);
        let (vw, vb) = (v / 64, v % 64);
        self.row_mut(u)[vw] |= 1u64 << vb;
        self.row_mut(v)[uw] |= 1u64 << ub;
        self.edges += 1;
        true
    }

    pub fn remove_edge(&mut self, u: usize, v: usize) -> bool {
        if !self.has_edge(u, v) {
            return false;
        }
        let (uw, ub) = (u / 64, u % 64);
        let (vw, vb) = (v / 64, v % 64);
        self.row_mut(u)[vw] &= !(1u64 << vb);
        self.row_mut(v)[uw] &= !(1u64 << ub);
        self.edges -= 1;
        true
    }

    #[inline]
    pub fn degree(&self, u: usize) -> usize {
        self.row(u).iter().map(|w| w.count_ones() as usize).sum()
    }

    pub fn degrees(&self) -> Vec<usize> {
        (0..self.n).map(|u| self.degree(u)).collect()
    }

    /// Count of common neighbors between `u` and `v` via `u64::count_ones` across words.
    #[inline]
    pub fn common_neighbors(&self, u: usize, v: usize) -> usize {
        let ru = self.row(u);
        let rv = self.row(v);
        let mut sum = 0usize;
        for i in 0..self.words_per_row {
            sum += (ru[i] & rv[i]).count_ones() as usize;
        }
        sum
    }

    /// Degree-preserving 2-switch: replace `(u, v), (x, y)` with `(u, y), (x, v)`.
    /// Returns `false` if preconditions fail (not simple / missing edges / duplicate vertices).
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

    pub fn is_connected(&self) -> bool {
        if self.n <= 1 {
            return true;
        }
        let mut visited = vec![false; self.n];
        let mut stack = vec![0usize];
        visited[0] = true;
        let mut seen = 1usize;

        while let Some(u) = stack.pop() {
            let row = self.row(u);
            for (wi, &word) in row.iter().enumerate() {
                let mut mask = word;
                while mask != 0 {
                    let bit = mask.trailing_zeros() as usize;
                    let v = wi * 64 + bit;
                    if !visited[v] {
                        visited[v] = true;
                        seen += 1;
                        stack.push(v);
                    }
                    mask &= mask - 1;
                }
            }
        }

        seen == self.n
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
                let row = self.row(u);
                for (wi, &word) in row.iter().enumerate() {
                    let mut mask = word;
                    while mask != 0 {
                        let bit = mask.trailing_zeros() as usize;
                        let v = wi * 64 + bit;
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
        }
        true
    }

    pub fn total_triangles(&self) -> usize {
        let mut sum = 0usize;
        for u in 0..self.n {
            let row = self.row(u);
            let start_word = (u + 1) / 64;
            let start_bit = (u + 1) % 64;
            for (wi, &word) in row.iter().enumerate().skip(start_word) {
                let mut mask = if wi == start_word {
                    word & (!0u64 << start_bit)
                } else {
                    word
                };
                while mask != 0 {
                    let bit = mask.trailing_zeros() as usize;
                    let v = wi * 64 + bit;
                    sum += self.common_neighbors(u, v);
                    mask &= mask - 1;
                }
            }
        }
        sum / 3
    }

    pub fn from_bitgraph(bg: &BitGraph) -> Self {
        let n = bg.n();
        let mut dg = Self::empty(n);
        for u in 0..n {
            if u + 1 >= n {
                break;
            }
            let mut mask = bg.row(u) & (!0u128 << (u + 1));
            while mask != 0 {
                let v = mask.trailing_zeros() as usize;
                dg.add_edge(u, v);
                mask &= mask - 1;
            }
        }
        dg
    }

    pub fn to_bitgraph(&self) -> Option<BitGraph> {
        if self.n > 128 {
            return None;
        }
        let mut bg = BitGraph::empty(self.n);
        for u in 0..self.n {
            let row = self.row(u);
            let start_word = (u + 1) / 64;
            let start_bit = (u + 1) % 64;
            for (wi, &word) in row.iter().enumerate().skip(start_word) {
                let mut mask = if wi == start_word {
                    word & (!0u64 << start_bit)
                } else {
                    word
                };
                while mask != 0 {
                    let bit = mask.trailing_zeros() as usize;
                    let v = wi * 64 + bit;
                    bg.add_edge(u, v);
                    mask &= mask - 1;
                }
            }
        }
        Some(bg)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn circulant_dyn(n: usize, k: usize) -> DynGraph {
        assert_eq!((n * k) % 2, 0);
        let mut g = DynGraph::empty(n);
        let half = k / 2;
        for u in 0..n {
            for d in 1..=half {
                g.add_edge(u, (u + d) % n);
            }
        }
        if k % 2 == 1 {
            let opp = n / 2;
            for u in 0..opp {
                g.add_edge(u, u + opp);
            }
        }
        g
    }

    #[test]
    fn n200_cycle_and_two_switch() {
        let n = 200;
        let mut g = circulant_dyn(n, 2); // C_200
        assert_eq!(g.n(), n);
        assert_eq!(g.m(), n);
        assert!(g.degrees().into_iter().all(|d| d == 2));
        assert!(g.is_connected());
        assert!(g.is_bipartite());
        assert_eq!(g.total_triangles(), 0);
        assert!(g.to_bitgraph().is_none());

        // Common neighbor across word boundaries: 63 and 65 share vertex 64.
        assert_eq!(g.common_neighbors(63, 65), 1);
        assert_eq!(g.common_neighbors(127, 129), 1);
        assert_eq!(g.common_neighbors(199, 1), 1);

        let before = g.degrees();
        assert!(g.two_switch(0, 1, 100, 101));
        assert_eq!(g.degrees(), before);
        assert!(!g.has_edge(0, 1));
        assert!(!g.has_edge(100, 101));
        assert!(g.has_edge(0, 101));
        assert!(g.has_edge(100, 1));
        assert_eq!(g.m(), n);

        // Invalid 2-switch leaves graph unchanged.
        assert!(!g.two_switch(0, 101, 101, 102));
        assert_eq!(g.m(), n);
    }

    #[test]
    fn n300_regular_triangles_and_disconnect() {
        let n = 300;
        let mut g = circulant_dyn(n, 4); // each u connected to u±1, u±2
        assert_eq!(g.n(), n);
        assert_eq!(g.m(), 600);
        assert!(g.degrees().into_iter().all(|d| d == 4));
        assert!(g.is_connected());
        assert!(!g.is_bipartite());
        // Triangles are (u, u+1, u+2) for each u in 0..300 => 300 triangles.
        assert_eq!(g.total_triangles(), n);

        // Odd cycle at 0-1-2 breaks bipartiteness; removing all edges makes it bipartite & disconnected.
        assert!(g.remove_edge(0, 1));
        assert!(!g.remove_edge(0, 1));
        assert_eq!(g.m(), 599);

        let mut disc = DynGraph::empty(n);
        disc.add_edge(0, 1);
        disc.add_edge(1, 2);
        disc.add_edge(2, 0);
        disc.add_edge(250, 251);
        assert!(!disc.is_connected());
        assert!(!disc.is_bipartite());
        assert_eq!(disc.total_triangles(), 1);
    }

    #[test]
    fn bitgraph_roundtrip() {
        let mut bg = BitGraph::empty(128);
        for i in 0..128 {
            bg.add_edge(i, (i + 1) % 128);
        }
        bg.add_edge(0, 63);
        bg.add_edge(0, 64);
        bg.add_edge(63, 64);

        let dg = DynGraph::from_bitgraph(&bg);
        assert_eq!(dg.n(), 128);
        assert_eq!(dg.m(), bg.m());
        assert_eq!(dg.degrees(), bg.degrees());
        assert_eq!(dg.total_triangles(), 1);
        assert_eq!(dg.is_connected(), bg.is_connected());
        assert_eq!(dg.is_bipartite(), bg.is_bipartite());

        let back = dg.to_bitgraph().expect("n=128 fits in BitGraph");
        assert_eq!(back, bg);

        let mut bg127 = BitGraph::empty(127);
        for i in 0..127 {
            bg127.add_edge(i, (i + 1) % 127);
        }
        bg127.add_edge(0, 63);
        bg127.add_edge(0, 64);
        bg127.add_edge(63, 64);
        let dg127 = DynGraph::from_bitgraph(&bg127);
        assert_eq!(dg127.total_triangles() as u64, bg127.total_triangles());
        assert_eq!(dg127.to_bitgraph().unwrap(), bg127);

        let empty_dg = DynGraph::empty(0);
        assert_eq!(empty_dg.to_bitgraph().unwrap(), BitGraph::empty(0));
        assert!(empty_dg.is_connected());
        assert!(empty_dg.is_bipartite());
        assert_eq!(empty_dg.total_triangles(), 0);
    }
}
