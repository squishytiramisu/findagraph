use crate::bits::Bits;
use crate::graph::Graph;

/// Exact degeneracy (k-core number) of an undirected graph via O(n + m) bucket peeling.
pub fn degeneracy<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    if n == 0 {
        return 0;
    }

    let mut deg = g.degrees();
    let max_deg = deg.iter().copied().max().unwrap_or(0);
    let mut buckets: Vec<Vec<usize>> = vec![Vec::new(); max_deg + 1];
    for (u, &d) in deg.iter().enumerate() {
        buckets[d].push(u);
    }

    let mut removed = vec![false; n];
    let mut cur_min = 0usize;
    let mut degen = 0usize;
    let mut remaining = n;

    while remaining > 0 {
        while cur_min < buckets.len() && buckets[cur_min].is_empty() {
            cur_min += 1;
        }
        let u = match buckets[cur_min].pop() {
            Some(v) => v,
            None => break,
        };
        if removed[u] || deg[u] != cur_min {
            continue;
        }
        removed[u] = true;
        remaining -= 1;
        if cur_min > degen {
            degen = cur_min;
        }
        let mut mask = g.row(u);
        while mask != B::ZERO {
            let v = mask.trailing_zeros() as usize;
            if !removed[v] {
                deg[v] -= 1;
                let nd = deg[v];
                buckets[nd].push(v);
                if nd < cur_min {
                    cur_min = nd;
                }
            }
            mask.clear_lowest();
        }
    }

    degen
}

/// Exact maximum matching size for an undirected graph.
/// Uses Kuhn's augmenting-path algorithm for bipartite graphs, and greedy-initialized
/// branch-and-bound with degree-1 reduction for general graphs.
pub fn max_matching_size<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    if n <= 1 || g.m() == 0 {
        return 0;
    }

    // Check bipartiteness and collect 2-coloring for exact polynomial-time matching.
    let mut color = vec![0u8; n]; // 0 = unvisited, 1 = left, 2 = right
    let mut is_bip = true;
    let mut stack = Vec::new();
    for start in 0..n {
        if color[start] != 0 {
            continue;
        }
        color[start] = 1;
        stack.push(start);
        while let Some(u) = stack.pop() {
            let next_c = 3 - color[u];
            let mut mask = g.row(u);
            while mask != B::ZERO {
                let v = mask.trailing_zeros() as usize;
                if color[v] == 0 {
                    color[v] = next_c;
                    stack.push(v);
                } else if color[v] != next_c {
                    is_bip = false;
                    break;
                }
                mask.clear_lowest();
            }
            if !is_bip {
                break;
            }
        }
        if !is_bip {
            break;
        }
    }

    let adj: Vec<B> = (0..n).map(|u| g.row(u)).collect();

    if is_bip {
        let mut left = Vec::new();
        for (u, &c) in color.iter().enumerate() {
            if c == 1 {
                left.push(u);
            }
        }
        let mut match_r = vec![usize::MAX; n];
        let mut matched = 0usize;
        for u in left {
            let mut visited = B::ZERO;
            if bip_augment(u, &adj, &mut match_r, &mut visited) {
                matched += 1;
            }
        }
        return matched;
    }

    let rem = B::first(n);
    let mut best = greedy_matching_size(&adj, rem);
    let max_possible = n / 2;
    if best == max_possible {
        return best;
    }
    mm_bnb(&adj, rem, 0, &mut best, max_possible);
    best
}

fn bip_augment<B: Bits>(u: usize, adj: &[B], match_r: &mut [usize], visited: &mut B) -> bool {
    let mut mask = adj[u] & !*visited;
    while mask != B::ZERO {
        let v = mask.trailing_zeros() as usize;
        *visited |= B::bit(v);
        if match_r[v] == usize::MAX || bip_augment(match_r[v], adj, match_r, visited) {
            match_r[v] = u;
            return true;
        }
        mask.clear_lowest();
    }
    false
}

fn greedy_matching_size<B: Bits>(adj: &[B], mut rem: B) -> usize {
    let mut count = 0usize;
    loop {
        let mut pick_u = usize::MAX;
        let mut pick_deg = usize::MAX;
        let mut scan = rem;
        while scan != B::ZERO {
            let u = scan.trailing_zeros() as usize;
            let d = (adj[u] & rem).count_ones() as usize;
            if d == 0 {
                rem &= !B::bit(u);
            } else if d < pick_deg {
                pick_deg = d;
                pick_u = u;
                if d == 1 {
                    break;
                }
            }
            scan.clear_lowest();
        }
        if pick_u == usize::MAX {
            break;
        }
        let mut nbrs = adj[pick_u] & rem;
        let mut pick_v = nbrs.trailing_zeros() as usize;
        let mut best_vdeg = (adj[pick_v] & rem).count_ones() as usize;
        nbrs.clear_lowest();
        while nbrs != B::ZERO {
            let v = nbrs.trailing_zeros() as usize;
            let vd = (adj[v] & rem).count_ones() as usize;
            if vd < best_vdeg {
                best_vdeg = vd;
                pick_v = v;
            }
            nbrs.clear_lowest();
        }
        rem &= !B::bit(pick_u);
        rem &= !B::bit(pick_v);
        count += 1;
    }
    count
}

fn mm_bnb<B: Bits>(adj: &[B], mut rem: B, mut cur: usize, best: &mut usize, global_max: usize) {
    // Strip isolated vertices and force-match degree-1 vertices.
    let mut active_count;
    let mut min_u;
    let mut min_deg;
    loop {
        let mut reduced = false;
        active_count = 0;
        min_u = usize::MAX;
        min_deg = usize::MAX;
        let mut scan = rem;
        while scan != B::ZERO {
            let u = scan.trailing_zeros() as usize;
            let nbrs = adj[u] & rem;
            let d = nbrs.count_ones() as usize;
            if d == 0 {
                rem &= !B::bit(u);
            } else if d == 1 {
                let v = nbrs.trailing_zeros() as usize;
                rem &= !B::bit(u);
                rem &= !B::bit(v);
                cur += 1;
                reduced = true;
                break;
            } else {
                active_count += 1;
                if d < min_deg {
                    min_deg = d;
                    min_u = u;
                }
            }
            scan.clear_lowest();
        }
        if !reduced {
            break;
        }
    }

    if cur > *best {
        *best = cur;
        if *best == global_max {
            return;
        }
    }
    if active_count < 2 || cur + active_count / 2 <= *best {
        return;
    }

    let u = min_u;
    let rem_no_u = rem & !B::bit(u);
    let mut nbrs = adj[u] & rem;
    while nbrs != B::ZERO {
        let v = nbrs.trailing_zeros() as usize;
        mm_bnb(adj, rem_no_u & !B::bit(v), cur + 1, best, global_max);
        if *best == global_max {
            return;
        }
        nbrs.clear_lowest();
    }
    // Option: leave u unmatched.
    mm_bnb(adj, rem_no_u, cur, best, global_max);
}

/// Exact minimum vertex cover size via bitset branch-and-bound with edge branching
/// and degree-1 reduction.
pub fn min_vertex_cover_size<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    if n <= 1 || g.m() == 0 {
        return 0;
    }
    let adj: Vec<B> = (0..n).map(|u| g.row(u)).collect();
    let rem = B::first(n);
    let mut best = greedy_vertex_cover_size(&adj, rem);
    vc_bnb(&adj, rem, 0, &mut best);
    best
}

fn greedy_vertex_cover_size<B: Bits>(adj: &[B], mut rem: B) -> usize {
    let mut count = 0usize;
    loop {
        let mut best_u = usize::MAX;
        let mut best_deg = 0usize;
        let mut scan = rem;
        while scan != B::ZERO {
            let u = scan.trailing_zeros() as usize;
            let d = (adj[u] & rem).count_ones() as usize;
            if d == 0 {
                rem &= !B::bit(u);
            } else if d > best_deg {
                best_deg = d;
                best_u = u;
            }
            scan.clear_lowest();
        }
        if best_u == usize::MAX {
            break;
        }
        rem &= !B::bit(best_u);
        count += 1;
    }
    count
}

fn vc_bnb<B: Bits>(adj: &[B], mut rem: B, mut cur: usize, best: &mut usize) {
    // Strip isolated vertices and apply degree-1 reduction (always take the neighbor).
    let mut max_u;
    let mut max_deg;
    let mut edge_sum;
    loop {
        let mut reduced = false;
        max_u = usize::MAX;
        max_deg = 0;
        edge_sum = 0;
        let mut scan = rem;
        while scan != B::ZERO {
            let u = scan.trailing_zeros() as usize;
            let nbrs = adj[u] & rem;
            let d = nbrs.count_ones() as usize;
            if d == 0 {
                rem &= !B::bit(u);
            } else if d == 1 {
                let v = nbrs.trailing_zeros() as usize;
                rem &= !B::bit(u);
                rem &= !B::bit(v);
                cur += 1;
                if cur >= *best {
                    return;
                }
                reduced = true;
                break;
            } else {
                edge_sum += d;
                if d > max_deg {
                    max_deg = d;
                    max_u = u;
                }
            }
            scan.clear_lowest();
        }
        if !reduced {
            break;
        }
    }

    if edge_sum == 0 {
        if cur < *best {
            *best = cur;
        }
        return;
    }

    let rem_edges = edge_sum / 2;
    let deg_lb = (rem_edges + max_deg - 1) / max_deg;
    if cur + deg_lb >= *best {
        return;
    }
    let mm_lb = greedy_matching_size(adj, rem);
    if cur + mm_lb >= *best {
        return;
    }

    // Branch on max-degree vertex u: either include u, or exclude u and include all N(u).
    let u = max_u;
    let nbrs = adj[u] & rem;
    let rem_no_u = rem & !B::bit(u);

    vc_bnb(adj, rem_no_u, cur + 1, best);

    let nd = nbrs.count_ones() as usize;
    if cur + nd < *best {
        vc_bnb(adj, rem_no_u & !nbrs, cur + nd, best);
    }
}

/// Exact domination number γ(G) via bitset branch-and-bound over closed neighborhoods N[u].
pub fn domination_number<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    if n == 0 {
        return 0;
    }
    let closed: Vec<B> = (0..n).map(|u| g.row(u) | B::bit(u)).collect();
    let mut undom = B::first(n);
    let mut avail = undom;
    let mut forced = 0usize;

    // Isolated vertices must dominate themselves.
    for u in 0..n {
        if g.row(u) == B::ZERO {
            undom &= !B::bit(u);
            avail &= !B::bit(u);
            forced += 1;
        }
    }

    let mut best = forced + greedy_domination_size(&closed, undom, avail);
    dom_bnb(&closed, undom, avail, forced, &mut best);
    best
}

fn greedy_domination_size<B: Bits>(closed: &[B], mut undom: B, mut avail: B) -> usize {
    let mut count = 0usize;
    while undom != B::ZERO {
        let mut best_v = usize::MAX;
        let mut best_cov = 0usize;
        let mut scan = avail;
        while scan != B::ZERO {
            let v = scan.trailing_zeros() as usize;
            let cov = (closed[v] & undom).count_ones() as usize;
            if cov > best_cov {
                best_cov = cov;
                best_v = v;
            }
            scan.clear_lowest();
        }
        if best_v == usize::MAX {
            break;
        }
        undom &= !closed[best_v];
        avail &= !B::bit(best_v);
        count += 1;
    }
    count
}

fn dom_bnb<B: Bits>(closed: &[B], undom: B, avail: B, cur: usize, best: &mut usize) {
    if undom == B::ZERO {
        if cur < *best {
            *best = cur;
        }
        return;
    }
    if cur + 1 >= *best {
        // Still allow cur + 1 == *best only if it improves, which it can't.
        return;
    }

    // Compute maximum coverage of any available vertex for lower bound pruning.
    let mut max_cov = 0usize;
    let mut useful = B::ZERO;
    let mut scan_a = avail;
    while scan_a != B::ZERO {
        let v = scan_a.trailing_zeros() as usize;
        let cov = (closed[v] & undom).count_ones() as usize;
        if cov > 0 {
            useful |= B::bit(v);
            if cov > max_cov {
                max_cov = cov;
            }
        }
        scan_a.clear_lowest();
    }
    if max_cov == 0 {
        return;
    }
    let undom_cnt = undom.count_ones() as usize;
    let lb = (undom_cnt + max_cov - 1) / max_cov;
    if cur + lb >= *best {
        return;
    }

    // Pick undominated vertex u with the fewest available closed-neighborhood candidates.
    let mut pick_u = usize::MAX;
    let mut pick_cands = B::ZERO;
    let mut min_cnt = usize::MAX;
    let mut scan_u = undom;
    while scan_u != B::ZERO {
        let u = scan_u.trailing_zeros() as usize;
        let cands = closed[u] & useful;
        let cnt = cands.count_ones() as usize;
        if cnt == 0 {
            return; // infeasible
        }
        if cnt < min_cnt {
            min_cnt = cnt;
            pick_u = u;
            pick_cands = cands;
            if cnt == 1 {
                break;
            }
        }
        scan_u.clear_lowest();
    }

    if pick_u == usize::MAX {
        return;
    }

    // Collect candidates sorted by descending coverage of `undom`.
    let mut cands = vec![(0usize, 0usize); pick_cands.count_ones() as usize];
    let mut ncands = 0usize;
    let mut cm = pick_cands;
    while cm != B::ZERO {
        let v = cm.trailing_zeros() as usize;
        let cov = (closed[v] & undom).count_ones() as usize;
        cands[ncands] = (cov, v);
        ncands += 1;
        cm.clear_lowest();
    }
    cands[..ncands].sort_unstable_by(|a, b| b.0.cmp(&a.0));

    let mut next_avail = useful;
    for &(_, v) in &cands[..ncands] {
        next_avail &= !B::bit(v);
        dom_bnb(closed, undom & !closed[v], next_avail, cur + 1, best);
    }
}

/// Exact feedback vertex set size: minimum number of vertices to remove to make `g` acyclic.
pub fn feedback_vertex_set_size<B: Bits>(g: &Graph<B>) -> usize {
    let n = g.n();
    if n <= 2 || g.m() <= 2 {
        return 0;
    }
    let adj: Vec<B> = (0..n).map(|u| g.row(u)).collect();
    let rem = peel_leaves(&adj, B::first(n));
    if rem == B::ZERO {
        return 0;
    }
    let mut best = greedy_fvs_size(&adj, rem);
    let mut dist = vec![usize::MAX; n];
    let mut parent = vec![usize::MAX; n];
    let mut queue = Vec::with_capacity(n);
    fvs_bnb(&adj, rem, B::ZERO, 0, &mut best, &mut dist, &mut parent, &mut queue);
    best
}

fn peel_leaves<B: Bits>(adj: &[B], mut rem: B) -> B {
    loop {
        let mut changed = false;
        let mut scan = rem;
        while scan != B::ZERO {
            let u = scan.trailing_zeros() as usize;
            if (adj[u] & rem).count_ones() <= 1 {
                rem &= !B::bit(u);
                changed = true;
            }
            scan.clear_lowest();
        }
        if !changed {
            break;
        }
    }
    rem
}

fn greedy_fvs_size<B: Bits>(adj: &[B], mut rem: B) -> usize {
    let mut count = 0usize;
    loop {
        rem = peel_leaves(adj, rem);
        if rem == B::ZERO {
            break;
        }
        let mut best_u = usize::MAX;
        let mut best_deg = 0usize;
        let mut scan = rem;
        while scan != B::ZERO {
            let u = scan.trailing_zeros() as usize;
            let d = (adj[u] & rem).count_ones() as usize;
            if d > best_deg {
                best_deg = d;
                best_u = u;
            }
            scan.clear_lowest();
        }
        if best_u == usize::MAX {
            break;
        }
        rem &= !B::bit(best_u);
        count += 1;
    }
    count
}

/// Finds a shortest cycle in the induced subgraph `adj[rem]`, returning its vertex bitmask.
fn find_short_cycle<B: Bits>(
    adj: &[B],
    rem: B,
    dist: &mut [usize],
    parent: &mut [usize],
    queue: &mut Vec<usize>,
) -> Option<B> {
    let mut best_len = usize::MAX;
    let mut best_mask = B::ZERO;

    let mut scan = rem;
    while scan != B::ZERO {
        let s = scan.trailing_zeros() as usize;
        queue.clear();
        dist[s] = 0;
        parent[s] = usize::MAX;
        queue.push(s);

        let mut head = 0;
        while head < queue.len() {
            let u = queue[head];
            head += 1;
            if dist[u] * 2 >= best_len {
                break;
            }
            let mut nbrs = adj[u] & rem;
            while nbrs != B::ZERO {
                let v = nbrs.trailing_zeros() as usize;
                if dist[v] == usize::MAX {
                    dist[v] = dist[u] + 1;
                    parent[v] = u;
                    queue.push(v);
                } else if parent[u] != v {
                    let cyc_len = dist[u] + dist[v] + 1;
                    if cyc_len < best_len {
                        let mut mask = B::ZERO;
                        let mut a = u;
                        let mut b = v;
                        while dist[a] > dist[b] {
                            mask |= B::bit(a);
                            a = parent[a];
                        }
                        while dist[b] > dist[a] {
                            mask |= B::bit(b);
                            b = parent[b];
                        }
                        while a != b {
                            mask |= B::bit(a) | B::bit(b);
                            a = parent[a];
                            b = parent[b];
                        }
                        mask |= B::bit(a);
                        // Verify it is a simple cycle (no repeated ancestor before LCA).
                        if mask.count_ones() as usize == cyc_len {
                            best_len = cyc_len;
                            best_mask = mask;
                        }
                    }
                }
                nbrs.clear_lowest();
            }
        }
        for &w in queue.iter() {
            dist[w] = usize::MAX;
            parent[w] = usize::MAX;
        }
        if best_len == 3 {
            return Some(best_mask);
        }
        scan.clear_lowest();
    }

    if best_len == usize::MAX {
        None
    } else {
        Some(best_mask)
    }
}

#[allow(clippy::too_many_arguments)]
fn fvs_bnb<B: Bits>(
    adj: &[B],
    mut rem: B,
    mut fixed: B,
    cur: usize,
    best: &mut usize,
    dist: &mut [usize],
    parent: &mut [usize],
    queue: &mut Vec<usize>,
) {
    rem = peel_leaves(adj, rem);
    if rem == B::ZERO {
        if cur < *best {
            *best = cur;
        }
        return;
    }
    if cur + 1 >= *best {
        return;
    }
    fixed &= rem;

    // Sound degree-based lower bound: deleting k vertices removes at most sum(top-k degrees)
    // edges and k vertices; remainder must satisfy remaining_edges <= remaining_vertices - 1.
    let nv = rem.count_ones() as usize;
    let mut degs = vec![0usize; nv];
    let mut ndegs = 0usize;
    let mut edge_sum = 0usize;
    let mut scan = rem;
    while scan != B::ZERO {
        let u = scan.trailing_zeros() as usize;
        let d = (adj[u] & rem).count_ones() as usize;
        edge_sum += d;
        if !fixed.has(u) {
            degs[ndegs] = d;
            ndegs += 1;
        }
        scan.clear_lowest();
    }
    let ne = edge_sum / 2;
    if ne >= nv {
        let need = ne - nv + 1;
        degs[..ndegs].sort_unstable_by(|a, b| b.cmp(a));
        let mut gained = 0usize;
        let mut lb = 0usize;
        for &d in &degs[..ndegs] {
            if gained >= need {
                break;
            }
            gained += d.saturating_sub(1);
            lb += 1;
        }
        if gained < need || cur + lb >= *best {
            return;
        }
    }

    let cyc = match find_short_cycle(adj, rem, dist, parent, queue) {
        Some(c) => c,
        None => {
            if cur < *best {
                *best = cur;
            }
            return;
        }
    };

    let branchable = cyc & !fixed;
    if branchable == B::ZERO {
        return; // Entire cycle is fixed in the forest -> infeasible.
    }

    let mut cands = vec![(0usize, 0usize); branchable.count_ones() as usize];
    let mut ncands = 0usize;
    let mut bm = branchable;
    while bm != B::ZERO {
        let u = bm.trailing_zeros() as usize;
        let d = (adj[u] & rem).count_ones() as usize;
        cands[ncands] = (d, u);
        ncands += 1;
        bm.clear_lowest();
    }
    cands[..ncands].sort_unstable_by(|a, b| b.0.cmp(&a.0));

    let mut next_fixed = fixed;
    for &(_, u) in &cands[..ncands] {
        fvs_bnb(adj, rem & !B::bit(u), next_fixed, cur + 1, best, dist, parent, queue);
        next_fixed |= B::bit(u);
    }
}

/// Compact simple directed graph using `u128` adjacency bitsets (supports n <= 128).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitDigraph {
    n: usize,
    out_adj: Vec<u128>,
    in_adj: Vec<u128>,
    arcs: usize,
}

impl BitDigraph {
    pub fn empty(n: usize) -> Self {
        assert!(n <= 128, "BitDigraph currently supports n <= 128");
        Self {
            n,
            out_adj: vec![0; n],
            in_adj: vec![0; n],
            arcs: 0,
        }
    }

    #[inline]
    pub fn n(&self) -> usize {
        self.n
    }

    #[inline]
    pub fn m(&self) -> usize {
        self.arcs
    }

    pub fn add_arc(&mut self, u: usize, v: usize) -> bool {
        if u == v || self.has_arc(u, v) {
            return false;
        }
        self.out_adj[u] |= 1u128 << v;
        self.in_adj[v] |= 1u128 << u;
        self.arcs += 1;
        true
    }

    #[inline]
    pub fn has_arc(&self, u: usize, v: usize) -> bool {
        (self.out_adj[u] >> v) & 1 == 1
    }

    #[inline]
    pub fn out_deg(&self, u: usize) -> usize {
        self.out_adj[u].count_ones() as usize
    }

    #[inline]
    pub fn in_deg(&self, u: usize) -> usize {
        self.in_adj[u].count_ones() as usize
    }

    /// Returns a topological ordering using Kahn's algorithm, or `None` if the graph has a cycle.
    pub fn topological_sort(&self) -> Option<Vec<usize>> {
        let mut indeg: Vec<usize> = (0..self.n).map(|u| self.in_deg(u)).collect();
        let mut queue = Vec::with_capacity(self.n);
        for (u, &d) in indeg.iter().enumerate() {
            if d == 0 {
                queue.push(u);
            }
        }
        let mut head = 0usize;
        while head < queue.len() {
            let u = queue[head];
            head += 1;
            let mut mask = self.out_adj[u];
            while mask != 0 {
                let v = mask.trailing_zeros() as usize;
                indeg[v] -= 1;
                if indeg[v] == 0 {
                    queue.push(v);
                }
                mask &= mask - 1;
            }
        }
        if queue.len() == self.n {
            Some(queue)
        } else {
            None
        }
    }

    /// Returns `true` iff the digraph is acyclic (a DAG).
    pub fn is_dag(&self) -> bool {
        self.topological_sort().is_some()
    }

    /// Returns strongly connected components using Tarjan's algorithm.
    pub fn strongly_connected_components(&self) -> Vec<Vec<usize>> {
        let n = self.n;
        let mut index = 0usize;
        let mut indices = vec![usize::MAX; n];
        let mut lowlink = vec![0usize; n];
        let mut on_stack = vec![false; n];
        let mut stack = Vec::with_capacity(n);
        let mut sccs = Vec::new();

        fn strong_connect(
            v: usize,
            out_adj: &[u128],
            index: &mut usize,
            indices: &mut [usize],
            lowlink: &mut [usize],
            on_stack: &mut [bool],
            stack: &mut Vec<usize>,
            sccs: &mut Vec<Vec<usize>>,
        ) {
            indices[v] = *index;
            lowlink[v] = *index;
            *index += 1;
            stack.push(v);
            on_stack[v] = true;

            let mut mask = out_adj[v];
            while mask != 0 {
                let w = mask.trailing_zeros() as usize;
                if indices[w] == usize::MAX {
                    strong_connect(w, out_adj, index, indices, lowlink, on_stack, stack, sccs);
                    lowlink[v] = lowlink[v].min(lowlink[w]);
                } else if on_stack[w] {
                    lowlink[v] = lowlink[v].min(indices[w]);
                }
                mask &= mask - 1;
            }

            if lowlink[v] == indices[v] {
                let mut comp = Vec::new();
                while let Some(w) = stack.pop() {
                    on_stack[w] = false;
                    comp.push(w);
                    if w == v {
                        break;
                    }
                }
                sccs.push(comp);
            }
        }

        for v in 0..n {
            if indices[v] == usize::MAX {
                strong_connect(
                    v,
                    &self.out_adj,
                    &mut index,
                    &mut indices,
                    &mut lowlink,
                    &mut on_stack,
                    &mut stack,
                    &mut sccs,
                );
            }
        }

        sccs
    }

    /// Returns `true` iff the digraph is strongly connected.
    pub fn is_strongly_connected(&self) -> bool {
        self.n <= 1 || self.strongly_connected_components().len() == 1
    }

    /// Returns `true` iff for every distinct pair (u, v), exactly one of (u, v) or (v, u) is an arc.
    pub fn is_tournament(&self) -> bool {
        let expected_arcs = self.n.saturating_mul(self.n.saturating_sub(1)) / 2;
        if self.arcs != expected_arcs {
            return false;
        }
        for u in 0..self.n {
            if (self.out_adj[u] & self.in_adj[u]) != 0 {
                return false;
            }
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::BitGraph;

    fn path(n: usize) -> BitGraph {
        let mut g = BitGraph::empty(n);
        for i in 0..n.saturating_sub(1) {
            g.add_edge(i, i + 1);
        }
        g
    }

    fn cycle(n: usize) -> BitGraph {
        let mut g = path(n);
        if n >= 3 {
            g.add_edge(n - 1, 0);
        }
        g
    }

    fn complete(n: usize) -> BitGraph {
        let mut g = BitGraph::empty(n);
        for u in 0..n {
            for v in (u + 1)..n {
                g.add_edge(u, v);
            }
        }
        g
    }

    fn petersen() -> BitGraph {
        let mut g = BitGraph::empty(10);
        for i in 0..5 {
            g.add_edge(i, (i + 1) % 5);
            g.add_edge(i, i + 5);
            g.add_edge(i + 5, ((i + 2) % 5) + 5);
        }
        g
    }

    #[test]
    fn test_degeneracy() {
        // Tree (path P_5) has degeneracy 1.
        let tree = path(5);
        assert_eq!(degeneracy(&tree), 1);

        // C_5 has degeneracy 2.
        assert_eq!(degeneracy(&cycle(5)), 2);

        // K_5 has degeneracy 4.
        assert_eq!(degeneracy(&complete(5)), 4);
    }

    #[test]
    fn test_vertex_cover_and_max_matching() {
        let k4 = complete(4);
        assert_eq!(min_vertex_cover_size(&k4), 3);
        assert_eq!(max_matching_size(&k4), 2);

        let c5 = cycle(5);
        assert_eq!(min_vertex_cover_size(&c5), 3);
        assert_eq!(max_matching_size(&c5), 2);

        let p4 = path(4);
        assert_eq!(min_vertex_cover_size(&p4), 2);
        assert_eq!(max_matching_size(&p4), 2);
    }

    #[test]
    fn test_domination_number() {
        assert_eq!(domination_number(&complete(5)), 1);
        assert_eq!(domination_number(&cycle(6)), 2);
        assert_eq!(domination_number(&path(4)), 2);
        assert_eq!(domination_number(&petersen()), 3);
    }

    #[test]
    fn test_feedback_vertex_set_size() {
        assert_eq!(feedback_vertex_set_size(&path(6)), 0);
        assert_eq!(feedback_vertex_set_size(&cycle(5)), 1);
        assert_eq!(feedback_vertex_set_size(&complete(4)), 2);
    }

    #[test]
    fn test_bit_digraph_dag_scc_tournament() {
        // DAG: 0 -> 1 -> 2, 0 -> 2.
        let mut dag = BitDigraph::empty(3);
        assert!(dag.add_arc(0, 1));
        assert!(dag.add_arc(1, 2));
        assert!(dag.add_arc(0, 2));
        assert!(!dag.add_arc(0, 1)); // duplicate
        assert!(!dag.add_arc(1, 1)); // self-loop
        assert_eq!(dag.n(), 3);
        assert_eq!(dag.m(), 3);
        assert_eq!(dag.out_deg(0), 2);
        assert_eq!(dag.in_deg(2), 2);
        assert!(dag.has_arc(0, 1));
        assert!(!dag.has_arc(1, 0));
        assert!(dag.is_dag());
        assert_eq!(dag.topological_sort(), Some(vec![0, 1, 2]));
        assert!(!dag.is_strongly_connected());
        assert!(dag.is_tournament());

        // 2-SCC graph: {0, 1} <-> and {2, 3} <-> with bridge 1 -> 2.
        let mut dg = BitDigraph::empty(4);
        dg.add_arc(0, 1);
        dg.add_arc(1, 0);
        dg.add_arc(1, 2);
        dg.add_arc(2, 3);
        dg.add_arc(3, 2);
        assert!(!dg.is_dag());
        assert_eq!(dg.topological_sort(), None);
        assert!(!dg.is_strongly_connected());
        assert!(!dg.is_tournament());
        let mut sccs = dg.strongly_connected_components();
        for c in &mut sccs {
            c.sort_unstable();
        }
        sccs.sort();
        assert_eq!(sccs, vec![vec![0, 1], vec![2, 3]]);

        // Directed 3-cycle is both strongly connected and a tournament.
        let mut t3 = BitDigraph::empty(3);
        t3.add_arc(0, 1);
        t3.add_arc(1, 2);
        t3.add_arc(2, 0);
        assert!(!t3.is_dag());
        assert!(t3.is_strongly_connected());
        assert!(t3.is_tournament());
    }
}
