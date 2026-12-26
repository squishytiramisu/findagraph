//! Exact topology & Hamiltonicity algorithms (pure Rust `std`),
//! plus Benchmark B10: Tutte's 46-vertex cubic, 3-connected, planar,
//! non-Hamiltonian counterexample to Tait's conjecture.

use crate::bits::Bits;
use crate::graph::{BitGraph, Graph};

/// Fast bitset BFS checking whether `G - removed` is connected.
#[inline]
fn is_connected_without<B: Bits>(g: &Graph<B>, removed: B) -> bool {
    let alive = B::first(g.n()) & !removed;
    if alive == B::ZERO {
        return true;
    }
    let start = alive.trailing_zeros() as usize;
    let mut visited = B::bit(start);
    let mut frontier = visited;
    while frontier != B::ZERO {
        let mut next = B::ZERO;
        let mut f = frontier;
        while f != B::ZERO {
            let u = f.trailing_zeros() as usize;
            next |= g.row(u);
            f.clear_lowest();
        }
        next &= alive & !visited;
        visited |= next;
        frontier = next;
    }
    visited == alive
}

fn check_no_cut_of_size<B: Bits>(g: &Graph<B>, start: usize, rem: usize, removed: B) -> bool {
    if rem == 0 {
        return is_connected_without(g, removed);
    }
    let n = g.n();
    if n - start < rem {
        return true;
    }
    for v in start..=(n - rem) {
        if !check_no_cut_of_size(g, v + 1, rem - 1, removed | B::bit(v)) {
            return false;
        }
    }
    true
}

/// Fast O(n + m) Tarjan check whether `G - removed` is biconnected (connected with no
/// articulation points). Assumes `alive` has at least 3 vertices.
fn is_biconnected_without<B: Bits>(adj: &[B], n: usize, removed: B, disc: &mut [usize], low: &mut [usize]) -> bool {
    let alive = B::first(n) & !removed;
    if alive.count_ones() < 3 {
        return false;
    }
    disc[..n].fill(0);
    low[..n].fill(0);
    let start = alive.trailing_zeros() as usize;
    let mut timer = 0usize;
    let mut visited = 0usize;

    #[allow(clippy::too_many_arguments)]
    fn dfs<B: Bits>(
        u: usize,
        parent: usize,
        adj: &[B],
        alive: B,
        timer: &mut usize,
        visited: &mut usize,
        disc: &mut [usize],
        low: &mut [usize],
    ) -> bool {
        *timer += 1;
        *visited += 1;
        disc[u] = *timer;
        low[u] = *timer;
        let mut children = 0usize;
        let mut mask = adj[u] & alive;
        while mask != B::ZERO {
            let v = mask.trailing_zeros() as usize;
            mask.clear_lowest();
            if disc[v] == 0 {
                children += 1;
                if !dfs(v, u, adj, alive, timer, visited, disc, low) {
                    return false;
                }
                if low[v] < low[u] {
                    low[u] = low[v];
                }
                if parent != usize::MAX && low[v] >= disc[u] {
                    return false;
                }
            } else if v != parent && disc[v] < low[u] {
                low[u] = disc[v];
            }
        }
        if parent == usize::MAX && children > 1 {
            return false;
        }
        true
    }

    dfs(start, usize::MAX, adj, alive, &mut timer, &mut visited, disc, low)
        && visited == alive.count_ones() as usize
}

/// Exact k-vertex-connectivity test.
///
/// By definition, a simple graph `G` is `k`-vertex-connected iff `|V(G)| > k`
/// and removing any subset of fewer than `k` vertices leaves a connected graph.
/// Uses specialized `O(n+m)` Tarjan DFS for `k = 2` and `O(n(n+m))` for `k = 3`,
/// bitset BFS for `k = 1`, and general combination search for larger `k`.
pub fn is_k_vertex_connected<B: Bits>(g: &Graph<B>, k: usize) -> bool {
    let n = g.n();
    if k == 0 {
        return true;
    }
    if n <= k {
        return false;
    }
    for v in 0..n {
        if g.degree(v) < k {
            return false;
        }
    }
    match k {
        1 => is_connected_without(g, B::ZERO),
        2 => {
            let mut adj = vec![B::ZERO; n];
            for v in 0..n {
                adj[v] = g.row(v);
            }
            let mut disc = vec![0usize; n];
            let mut low = vec![0usize; n];
            is_biconnected_without(&adj, n, B::ZERO, &mut disc, &mut low)
        }
        3 => {
            let mut adj = vec![B::ZERO; n];
            for v in 0..n {
                adj[v] = g.row(v);
            }
            let mut disc = vec![0usize; n];
            let mut low = vec![0usize; n];
            if !is_biconnected_without(&adj, n, B::ZERO, &mut disc, &mut low) {
                return false;
            }
            for a in 0..n {
                if !is_biconnected_without(&adj, n, B::bit(a), &mut disc, &mut low) {
                    return false;
                }
            }
            true
        }
        _ => {
            for r in 0..k {
                if !check_no_cut_of_size(g, 0, r, B::ZERO) {
                    return false;
                }
            }
            true
        }
    }
}

/// Compute biconnected components (blocks) as edge lists using Tarjan's DFS.
fn biconnected_blocks<B: Bits>(g: &Graph<B>) -> Vec<Vec<(usize, usize)>> {
    let n = g.n();
    let mut disc = vec![0usize; n];
    let mut low = vec![0usize; n];
    let mut parent = vec![usize::MAX; n];
    let mut timer = 0usize;
    let mut edge_stack: Vec<(usize, usize)> = Vec::new();
    let mut blocks: Vec<Vec<(usize, usize)>> = Vec::new();

    fn dfs<B: Bits>(
        g: &Graph<B>,
        u: usize,
        timer: &mut usize,
        disc: &mut [usize],
        low: &mut [usize],
        parent: &mut [usize],
        edge_stack: &mut Vec<(usize, usize)>,
        blocks: &mut Vec<Vec<(usize, usize)>>,
    ) {
        *timer += 1;
        disc[u] = *timer;
        low[u] = *timer;

        let mut mask = g.row(u);
        while mask != B::ZERO {
            let v = mask.trailing_zeros() as usize;
            mask.clear_lowest();
            if disc[v] == 0 {
                parent[v] = u;
                edge_stack.push((u, v));
                dfs(g, v, timer, disc, low, parent, edge_stack, blocks);
                if low[v] < low[u] {
                    low[u] = low[v];
                }
                if low[v] >= disc[u] {
                    let mut block = Vec::new();
                    while let Some(e) = edge_stack.pop() {
                        block.push(e);
                        if e == (u, v) {
                            break;
                        }
                    }
                    blocks.push(block);
                }
            } else if v != parent[u] && disc[v] < disc[u] {
                edge_stack.push((u, v));
                if disc[v] < low[u] {
                    low[u] = disc[v];
                }
            }
        }
    }

    for s in 0..n {
        if disc[s] == 0 {
            dfs(
                g,
                s,
                &mut timer,
                &mut disc,
                &mut low,
                &mut parent,
                &mut edge_stack,
                &mut blocks,
            );
        }
    }
    blocks
}

/// Find a simple cycle in a biconnected simple graph given by `adj` (n >= 3).
fn find_initial_cycle<B: Bits>(adj: &[B]) -> Vec<usize> {
    fn dfs<B: Bits>(
        adj: &[B],
        u: usize,
        p: usize,
        state: &mut [u8],
        stack: &mut Vec<usize>,
    ) -> Option<Vec<usize>> {
        state[u] = 1; // on current recursion stack
        stack.push(u);
        let mut mask = adj[u];
        while mask != B::ZERO {
            let v = mask.trailing_zeros() as usize;
            mask.clear_lowest();
            if v == p {
                continue;
            }
            if state[v] == 1 {
                let pos = stack.iter().position(|&x| x == v).unwrap();
                return Some(stack[pos..].to_vec());
            }
            if state[v] == 0 {
                if let Some(c) = dfs(adj, v, u, state, stack) {
                    return Some(c);
                }
            }
        }
        stack.pop();
        state[u] = 2;
        None
    }

    let n = adj.len();
    let mut state = vec![0u8; n];
    let mut stack = Vec::new();
    dfs(adj, 0, usize::MAX, &mut state, &mut stack).unwrap_or_default()
}

struct Fragment<B> {
    /// Contact (attachment) vertices lying in `H`.
    contacts: B,
    /// Path through the fragment between two distinct contact vertices
    /// (endpoints in `H`, all internal vertices outside `H`).
    single_edge: Option<(usize, usize)>,
    /// Internal vertices of the component fragment (outside `H`), empty for single-edge.
    comp_verts: B,
}

/// Extract an alpha-path between two distinct contact vertices of `frag` using reusable buffers.
fn extract_alpha_path<B: Bits>(
    adj: &[B],
    frag: &Fragment<B>,
    parent: &mut [usize],
    queue: &mut Vec<usize>,
) -> Vec<usize> {
    if let Some((u, v)) = frag.single_edge {
        return vec![u, v];
    }
    // Start from the first contact vertex `a`, BFS through `comp_verts` until we reach
    // any other contact vertex `b`.
    let a = frag.contacts.trailing_zeros() as usize;
    let other_contacts = frag.contacts & !B::bit(a);
    let mut seen = B::bit(a);
    queue.clear();

    let mut start_nbrs = adj[a] & frag.comp_verts;
    while start_nbrs != B::ZERO {
        let x = start_nbrs.trailing_zeros() as usize;
        start_nbrs.clear_lowest();
        parent[x] = a;
        seen |= B::bit(x);
        queue.push(x);
    }

    let mut head = 0;
    while head < queue.len() {
        let u = queue[head];
        head += 1;
        let reach = adj[u] & other_contacts;
        if reach != B::ZERO {
            let b = reach.trailing_zeros() as usize;
            let mut path = vec![b];
            let mut cur = u;
            while cur != a {
                path.push(cur);
                cur = parent[cur];
            }
            path.push(a);
            path.reverse();
            return path;
        }
        let mut next = adj[u] & frag.comp_verts & !seen;
        while next != B::ZERO {
            let w = next.trailing_zeros() as usize;
            next.clear_lowest();
            parent[w] = u;
            seen |= B::bit(w);
            queue.push(w);
        }
    }
    unreachable!("biconnected fragment must have at least two distinct contacts");
}

/// Exact Demoucron–Malgrange–Pertuiset (DMP) planarity test on a single
/// biconnected simple graph block.
fn is_block_planar<B: Bits>(edges: &[(usize, usize)]) -> bool {
    if edges.len() <= 8 {
        return true;
    }
    // Remap block vertices to 0..n.
    let mut map = vec![usize::MAX; B::CAPACITY];
    let mut n = 0usize;
    for &(u, v) in edges {
        if map[u] == usize::MAX {
            map[u] = n;
            n += 1;
        }
        if map[v] == usize::MAX {
            map[v] = n;
            n += 1;
        }
    }
    let m = edges.len();
    if n <= 4 {
        return true;
    }
    // Euler bound for simple planar graphs
    if m > 3 * n - 6 {
        return false;
    }

    let mut adj = vec![B::ZERO; n];
    for &(u, v) in edges {
        let ru = map[u];
        let rv = map[v];
        adj[ru] |= B::bit(rv);
        adj[rv] |= B::bit(ru);
    }

    // Bipartite Euler bound shortcut: m <= 2n - 4
    let mut color = vec![0u8; n];
    let mut is_bip = true;
    let mut stack = Vec::with_capacity(n);
    stack.push(0usize);
    color[0] = 1;
    while let Some(u) = stack.pop() {
        let nc = 3 - color[u];
        let mut mask = adj[u];
        while mask != B::ZERO {
            let v = mask.trailing_zeros() as usize;
            mask.clear_lowest();
            if color[v] == 0 {
                color[v] = nc;
                stack.push(v);
            } else if color[v] != nc {
                is_bip = false;
                break;
            }
        }
        if !is_bip {
            break;
        }
    }
    if is_bip && m > 2 * n - 4 {
        return false;
    }

    // Step 1: Embed an initial simple cycle C as subgraph H.
    let cycle = find_initial_cycle(&adj[..n]);
    if cycle.is_empty() {
        return true;
    }
    let mut in_h: B = B::ZERO;
    let mut edge_in_h = vec![B::ZERO; n];
    let mut embedded_edges = 0usize;
    let clen = cycle.len();
    for i in 0..clen {
        let u = cycle[i];
        let v = cycle[(i + 1) % clen];
        in_h |= B::bit(u);
        edge_in_h[u] |= B::bit(v);
        edge_in_h[v] |= B::bit(u);
        embedded_edges += 1;
    }

    let mut rev_cycle = cycle.clone();
    rev_cycle.reverse();
    let mut faces: Vec<Vec<usize>> = vec![cycle, rev_cycle];
    let mut face_verts: Vec<B> = vec![in_h, in_h];

    let all = B::first(n);
    let mut fragments: Vec<Fragment<B>> = Vec::with_capacity(n);
    let mut parent = vec![usize::MAX; n];
    let mut queue: Vec<usize> = Vec::with_capacity(n);

    // Step 2: Iteratively embed fragments of H into admissible faces.
    while embedded_edges < m {
        fragments.clear();

        // (a) Single unembedded edges between vertices already in H.
        let mut hm = in_h;
        while hm != B::ZERO {
            let u = hm.trailing_zeros() as usize;
            hm.clear_lowest();
            let mut rem = adj[u] & in_h & !edge_in_h[u];
            rem &= B::at_least(u + 1);
            while rem != B::ZERO {
                let v = rem.trailing_zeros() as usize;
                rem.clear_lowest();
                fragments.push(Fragment {
                    contacts: B::bit(u) | B::bit(v),
                    single_edge: Some((u, v)),
                    comp_verts: B::ZERO,
                });
            }
        }

        // (b) Connected components of G - V(H).
        let mut unvisited = all & !in_h;
        while unvisited != B::ZERO {
            let start = unvisited.trailing_zeros() as usize;
            let mut comp = B::bit(start);
            let mut frontier = comp;
            let mut contacts = B::ZERO;
            unvisited &= !comp;
            while frontier != B::ZERO {
                let mut next = B::ZERO;
                let mut f = frontier;
                while f != B::ZERO {
                    let u = f.trailing_zeros() as usize;
                    f.clear_lowest();
                    let nbrs = adj[u];
                    contacts |= nbrs & in_h;
                    next |= nbrs;
                }
                next &= unvisited;
                comp |= next;
                unvisited &= !next;
                frontier = next;
            }
            fragments.push(Fragment {
                contacts,
                single_edge: None,
                comp_verts: comp,
            });
        }

        // Find the fragment with the fewest admissible faces.
        let mut best_frag = 0usize;
        let mut best_face = 0usize;
        let mut best_count = usize::MAX;
        for (fi, frag) in fragments.iter().enumerate() {
            let c = frag.contacts;
            let mut count = 0usize;
            let mut first_face = 0usize;
            for (fidx, &fmask) in face_verts.iter().enumerate() {
                if (c & fmask) == c {
                    if count == 0 {
                        first_face = fidx;
                    }
                    count += 1;
                }
            }
            if count == 0 {
                return false;
            }
            if count < best_count {
                best_count = count;
                best_frag = fi;
                best_face = first_face;
                if count == 1 {
                    break;
                }
            }
        }

        // Extract an alpha-path from the chosen fragment and split best_face.
        let mut path = extract_alpha_path(&adj[..n], &fragments[best_frag], &mut parent, &mut queue);
        let a = path[0];
        let b = *path.last().unwrap();

        let face = &faces[best_face];
        let mut pos_a = face.iter().position(|&v| v == a).unwrap();
        let mut pos_b = face.iter().position(|&v| v == b).unwrap();
        if pos_a > pos_b {
            std::mem::swap(&mut pos_a, &mut pos_b);
            path.reverse();
        }

        // Embed path into H.
        for w in 0..(path.len() - 1) {
            let u = path[w];
            let v = path[w + 1];
            in_h |= B::bit(u);
            in_h |= B::bit(v);
            edge_in_h[u] |= B::bit(v);
            edge_in_h[v] |= B::bit(u);
            embedded_edges += 1;
        }

        // Split face along path = [a, x_1, ..., x_k, b].
        // face = [..., a (pos_a), ..., b (pos_b), ...]
        let interior = &path[1..path.len() - 1];

        let mut f1 = Vec::with_capacity((pos_b - pos_a + 1) + interior.len());
        let mut m1 = B::ZERO;
        for &v in &face[pos_a..=pos_b] {
            f1.push(v);
            m1 |= B::bit(v);
        }
        for &v in interior.iter().rev() {
            f1.push(v);
            m1 |= B::bit(v);
        }

        let mut f2 = Vec::with_capacity((face.len() - pos_b) + (pos_a + 1) + interior.len());
        let mut m2 = B::ZERO;
        for &v in &face[pos_b..] {
            f2.push(v);
            m2 |= B::bit(v);
        }
        for &v in &face[..=pos_a] {
            f2.push(v);
            m2 |= B::bit(v);
        }
        for &v in interior {
            f2.push(v);
            m2 |= B::bit(v);
        }

        faces[best_face] = f1;
        face_verts[best_face] = m1;
        faces.push(f2);
        face_verts.push(m2);
    }

    true
}

/// Exact planarity test using biconnected-component decomposition and the
/// Demoucron–Malgrange–Pertuiset (DMP) algorithm.
pub fn is_planar<B: Bits>(g: &Graph<B>) -> bool {
    let n = g.n();
    if n <= 4 {
        return true;
    }
    if g.m() > 3 * n - 6 {
        return false;
    }
    let blocks = biconnected_blocks(g);
    for block in blocks {
        if !is_block_planar::<B>(&block) {
            return false;
        }
    }
    true
}

/// Fast check whether the induced subgraph on `mask` is connected.
#[inline]
fn is_subset_connected_adj<B: Bits>(adj: &[B], mask: B) -> bool {
    if mask == B::ZERO {
        return true;
    }
    let start = mask.trailing_zeros() as usize;
    let mut visited = B::bit(start);
    let mut frontier = visited;
    while frontier != B::ZERO {
        let mut next = B::ZERO;
        let mut f = frontier;
        while f != B::ZERO {
            let u = f.trailing_zeros() as usize;
            next |= adj[u];
            f.clear_lowest();
        }
        next &= mask & !visited;
        visited |= next;
        frontier = next;
    }
    visited == mask
}

fn ham_cycle_dfs<B: Bits>(
    adj: &[B],
    n: usize,
    start: usize,
    all: B,
    visited: B,
    path: &mut Vec<usize>,
) -> bool {
    let u = *path.last().unwrap();
    if path.len() == n {
        return adj[u].has(start);
    }

    let unvis = all & !visited;
    let row_u = adj[u];
    let row_start = adj[start];
    // At least one unvisited vertex must still connect back to start.
    if (row_start & unvis) == B::ZERO {
        return false;
    }

    let mut forced_next: Option<usize> = None;
    let mut forced_last: Option<usize> = None;

    let mut scan = unvis;
    while scan != B::ZERO {
        let v = scan.trailing_zeros() as usize;
        scan.clear_lowest();
        let unvis_deg = (adj[v] & unvis).count_ones();
        let adj_u = row_u.has(v) as u32;
        let adj_s = row_start.has(v) as u32;
        let total = unvis_deg + adj_u + adj_s;
        if total < 2 {
            return false;
        }
        if total == 2 && adj_u == 1 {
            // Must be visited directly from u (unless closing directly from start).
            if let Some(prev) = forced_next {
                if prev != v {
                    return false;
                }
            }
            forced_next = Some(v);
        }
        if total == 2 && adj_s == 1 {
            if let Some(prev) = forced_last {
                if prev != v {
                    return false;
                }
            }
            forced_last = Some(v);
        }
    }

    // Remaining path must connect all unvisited vertices.
    if !is_subset_connected_adj(adj, unvis) {
        return false;
    }

    if let Some(fn_v) = forced_next {
        // If only 1 unvisited vertex remains, it's fine if forced_next == forced_last.
        if unvis.count_ones() > 1 && forced_last == Some(fn_v) {
            return false;
        }
        path.push(fn_v);
        if ham_cycle_dfs(adj, n, start, all, visited | B::bit(fn_v), path) {
            return true;
        }
        path.pop();
        return false;
    }

    let mut cand_mask = row_u & unvis;
    if cand_mask == B::ZERO {
        return false;
    }
    let mut cands = vec![(0u32, 0usize); cand_mask.count_ones() as usize];
    let mut ncands = 0usize;
    while cand_mask != B::ZERO {
        let v = cand_mask.trailing_zeros() as usize;
        cand_mask.clear_lowest();
        let deg_rem = (adj[v] & unvis).count_ones();
        cands[ncands] = (deg_rem, v);
        ncands += 1;
    }
    cands[..ncands].sort_unstable();

    for &(_, v) in &cands[..ncands] {
        path.push(v);
        if ham_cycle_dfs(adj, n, start, all, visited | B::bit(v), path) {
            return true;
        }
        path.pop();
    }
    false
}

/// Exact Hamiltonian cycle solver using bitset backtracking with dead-end,
/// connectivity, forced degree-2 neighbor pruning, and MRV ordering.
pub fn is_hamiltonian<B: Bits>(g: &Graph<B>) -> Option<Vec<usize>> {
    let n = g.n();
    if n < 3 || !g.is_connected() {
        return None;
    }
    let mut adj = vec![B::ZERO; n];
    let mut start = 0usize;
    let mut min_deg = g.degree(0);
    for v in 0..n {
        let row = g.row(v);
        adj[v] = row;
        let d = row.count_ones() as usize;
        if d < 2 {
            return None;
        }
        if d < min_deg {
            min_deg = d;
            start = v;
        }
    }
    let all = B::first(n);
    let mut path = Vec::with_capacity(n);
    path.push(start);
    if ham_cycle_dfs(&adj, n, start, all, B::bit(start), &mut path) {
        Some(path)
    } else {
        None
    }
}

fn ham_path_dfs<B: Bits>(
    adj: &[B],
    n: usize,
    target: usize,
    all: B,
    visited: B,
    path: &mut Vec<usize>,
) -> bool {
    let u = *path.last().unwrap();
    if u == target {
        return path.len() == n;
    }
    if path.len() == n {
        return false;
    }
    let unvis = all & !visited;
    let row_u = adj[u];
    if (adj[target] & unvis) == B::ZERO && (row_u & B::bit(target)) == B::ZERO {
        return false;
    }

    let mut forced_next: Option<usize> = None;
    let mut scan = unvis;
    while scan != B::ZERO {
        let v = scan.trailing_zeros() as usize;
        scan.clear_lowest();
        if v == target {
            continue;
        }
        let unvis_deg = (adj[v] & unvis).count_ones();
        let adj_u = row_u.has(v) as u32;
        let total = unvis_deg + adj_u;
        if total < 2 {
            return false;
        }
        if total == 2 && adj_u == 1 {
            if let Some(prev) = forced_next {
                if prev != v {
                    return false;
                }
            }
            forced_next = Some(v);
        }
    }

    if !is_subset_connected_adj(adj, unvis) {
        return false;
    }

    if let Some(fn_v) = forced_next {
        path.push(fn_v);
        if ham_path_dfs(adj, n, target, all, visited | B::bit(fn_v), path) {
            return true;
        }
        path.pop();
        return false;
    }

    let mut cand_mask = row_u & unvis;
    if cand_mask == B::ZERO {
        return false;
    }
    let mut cands = vec![(0u32, 0usize); cand_mask.count_ones() as usize];
    let mut ncands = 0usize;
    while cand_mask != B::ZERO {
        let v = cand_mask.trailing_zeros() as usize;
        cand_mask.clear_lowest();
        if v == target && path.len() + 1 < n {
            continue;
        }
        let deg_rem = (adj[v] & unvis).count_ones();
        cands[ncands] = (deg_rem, v);
        ncands += 1;
    }
    cands[..ncands].sort_unstable();

    for &(_, v) in &cands[..ncands] {
        path.push(v);
        if ham_path_dfs(adj, n, target, all, visited | B::bit(v), path) {
            return true;
        }
        path.pop();
    }
    false
}

/// Exact Hamiltonian path finder between fixed endpoints `s` and `t`.
/// Useful for proving non-Hamiltonicity of Tutte fragments.
pub fn hamiltonian_path_between<B: Bits>(g: &Graph<B>, s: usize, t: usize) -> Option<Vec<usize>> {
    let n = g.n();
    if s == t || s >= n || t >= n || !g.is_connected() {
        return None;
    }
    let mut adj = vec![B::ZERO; n];
    for v in 0..n {
        adj[v] = g.row(v);
    }
    let all = B::first(n);
    let mut path = Vec::with_capacity(n);
    path.push(s);
    if ham_path_dfs(&adj, n, t, all, B::bit(s), &mut path) {
        Some(path)
    } else {
        None
    }
}

/// Constructs the classic 15-vertex Tutte fragment (21 edges).
///
/// External (degree-2) attachment vertices:
/// - `0` (`A`): connects to central vertex `0` of `tutte_graph()`.
/// - `13` (`B`): connects to previous fragment's `C` in the outer triangle.
/// - `14` (`C`): connects to next fragment's `B` in the outer triangle.
///
/// All other 12 vertices have degree 3.
/// By Tutte's Lemma, there is NO Hamiltonian path from `B` (`13`) to `C` (`14`).
pub fn tutte_fragment() -> BitGraph {
    let mut g = BitGraph::empty(15);
    // 21 edges of the classic 15-vertex Tutte fragment:
    let edges = [
        (0, 1),
        (0, 12),
        (1, 2),
        (1, 5),
        (2, 3),
        (2, 13),
        (3, 4),
        (3, 6),
        (4, 5),
        (4, 7),
        (5, 12),
        (6, 9),
        (6, 11),
        (7, 8),
        (7, 9),
        (8, 10),
        (8, 12),
        (9, 10),
        (10, 14),
        (11, 13),
        (11, 14),
    ];
    for &(u, v) in &edges {
        g.add_edge(u, v);
    }
    g
}

/// Constructs the 46-vertex Tutte graph (Benchmark B10):
/// 3 copies of the 15-vertex Tutte fragment joined at central vertex `0`
/// and linked by the outer triangle edges `(C_i, B_{i+1})`.
///
/// Properties: `n = 46`, `m = 69`, 3-regular (cubic), 3-connected, planar,
/// non-Hamiltonian (first counterexample to Tait's conjecture, 1946).
pub fn tutte_graph() -> BitGraph {
    let frag = tutte_fragment();
    let frag_edges = frag.edge_list();
    let mut g = BitGraph::empty(46);

    for k in 0..3 {
        let off = 1 + k * 15;
        for &(u, v) in &frag_edges {
            g.add_edge(off + u, off + v);
        }
        // Connect central vertex 0 to fragment's top vertex A (local 0).
        g.add_edge(0, off);
        // Connect fragment's C (local 14) to next fragment's B (local 13).
        let next_off = 1 + ((k + 1) % 3) * 15;
        g.add_edge(off + 14, next_off + 13);
    }
    g
}

#[cfg(test)]
mod tests {
    use super::*;

    fn complete_graph(n: usize) -> BitGraph {
        let mut g = BitGraph::empty(n);
        for u in 0..n {
            for v in (u + 1)..n {
                g.add_edge(u, v);
            }
        }
        g
    }

    fn cycle_graph(n: usize) -> BitGraph {
        let mut g = BitGraph::empty(n);
        for u in 0..n {
            g.add_edge(u, (u + 1) % n);
        }
        g
    }

    fn path_graph(n: usize) -> BitGraph {
        let mut g = BitGraph::empty(n);
        for u in 0..(n - 1) {
            g.add_edge(u, u + 1);
        }
        g
    }

    fn k_bipartite(a: usize, b: usize) -> BitGraph {
        let mut g = BitGraph::empty(a + b);
        for u in 0..a {
            for v in 0..b {
                g.add_edge(u, a + v);
            }
        }
        g
    }

    fn cube_graph() -> BitGraph {
        let mut g = BitGraph::empty(8);
        for u in 0..8 {
            for bit in 0..3 {
                let v = u ^ (1 << bit);
                g.add_edge(u, v);
            }
        }
        g
    }

    fn petersen_graph() -> BitGraph {
        let mut g = BitGraph::empty(10);
        for i in 0..5 {
            g.add_edge(i, (i + 1) % 5);
            g.add_edge(i, i + 5);
            g.add_edge(i + 5, ((i + 2) % 5) + 5);
        }
        g
    }

    #[test]
    fn test_k_vertex_connectivity() {
        let k4 = complete_graph(4);
        assert!(is_k_vertex_connected(&k4, 0));
        assert!(is_k_vertex_connected(&k4, 1));
        assert!(is_k_vertex_connected(&k4, 2));
        assert!(is_k_vertex_connected(&k4, 3));
        assert!(!is_k_vertex_connected(&k4, 4));

        let c5 = cycle_graph(5);
        assert!(is_k_vertex_connected(&c5, 2));
        assert!(!is_k_vertex_connected(&c5, 3));

        let p5 = path_graph(5);
        assert!(is_k_vertex_connected(&p5, 1));
        assert!(!is_k_vertex_connected(&p5, 2));
    }

    #[test]
    fn test_is_planar() {
        assert!(is_planar(&complete_graph(4)));
        assert!(is_planar(&k_bipartite(2, 3)));
        assert!(is_planar(&cube_graph()));
        assert!(!is_planar(&complete_graph(5)));
        assert!(!is_planar(&k_bipartite(3, 3)));
        assert!(!is_planar(&petersen_graph()));
    }

    #[test]
    fn test_is_hamiltonian() {
        let c6 = cycle_graph(6);
        let h_c6 = is_hamiltonian(&c6).expect("C_6 is Hamiltonian");
        assert_eq!(h_c6.len(), 6);
        for i in 0..6 {
            assert!(c6.has_edge(h_c6[i], h_c6[(i + 1) % 6]));
        }

        let k5 = complete_graph(5);
        let h_k5 = is_hamiltonian(&k5).expect("K_5 is Hamiltonian");
        assert_eq!(h_k5.len(), 5);
        for i in 0..5 {
            assert!(k5.has_edge(h_k5[i], h_k5[(i + 1) % 5]));
        }

        assert!(is_hamiltonian(&petersen_graph()).is_none());
    }

    #[test]
    fn benchmark_b10_tutte_graph() {
        let frag = tutte_fragment();
        assert_eq!(frag.n(), 15);
        assert_eq!(frag.m(), 21);
        assert_eq!(frag.degree(0), 2);
        assert_eq!(frag.degree(13), 2);
        assert_eq!(frag.degree(14), 2);
        for v in 1..=12 {
            assert_eq!(frag.degree(v), 3, "internal vertex {v} must have deg 3");
        }

        // Exact Tutte-fragment forced-edge lemma:
        // No Hamiltonian path between B (13) and C (14) inside any fragment.
        assert!(
            hamiltonian_path_between(&frag, 13, 14).is_none(),
            "Tutte fragment must have no Hamiltonian path from B to C"
        );

        let g = tutte_graph();
        assert_eq!(g.n(), 46);
        assert_eq!(g.m(), 69);
        for v in 0..g.n() {
            assert_eq!(g.degree(v), 3, "Tutte graph must be 3-regular");
        }
        assert!(
            is_k_vertex_connected(&g, 3),
            "Tutte graph must be 3-vertex-connected"
        );
        assert!(is_planar(&g), "Tutte graph must be planar");
    }
}
