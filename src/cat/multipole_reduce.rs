//! Certified multipole reduction, Kempe-closure strengthening, smaller k-pole
//! enumeration for cubic multipoles.

use crate::cat::multipole::{
    decode_tuple, parity_admissible_indices, relation, Edge, Endpoint, LabelSystem,
    Multipole, Relation,
};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;

// ---------------------------------------------------------------------------
// 1. Relation containment
// ---------------------------------------------------------------------------

/// Result of checking `R(C') ⊆ R(C)` for two multipole relations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContainmentReport {
    pub contained: bool,
    pub c_size: usize,
    pub c_prime_size: usize,
    pub missing_examples: Vec<Vec<u8>>,
}

/// Check `R(C') ⊆ R(C)`, rejecting an empty replacement relation `R(C')`.
pub fn check_containment(c: &Relation, c_prime: &Relation) -> Result<ContainmentReport, String> {
    validate_compatible_relations(c, c_prime)?;
    if c_prime.is_empty() {
        return Err(
            "empty replacement relation R(C') rejected: an empty R(C') makes every reduction vacuously true"
                .to_string(),
        );
    }
    let mut missing_examples = Vec::new();
    for &idx in c_prime.indices() {
        if !c.contains_index(idx) {
            if missing_examples.len() < 5 {
                let mut buf = vec![0u8; c.num_legs()];
                decode_tuple(idx, c.num_legs(), c.num_labels(), &mut buf);
                missing_examples.push(buf);
            } else {
                break;
            }
        }
    }
    let contained = missing_examples.is_empty();
    Ok(ContainmentReport {
        contained,
        c_size: c.len(),
        c_prime_size: c_prime.len(),
        missing_examples,
    })
}

fn validate_compatible_relations(a: &Relation, b: &Relation) -> Result<(), String> {
    if a.system_name() != b.system_name() {
        return Err(format!(
            "label system mismatch: '{}' vs '{}'",
            a.system_name(),
            b.system_name()
        ));
    }
    if a.num_legs() != b.num_legs() {
        return Err(format!(
            "leg count mismatch: {} vs {}",
            a.num_legs(),
            b.num_legs()
        ));
    }
    if a.num_labels() != b.num_labels() {
        return Err(format!(
            "label count mismatch: {} vs {}",
            a.num_labels(),
            b.num_labels()
        ));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// 2. Kempe closure
// ---------------------------------------------------------------------------

/// Result of the Kempe fixed-point closure on the complement of `R(C)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KempeResult {
    pub system_name: &'static str,
    pub num_legs: usize,
    pub num_labels: usize,
    pub admissible_count: usize,
    pub r_c_count: usize,
    pub initial_outside_count: usize,
    /// Sorted base-`L` tuple indices in the final fixed point `K`.
    pub kempe_indices: Vec<u64>,
    /// Number of deletion rounds executed until convergence.
    pub rounds: usize,
}

impl KempeResult {
    #[inline]
    pub fn len(&self) -> usize {
        self.kempe_indices.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.kempe_indices.is_empty()
    }

    #[inline]
    pub fn contains_index(&self, idx: u64) -> bool {
        self.kempe_indices.binary_search(&idx).is_ok()
    }

    pub fn is_disjoint_from(&self, r: &Relation) -> Result<bool, String> {
        Ok(self.first_intersection(r)?.is_none())
    }

    pub fn first_intersection(&self, r: &Relation) -> Result<Option<u64>, String> {
        if r.system_name() != self.system_name {
            return Err(format!(
                "label system mismatch: Kempe '{}' vs relation '{}'",
                self.system_name,
                r.system_name()
            ));
        }
        if r.num_legs() != self.num_legs {
            return Err(format!(
                "leg count mismatch: Kempe {} vs relation {}",
                self.num_legs,
                r.num_legs()
            ));
        }
        let a = &self.kempe_indices;
        let b = r.indices();
        let (mut i, mut j) = (0usize, 0usize);
        while i < a.len() && j < b.len() {
            match a[i].cmp(&b[j]) {
                std::cmp::Ordering::Less => i += 1,
                std::cmp::Ordering::Greater => j += 1,
                std::cmp::Ordering::Equal => return Ok(Some(a[i])),
            }
        }
        Ok(None)
    }
}

/// Fast index-to-position map: dense table when `L^k` is small, HashMap otherwise.
enum TupleLookup {
    Dense(Vec<u32>),
    Sparse(HashMap<u64, u32>),
}

impl TupleLookup {
    fn build(indices: &[u64], num_labels: usize, num_legs: usize) -> Self {
        let mut space = 1usize;
        let mut fits_dense = true;
        for _ in 0..num_legs {
            match space.checked_mul(num_labels) {
                Some(v) if v <= 15_000_000 => space = v,
                _ => {
                    fits_dense = false;
                    break;
                }
            }
        }
        if fits_dense {
            let mut table = vec![u32::MAX; space];
            for (pos, &idx) in indices.iter().enumerate() {
                table[idx as usize] = pos as u32;
            }
            TupleLookup::Dense(table)
        } else {
            let mut map = HashMap::with_capacity(indices.len() * 2);
            for (pos, &idx) in indices.iter().enumerate() {
                map.insert(idx, pos as u32);
            }
            TupleLookup::Sparse(map)
        }
    }

    #[inline]
    fn get(&self, idx: u64) -> Option<usize> {
        match self {
            TupleLookup::Dense(t) => {
                let v = *t.get(idx as usize)?;
                if v == u32::MAX { None } else { Some(v as usize) }
            }
            TupleLookup::Sparse(m) => m.get(&idx).map(|&v| v as usize),
        }
    }
}

/// All perfect matchings of `{0, 1, ..., n - 1}` for even `n`.
fn perfect_matchings(n: usize) -> Vec<Vec<(usize, usize)>> {
    assert!(n % 2 == 0, "perfect matchings require even count");
    fn rec(used: u64, n: usize, cur: &mut Vec<(usize, usize)>, out: &mut Vec<Vec<(usize, usize)>>) {
        let all = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
        let rem = all & !used;
        if rem == 0 {
            out.push(cur.clone());
            return;
        }
        let first = rem.trailing_zeros() as usize;
        let used1 = used | (1u64 << first);
        let mut partners = all & !used1;
        while partners != 0 {
            let second = partners.trailing_zeros() as usize;
            partners &= partners - 1;
            cur.push((first, second));
            rec(used1 | (1u64 << second), n, cur, out);
            cur.pop();
        }
    }
    let mut cur = Vec::with_capacity(n / 2);
    let mut out = Vec::new();
    rec(0, n, &mut cur, &mut out);
    out
}

/// Compute the greatest Kempe-closed subset `K` of parity-admissible tuples not in `R(C)`.
///
/// Starting from `S = admissible(sys, k) \ R(C)`, repeatedly delete a tuple `t` if for some
/// pair of indices `(i, j)` with `i < j`, NO perfect matching `P` of the `{i, j}`-legs of `t`
/// (legs whose label contains exactly one of `i, j`) keeps every swap of `t` along any subset
/// `Q ⊆ P` inside `S`.
pub fn kempe_closure<S: LabelSystem>(r_c: &Relation, sys: &S) -> Result<KempeResult, String> {
    if r_c.system_name() != sys.name() {
        return Err(format!(
            "relation system '{}' does not match '{}'",
            r_c.system_name(),
            sys.name()
        ));
    }
    let k = r_c.num_legs();
    let l = sys.num_labels();
    let n_idx = sys.num_indices();
    if r_c.num_labels() != l {
        return Err(format!(
            "relation label count {} does not match system label count {l}",
            r_c.num_labels()
        ));
    }
    if k > 12 {
        return Err(format!(
            "kempe_closure supports k <= 12 legs (got {k}) to avoid combinatorial blowup"
        ));
    }

    let admissible_indices = parity_admissible_indices(sys, k)?;
    let admissible_tuples: Vec<Vec<u8>> = admissible_indices
        .iter()
        .map(|&idx| {
            let mut t = vec![0u8; k];
            decode_tuple(idx, k, l, &mut t);
            t
        })
        .collect();
    let m_adm = admissible_indices.len();
    let lookup = TupleLookup::build(&admissible_indices, l, k);

    // Precompute base-L powers for fast delta index updates.
    let mut pow_l = vec![1i64; k];
    for pos in 1..k {
        pow_l[pos] = pow_l[pos - 1]
            .checked_mul(l as i64)
            .ok_or_else(|| "tuple index overflow in kempe_closure".to_string())?;
    }

    // Precompute swap table: for each pair id p = (i, j) and label a, the delta (swapped - a)
    // and whether a is an {i, j}-label (contains exactly one of i, j).
    let mut pairs = Vec::new();
    for i in 0..n_idx {
        for j in (i + 1)..n_idx {
            pairs.push((i, j));
        }
    }
    let mut swap_target = vec![vec![u8::MAX; l]; pairs.len()];
    for (p_idx, &(i, j)) in pairs.iter().enumerate() {
        let toggle = (1u32 << i) | (1u32 << j);
        for a in 0..l {
            let mask = sys.label_mask(a as u8);
            let has_i = (mask & (1u32 << i)) != 0;
            let has_j = (mask & (1u32 << j)) != 0;
            if has_i ^ has_j {
                let swapped_mask = mask ^ toggle;
                let swapped = sys.label_from_mask(swapped_mask).ok_or_else(|| {
                    format!(
                        "label system '{}' is not closed under swapping indices ({i}, {j}) on label {a}",
                        sys.name()
                    )
                })?;
                swap_target[p_idx][a] = swapped;
            }
        }
    }

    // Precompute perfect matchings for each even leg count up to k.
    let mut matchings_by_cnt: Vec<Vec<Vec<(usize, usize)>>> = Vec::with_capacity(k / 2 + 1);
    for half in 0..=(k / 2) {
        matchings_by_cnt.push(perfect_matchings(2 * half));
    }

    // Initialize alive = admissible \ R(C).
    let mut alive = vec![true; m_adm];
    for &idx in r_c.indices() {
        let pos = lookup.get(idx).ok_or_else(|| {
            format!(
                "tuple index {idx} in R(C) is not parity-admissible for k={k} in '{}'",
                sys.name()
            )
        })?;
        alive[pos] = false;
    }
    let initial_outside_count = alive.iter().filter(|&&b| b).count();

    let mut rounds = 0usize;
    let mut to_remove = Vec::new();
    let mut ij_legs = Vec::with_capacity(k);
    let mut leg_deltas = Vec::with_capacity(k);
    let mut pair_deltas = Vec::with_capacity(k / 2);

    loop {
        to_remove.clear();
        for (t_pos, t) in admissible_tuples.iter().enumerate() {
            if !alive[t_pos] {
                continue;
            }
            let base_idx = admissible_indices[t_pos] as i64;
            let mut survives_all_pairs = true;

            for (p_idx, _pair) in pairs.iter().enumerate() {
                ij_legs.clear();
                leg_deltas.clear();
                let st = &swap_target[p_idx];
                for leg in 0..k {
                    let a = t[leg] as usize;
                    let sw = st[a];
                    if sw != u8::MAX {
                        ij_legs.push(leg);
                        leg_deltas.push((sw as i64 - a as i64) * pow_l[leg]);
                    }
                }
                let cnt = ij_legs.len();
                if cnt == 0 {
                    // Empty pairing only has the empty subset, leaving t itself in S.
                    continue;
                }
                if cnt % 2 != 0 {
                    return Err("internal parity error: odd number of {i,j}-legs".to_string());
                }
                let half = cnt / 2;
                let matchings = &matchings_by_cnt[half];
                let num_subsets = 1usize << half;

                let mut some_pairing_survives = false;
                for matching in matchings {
                    pair_deltas.clear();
                    for &(u, v) in matching {
                        pair_deltas.push(leg_deltas[u] + leg_deltas[v]);
                    }
                    let mut all_swaps_in_s = true;
                    // Subset 0 is t itself (already alive).
                    for sub in 1..num_subsets {
                        let mut idx = base_idx;
                        let mut bits = sub;
                        while bits != 0 {
                            let b = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            idx += pair_deltas[b];
                        }
                        match lookup.get(idx as u64) {
                            Some(pos) if alive[pos] => {}
                            _ => {
                                all_swaps_in_s = false;
                                break;
                            }
                        }
                    }
                    if all_swaps_in_s {
                        some_pairing_survives = true;
                        break;
                    }
                }
                if !some_pairing_survives {
                    survives_all_pairs = false;
                    break;
                }
            }

            if !survives_all_pairs {
                to_remove.push(t_pos);
            }
        }

        if to_remove.is_empty() {
            break;
        }
        for &pos in &to_remove {
            alive[pos] = false;
        }
        rounds += 1;
    }

    let kempe_indices: Vec<u64> = admissible_indices
        .iter()
        .enumerate()
        .filter_map(|(pos, &idx)| if alive[pos] { Some(idx) } else { None })
        .collect();

    Ok(KempeResult {
        system_name: sys.name(),
        num_legs: k,
        num_labels: l,
        admissible_count: m_adm,
        r_c_count: r_c.len(),
        initial_outside_count,
        kempe_indices,
        rounds,
    })
}

// ---------------------------------------------------------------------------
// 3. Leg partitions & multigraph bridgelessness verification
// ---------------------------------------------------------------------------

/// Enumerate all set partitions of `{0, 1, ..., k - 1}` whose blocks all have size `>= 2`.
pub fn leg_partitions(k: usize) -> Vec<Vec<Vec<usize>>> {
    if k == 0 {
        return vec![Vec::new()];
    }
    if k == 1 {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut cur: Vec<Vec<usize>> = Vec::new();

    fn rec(next: usize, k: usize, cur: &mut Vec<Vec<usize>>, out: &mut Vec<Vec<Vec<usize>>>) {
        if next == k {
            if cur.iter().all(|b| b.len() >= 2) {
                out.push(cur.clone());
            }
            return;
        }
        let remaining = k - next;
        // Quick pruning: every singleton block needs at least one future element.
        let singletons = cur.iter().filter(|b| b.len() == 1).count();
        if singletons > remaining {
            return;
        }
        for i in 0..cur.len() {
            cur[i].push(next);
            rec(next + 1, k, cur, out);
            cur[i].pop();
        }
        if singletons + 1 <= remaining - 1 {
            cur.push(vec![next]);
            rec(next + 1, k, cur, out);
            cur.pop();
        }
    }

    rec(0, k, &mut cur, &mut out);
    out
}

/// Validate that `partition` partitions `{0, ..., k - 1}` into disjoint blocks of size `>= 2`.
pub fn validate_leg_partition(k: usize, partition: &[Vec<usize>]) -> Result<Vec<usize>, String> {
    let mut block_of = vec![usize::MAX; k];
    for (bi, block) in partition.iter().enumerate() {
        if block.len() < 2 {
            return Err(format!(
                "partition block {bi} has size {} < 2 (size-1 block implies a bridge in G)",
                block.len()
            ));
        }
        for &leg in block {
            if leg >= k {
                return Err(format!("partition leg index {leg} out of range 0..{k}"));
            }
            if block_of[leg] != usize::MAX {
                return Err(format!("leg {leg} appears more than once in partition"));
            }
            block_of[leg] = bi;
        }
    }
    for (leg, &bi) in block_of.iter().enumerate() {
        if bi == usize::MAX {
            return Err(format!("leg {leg} is missing from partition"));
        }
    }
    Ok(block_of)
}

/// Undirected multigraph (parallel edges and self-loops allowed).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiGraph {
    pub num_vertices: usize,
    pub edges: Vec<(usize, usize)>,
}

/// Connectivity and bridge analysis result for a [`MultiGraph`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConnectivityAnalysis {
    pub connected: bool,
    pub bridgeless: bool,
    pub num_components: usize,
    /// Indices into `MultiGraph::edges` that are bridges.
    pub bridge_edges: Vec<usize>,
}

impl MultiGraph {
    /// Contract each block of `partition` to a single vertex and attach `c_prime`.
    pub fn from_contraction(
        c_prime: &Multipole,
        partition: &[Vec<usize>],
    ) -> Result<Self, String> {
        c_prime.validate()?;
        let block_of = validate_leg_partition(c_prime.num_legs(), partition)?;
        let nv = c_prime.num_vertices();
        let map_ep = |ep: Endpoint| match ep {
            Endpoint::Vertex(v) => v,
            Endpoint::Leg(l) => nv + block_of[l],
        };
        let edges = c_prime
            .edges()
            .iter()
            .map(|e| (map_ep(e.a), map_ep(e.b)))
            .collect();
        Ok(MultiGraph {
            num_vertices: nv + partition.len(),
            edges,
        })
    }

    /// Exact iterative Tarjan bridge-finding DFS handling parallel edges and self-loops.
    pub fn analyze_connectivity(&self) -> ConnectivityAnalysis {
        let n = self.num_vertices;
        if n == 0 {
            return ConnectivityAnalysis {
                connected: true,
                bridgeless: true,
                num_components: 0,
                bridge_edges: Vec::new(),
            };
        }
        let mut adj: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n];
        for (ei, &(u, v)) in self.edges.iter().enumerate() {
            if u == v {
                // Self-loops never affect connectivity or bridges.
                continue;
            }
            adj[u].push((v, ei));
            adj[v].push((u, ei));
        }

        let mut disc = vec![0u32; n];
        let mut low = vec![0u32; n];
        let mut timer = 0u32;
        let mut num_components = 0usize;
        let mut bridge_edges = Vec::new();
        // Stack entries: (vertex, parent_edge_idx, next_adj_cursor)
        let mut stack: Vec<(usize, usize, usize)> = Vec::new();

        for start in 0..n {
            if disc[start] != 0 {
                continue;
            }
            num_components += 1;
            timer += 1;
            disc[start] = timer;
            low[start] = timer;
            stack.push((start, usize::MAX, 0));

            while let Some((u, parent_edge, cursor)) = stack.last_mut() {
                let u = *u;
                let parent_edge = *parent_edge;
                if *cursor < adj[u].len() {
                    let (v, ei) = adj[u][*cursor];
                    *cursor += 1;
                    if ei == parent_edge {
                        continue;
                    }
                    if disc[v] == 0 {
                        timer += 1;
                        disc[v] = timer;
                        low[v] = timer;
                        stack.push((v, ei, 0));
                    } else if disc[v] < low[u] {
                        low[u] = disc[v];
                    }
                } else {
                    stack.pop();
                    if let Some(&(p, _, _)) = stack.last() {
                        if low[u] > disc[p] {
                            bridge_edges.push(parent_edge);
                        }
                        if low[u] < low[p] {
                            low[p] = low[u];
                        }
                    }
                }
            }
        }

        bridge_edges.sort_unstable();
        let connected = num_components == 1;
        let bridgeless = connected && bridge_edges.is_empty();
        ConnectivityAnalysis {
            connected,
            bridgeless,
            num_components,
            bridge_edges,
        }
    }
}

/// Check whether `m` contains a closed (0-leg) connected component of vertices.
pub fn has_closed_component(m: &Multipole) -> bool {
    let nv = m.num_vertices();
    if nv == 0 {
        return false;
    }
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); nv];
    let mut touches_leg = vec![false; nv];
    for e in m.edges() {
        match (e.a, e.b) {
            (Endpoint::Vertex(u), Endpoint::Vertex(v)) => {
                adj[u].push(v);
                adj[v].push(u);
            }
            (Endpoint::Vertex(u), Endpoint::Leg(_)) | (Endpoint::Leg(_), Endpoint::Vertex(u)) => {
                touches_leg[u] = true;
            }
            (Endpoint::Leg(_), Endpoint::Leg(_)) => {}
        }
    }
    let mut visited = vec![false; nv];
    let mut stack = Vec::new();
    for s in 0..nv {
        if visited[s] {
            continue;
        }
        let mut comp_has_leg = false;
        visited[s] = true;
        stack.push(s);
        while let Some(u) = stack.pop() {
            if touches_leg[u] {
                comp_has_leg = true;
            }
            for &v in &adj[u] {
                if !visited[v] {
                    visited[v] = true;
                    stack.push(v);
                }
            }
        }
        if !comp_has_leg {
            return true;
        }
    }
    false
}

/// Check whether `m` has any self-loop or parallel internal edges.
pub fn has_parallel_or_loop(m: &Multipole) -> (bool, bool) {
    let mut has_loop = false;
    let mut has_parallel = false;
    let mut seen: HashSet<(usize, usize)> = HashSet::new();
    for e in m.edges() {
        if let (Endpoint::Vertex(u), Endpoint::Vertex(v)) = (e.a, e.b) {
            if u == v {
                has_loop = true;
            } else {
                let key = (u.min(v), u.max(v));
                if !seen.insert(key) {
                    has_parallel = true;
                }
            }
        }
    }
    (has_parallel, has_loop)
}

/// Stronger bridge check for possibly disconnected `C'`: verify that for every block `A` of
/// `partition` and every nontrivial bipartition `A = A1 ⊔ A2`, replacing `A` by two vertices
/// `A1, A2` joined by a single edge `e_cut` yields a connected bridgeless multigraph.
///
/// This guarantees that NO bridge inside any connected component of the outside `D` can become
/// a bridge in `G'`.
pub fn check_internal_cut_refinements(
    c_prime: &Multipole,
    partition: &[Vec<usize>],
) -> Result<bool, String> {
    c_prime.validate()?;
    let block_of = validate_leg_partition(c_prime.num_legs(), partition)?;
    let nv = c_prime.num_vertices();
    let nb = partition.len();

    for (bi, block) in partition.iter().enumerate() {
        let m = block.len();
        if m <= 1 {
            continue;
        }
        // Enumerate unordered bipartitions by fixing block[0] in side 0.
        let num_masks = 1usize << (m - 1);
        for mask in 1..num_masks {
            let mut in_side1 = vec![false; c_prime.num_legs()];
            for pos in 1..m {
                if (mask & (1usize << (pos - 1))) != 0 {
                    in_side1[block[pos]] = true;
                }
            }
            let extra_v = nv + nb;
            let map_ep = |ep: Endpoint| match ep {
                Endpoint::Vertex(v) => v,
                Endpoint::Leg(l) => {
                    if block_of[l] == bi && in_side1[l] {
                        extra_v
                    } else {
                        nv + block_of[l]
                    }
                }
            };
            let mut edges: Vec<(usize, usize)> = c_prime
                .edges()
                .iter()
                .map(|e| (map_ep(e.a), map_ep(e.b)))
                .collect();
            edges.push((nv + bi, extra_v));
            let mg = MultiGraph {
                num_vertices: extra_v + 1,
                edges,
            };
            let analysis = mg.analyze_connectivity();
            if !analysis.bridgeless {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

// ---------------------------------------------------------------------------
// 4. Smaller loopless cubic k-pole enumeration
// ---------------------------------------------------------------------------

/// Options controlling enumeration of smaller loopless cubic `k`-poles.
#[derive(Clone, Debug)]
pub struct EnumerateOptions {
    /// Strict upper bound on `|V(C')|` (only `|V(C')| < max_vertices` are generated).
    pub max_vertices: usize,
    /// Allow parallel internal edges (e.g. digons).
    pub allow_parallel: bool,
    /// Allow disconnected `k`-poles (e.g. straight edges). Closed 0-leg components are always excluded.
    pub allow_disconnected: bool,
    /// When `n > 0`, allow excess internal edges paired with additional straight edges (e.g. triangle + straight edge on 3v for k=5).
    pub allow_straight_edges_with_vertices: bool,
}

impl EnumerateOptions {
    /// Simple (no parallel edges) smaller `k`-poles with no extra straight edges when `n > 1`
    /// (produces exactly 6 for `k=4, max_v=4`, and exactly 25 for `k=5, max_v=5`).
    pub fn gate_gd(max_vertices: usize) -> Self {
        Self {
            max_vertices,
            allow_parallel: false,
            allow_disconnected: true,
            allow_straight_edges_with_vertices: false,
        }
    }

    /// All loopless cubic `k`-poles including parallel edges and straight-edge combinations.
    pub fn all_loopless(max_vertices: usize) -> Self {
        Self {
            max_vertices,
            allow_parallel: true,
            allow_disconnected: true,
            allow_straight_edges_with_vertices: true,
        }
    }
}

/// Named enumerated multipole.
#[derive(Clone, Debug)]
pub struct NamedMultipole {
    pub name: String,
    pub multipole: Multipole,
}

/// Canonical key for a loopless cubic `k`-pole with fixed leg labels `0..k-1`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct KpoleCanonKey {
    num_vertices: usize,
    straight_edges: Vec<(usize, usize)>,
    internal_edges: Vec<(usize, usize)>,
    leg_attachments: Vec<(usize, usize)>,
}

fn canonical_kpole_key(
    nv: usize,
    internal: &[(usize, usize)],
    leg_vertex: &[Option<usize>],
    straight: &[(usize, usize)],
) -> KpoleCanonKey {
    let mut s_edges: Vec<(usize, usize)> = straight
        .iter()
        .map(|&(a, b)| (a.min(b), a.max(b)))
        .collect();
    s_edges.sort_unstable();

    if nv == 0 {
        return KpoleCanonKey {
            num_vertices: 0,
            straight_edges: s_edges,
            internal_edges: Vec::new(),
            leg_attachments: Vec::new(),
        };
    }

    // For nv <= 5, enumerate all permutations (<= 120); for larger nv, refine by vertex leg signature.
    let mut best: Option<(Vec<(usize, usize)>, Vec<(usize, usize)>)> = None;

    let mut eval_perm = |perm: &[usize]| {
        let mut ie: Vec<(usize, usize)> = internal
            .iter()
            .map(|&(u, v)| {
                let a = perm[u];
                let b = perm[v];
                (a.min(b), a.max(b))
            })
            .collect();
        ie.sort_unstable();
        let mut la: Vec<(usize, usize)> = leg_vertex
            .iter()
            .enumerate()
            .filter_map(|(leg, &ov)| ov.map(|v| (leg, perm[v])))
            .collect();
        la.sort_unstable();
        match &best {
            None => best = Some((ie, la)),
            Some(cur) if (ie.as_slice(), la.as_slice()) < (cur.0.as_slice(), cur.1.as_slice()) => {
                best = Some((ie, la));
            }
            _ => {}
        }
    };

    // Since every connected component touches at least one leg, canonicalizing by minimum leg
    // per vertex gives a very small search space when legs are distinct!
    // Group vertices by their minimum incident leg (usize::MAX if none).
    let mut min_leg = vec![usize::MAX; nv];
    for (leg, &ov) in leg_vertex.iter().enumerate() {
        if let Some(v) = ov {
            if leg < min_leg[v] {
                min_leg[v] = leg;
            }
        }
    }
    let mut order: Vec<usize> = (0..nv).collect();
    order.sort_by_key(|&v| min_leg[v]);

    // Vertices with distinct min_leg < MAX are already ordered relative to each other;
    // only permute vertices sharing the same min_leg (for max_v <= 6, typically 1..2 groups).
    let mut perm = vec![0usize; nv];
    let mut groups: Vec<Vec<usize>> = Vec::new();
    for v in order {
        if let Some(g) = groups.last_mut() {
            if min_leg[g[0]] == min_leg[v] {
                g.push(v);
                continue;
            }
        }
        groups.push(vec![v]);
    }

    // Assign consecutive labels to groups in increasing min_leg order; permute only within ties.
    fn assign_groups(
        gi: usize,
        offset: usize,
        groups: &[Vec<usize>],
        perm: &mut [usize],
        eval: &mut dyn FnMut(&[usize]),
    ) {
        if gi == groups.len() {
            eval(perm);
            return;
        }
        let g = &groups[gi];
        let mut p: Vec<usize> = (0..g.len()).collect();
        fn permute_slice(
            idx: usize,
            g: &[usize],
            offset: usize,
            p: &mut [usize],
            perm: &mut [usize],
            next_call: &mut dyn FnMut(&mut [usize]),
        ) {
            if idx == p.len() {
                for (i, &v) in g.iter().enumerate() {
                    perm[v] = offset + p[i];
                }
                next_call(perm);
                return;
            }
            for j in idx..p.len() {
                p.swap(idx, j);
                permute_slice(idx + 1, g, offset, p, perm, next_call);
                p.swap(idx, j);
            }
        }
        let next_offset = offset + g.len();
        permute_slice(0, g, offset, &mut p, perm, &mut |pm| {
            assign_groups(gi + 1, next_offset, groups, pm, eval);
        });
    }

    assign_groups(0, 0, &groups, &mut perm, &mut eval_perm);

    let (internal_edges, leg_attachments) = best.unwrap();
    KpoleCanonKey {
        num_vertices: nv,
        straight_edges: s_edges,
        internal_edges,
        leg_attachments,
    }
}

/// Enumerate all non-isomorphic loopless internal graphs (or multigraphs) on `nv` vertices
/// with `e_int` edges and maximum degree `<= 3`.
fn enumerate_internal_graphs(nv: usize, e_int: usize, allow_parallel: bool) -> Vec<Vec<(usize, usize)>> {
    let mut pairs = Vec::new();
    for u in 0..nv {
        for v in (u + 1)..nv {
            pairs.push((u, v));
        }
    }

    let mut seen: HashSet<Vec<(usize, usize)>> = HashSet::new();
    let mut out = Vec::new();
    let mut deg = vec![0u8; nv];
    let mut edges = Vec::with_capacity(e_int);

    fn canon_graph(nv: usize, edges: &[(usize, usize)]) -> Vec<(usize, usize)> {
        let mut perm: Vec<usize> = (0..nv).collect();
        let mut best: Option<Vec<(usize, usize)>> = None;
        fn rec(
            idx: usize,
            edges: &[(usize, usize)],
            perm: &mut [usize],
            best: &mut Option<Vec<(usize, usize)>>,
        ) {
            if idx == perm.len() {
                let mut e: Vec<(usize, usize)> = edges
                    .iter()
                    .map(|&(u, v)| {
                        let a = perm[u];
                        let b = perm[v];
                        (a.min(b), a.max(b))
                    })
                    .collect();
                e.sort_unstable();
                match best {
                    None => *best = Some(e),
                    Some(cur) if e < *cur => *best = Some(e),
                    _ => {}
                }
                return;
            }
            for j in idx..perm.len() {
                perm.swap(idx, j);
                rec(idx + 1, edges, perm, best);
                perm.swap(idx, j);
            }
        }
        rec(0, edges, &mut perm, &mut best);
        best.unwrap()
    }

    fn dfs(
        start_pair: usize,
        remaining: usize,
        pairs: &[(usize, usize)],
        nv: usize,
        allow_parallel: bool,
        deg: &mut [u8],
        edges: &mut Vec<(usize, usize)>,
        seen: &mut HashSet<Vec<(usize, usize)>>,
        out: &mut Vec<Vec<(usize, usize)>>,
    ) {
        if remaining == 0 {
            let ck = canon_graph(nv, edges);
            if seen.insert(ck.clone()) {
                out.push(ck);
            }
            return;
        }
        for pi in start_pair..pairs.len() {
            let (u, v) = pairs[pi];
            if deg[u] >= 3 || deg[v] >= 3 {
                continue;
            }
            deg[u] += 1;
            deg[v] += 1;
            edges.push((u, v));
            let next_pi = if allow_parallel { pi } else { pi + 1 };
            dfs(next_pi, remaining - 1, pairs, nv, allow_parallel, deg, edges, seen, out);
            edges.pop();
            deg[u] -= 1;
            deg[v] -= 1;
        }
    }

    dfs(0, e_int, &pairs, nv, allow_parallel, &mut deg, &mut edges, &mut seen, &mut out);
    out
}

/// Enumerate all non-isomorphic smaller loopless cubic `k`-poles matching `opts`.
///
/// Deduplication preserves leg indices `0..k-1` while quotienting by vertex relabellings.
pub fn enumerate_smaller_kpoles(k: usize, opts: &EnumerateOptions) -> Result<Vec<NamedMultipole>, String> {
    if k > 8 {
        return Err(format!("enumerate_smaller_kpoles supports k <= 8 (got {k})"));
    }
    if opts.max_vertices > 7 {
        return Err(format!(
            "enumerate_smaller_kpoles supports max_vertices <= 7 (got {})",
            opts.max_vertices
        ));
    }

    let mut seen: HashSet<KpoleCanonKey> = HashSet::new();
    let mut results = Vec::new();

    let start_n = k % 2;
    let mut n = start_n;
    while n < opts.max_vertices {
        if n == 0 {
            if opts.allow_disconnected {
                let matchings = perfect_matchings(k);
                for matching in matchings {
                    let edges: Vec<Edge> = matching
                        .iter()
                        .map(|&(a, b)| Edge {
                            a: Endpoint::Leg(a),
                            b: Endpoint::Leg(b),
                        })
                        .collect();
                    let name = format_straight_name(0, &[], &matching);
                    let m = Multipole::new(0, k, edges)?;
                    let ck = canonical_kpole_key(0, &[], &vec![None; k], &matching);
                    if seen.insert(ck) {
                        results.push(NamedMultipole { name, multipole: m });
                    }
                }
            }
            n += 2;
            continue;
        }

        // 3*n - 2*e_int = s <= k, and e_int <= 3*n/2.
        let min_e_int = if 3 * n > k { (3 * n - k + 1) / 2 } else { 0 };
        let max_e_int = (3 * n) / 2;
        for e_int in min_e_int..=max_e_int {
            let s = 3 * n - 2 * e_int;
            if s > k || (k - s) % 2 != 0 {
                continue;
            }
            let num_straight = (k - s) / 2;
            if !opts.allow_disconnected && num_straight > 0 {
                continue;
            }
            if !opts.allow_straight_edges_with_vertices && n > 1 && num_straight > 0 {
                continue;
            }

            let internal_graphs = enumerate_internal_graphs(n, e_int, opts.allow_parallel);
            for internal in internal_graphs {
                let mut need = vec![3usize; n];
                for &(u, v) in &internal {
                    need[u] -= 1;
                    need[v] -= 1;
                }
                // Reject any closed (0-leg) component and optionally disconnected internal graphs.
                let (has_closed, comp_count) = internal_component_info(n, &internal, &need);
                if has_closed {
                    continue;
                }
                if !opts.allow_disconnected && (comp_count > 1 || num_straight > 0) {
                    continue;
                }

                // Choose `2 * num_straight` legs for straight edges and pair them.
                let mut chosen = Vec::with_capacity(2 * num_straight);
                enumerate_leg_assignments(
                    0,
                    k,
                    2 * num_straight,
                    &mut chosen,
                    &mut |straight_legs| {
                        let mut rem_legs = Vec::with_capacity(s);
                        let mut is_straight = vec![false; k];
                        for &l in straight_legs {
                            is_straight[l] = true;
                        }
                        for l in 0..k {
                            if !is_straight[l] {
                                rem_legs.push(l);
                            }
                        }

                        // Perfect matchings of the straight legs.
                        let smatchings = perfect_matchings(straight_legs.len());
                        let mut straight_pairs_list = Vec::with_capacity(smatchings.len());
                        for sm in smatchings {
                            let pairs: Vec<(usize, usize)> = sm
                                .into_iter()
                                .map(|(a, b)| (straight_legs[a], straight_legs[b]))
                                .collect();
                            straight_pairs_list.push(pairs);
                        }

                        // Assign rem_legs to vertices according to need[0..n].
                        let mut leg_vertex = vec![None; k];
                        let mut rem_need = need.clone();
                        assign_remaining_legs(
                            0,
                            &rem_legs,
                            &mut rem_need,
                            &mut leg_vertex,
                            &mut |lv| {
                                for straight_pairs in &straight_pairs_list {
                                    let ck = canonical_kpole_key(n, &internal, lv, straight_pairs);
                                    if seen.insert(ck.clone()) {
                                        let mut edges = Vec::with_capacity(
                                            internal.len() + rem_legs.len() + straight_pairs.len(),
                                        );
                                        for &(u, v) in &ck.internal_edges {
                                            edges.push(Edge {
                                                a: Endpoint::Vertex(u),
                                                b: Endpoint::Vertex(v),
                                            });
                                        }
                                        for &(leg, v) in &ck.leg_attachments {
                                            edges.push(Edge {
                                                a: Endpoint::Vertex(v),
                                                b: Endpoint::Leg(leg),
                                            });
                                        }
                                        for &(a, b) in &ck.straight_edges {
                                            edges.push(Edge {
                                                a: Endpoint::Leg(a),
                                                b: Endpoint::Leg(b),
                                            });
                                        }
                                        let name = format_kpole_name(
                                            n,
                                            &ck.internal_edges,
                                            &ck.leg_attachments,
                                            &ck.straight_edges,
                                        );
                                        if let Ok(m) = Multipole::new(n, k, edges) {
                                            results.push(NamedMultipole { name, multipole: m });
                                        }
                                    }
                                }
                            },
                        );
                    },
                );
            }
        }
        n += 2;
    }

    Ok(results)
}

fn internal_component_info(nv: usize, internal: &[(usize, usize)], need: &[usize]) -> (bool, usize) {
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); nv];
    for &(u, v) in internal {
        adj[u].push(v);
        adj[v].push(u);
    }
    let mut visited = vec![false; nv];
    let mut stack = Vec::new();
    let mut has_closed = false;
    let mut comps = 0usize;
    for s in 0..nv {
        if visited[s] {
            continue;
        }
        comps += 1;
        let mut leg_sum = 0usize;
        visited[s] = true;
        stack.push(s);
        while let Some(u) = stack.pop() {
            leg_sum += need[u];
            for &v in &adj[u] {
                if !visited[v] {
                    visited[v] = true;
                    stack.push(v);
                }
            }
        }
        if leg_sum == 0 {
            has_closed = true;
        }
    }
    (has_closed, comps)
}

fn enumerate_leg_assignments(
    start: usize,
    k: usize,
    pick: usize,
    chosen: &mut Vec<usize>,
    cb: &mut dyn FnMut(&[usize]),
) {
    if pick == 0 {
        cb(chosen);
        return;
    }
    if k - start < pick {
        return;
    }
    for i in start..=(k - pick) {
        chosen.push(i);
        enumerate_leg_assignments(i + 1, k, pick - 1, chosen, cb);
        chosen.pop();
    }
}

fn assign_remaining_legs(
    li: usize,
    rem_legs: &[usize],
    rem_need: &mut [usize],
    leg_vertex: &mut [Option<usize>],
    cb: &mut dyn FnMut(&[Option<usize>]),
) {
    if li == rem_legs.len() {
        cb(leg_vertex);
        return;
    }
    let leg = rem_legs[li];
    for v in 0..rem_need.len() {
        if rem_need[v] == 0 {
            continue;
        }
        rem_need[v] -= 1;
        leg_vertex[leg] = Some(v);
        assign_remaining_legs(li + 1, rem_legs, rem_need, leg_vertex, cb);
        leg_vertex[leg] = None;
        rem_need[v] += 1;
    }
}

fn format_straight_name(nv: usize, _internal: &[(usize, usize)], straight: &[(usize, usize)]) -> String {
    let mut parts: Vec<String> = straight.iter().map(|&(a, b)| format!("{a}{b}")).collect();
    parts.sort();
    format!("{nv}v:straight({})", parts.join("|"))
}

fn format_kpole_name(
    nv: usize,
    internal: &[(usize, usize)],
    leg_attachments: &[(usize, usize)],
    straight: &[(usize, usize)],
) -> String {
    let mut groups: Vec<Vec<usize>> = vec![Vec::new(); nv];
    for &(leg, v) in leg_attachments {
        groups[v].push(leg);
    }
    for g in &mut groups {
        g.sort_unstable();
    }
    let mut parts = Vec::new();
    for (v, g) in groups.iter().enumerate() {
        let legs: String = g.iter().map(|l| l.to_string()).collect();
        parts.push(format!("v{v}[{legs}]"));
    }
    if !internal.is_empty() {
        let ie: Vec<String> = internal.iter().map(|&(u, v)| format!("{u}-{v}")).collect();
        parts.push(format!("e({})", ie.join(",")));
    }
    if !straight.is_empty() {
        let se: Vec<String> = straight.iter().map(|&(a, b)| format!("{a}{b}")).collect();
        parts.push(format!("s({})", se.join("|")));
    }
    format!("{nv}v:{}", parts.join(";"))
}

// ---------------------------------------------------------------------------
// 5. Certified reductions
// ---------------------------------------------------------------------------

/// How a reduction was certified.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReductionMode {
    /// `K(C) = ∅`: `C` is reducible outright (any smaller valid replacement works).
    KempeEmpty,
    /// `R(C') ⊆ R(C)` directly for every leg partition `π`.
    DirectContainment,
    /// `K(C) ∩ R(C') = ∅` for every leg partition `π` (Kempe-strengthened reduction).
    KempeDisjoint,
}

impl ReductionMode {
    pub fn as_str(self) -> &'static str {
        match self {
            ReductionMode::KempeEmpty => "kempe_empty",
            ReductionMode::DirectContainment => "direct_containment",
            ReductionMode::KempeDisjoint => "kempe_disjoint",
        }
    }
}

/// Replacement certificate for one leg partition `π` of `{0..k-1}` (all blocks size `>= 2`).
#[derive(Clone, Debug)]
pub struct PartitionReplacement {
    pub partition: Vec<Vec<usize>>,
    pub replacement_name: String,
    pub replacement_vertices: usize,
    pub replacement_edges: Vec<Edge>,
    pub r_c_prime_count: usize,
    pub c_prime_connected: bool,
    pub has_closed_component: bool,
    pub contained_in_r_c: bool,
    pub disjoint_from_kempe: bool,
    pub contracted_multigraph_edges: Vec<(usize, usize)>,
    pub contracted_connected: bool,
    pub contracted_bridgeless: bool,
    pub internal_cut_refinements_bridgeless: bool,
    pub caveats: Vec<String>,
}

/// Full reduction certificate for a cubic `k`-pole `C` in a given label system.
#[derive(Clone, Debug)]
pub struct ReductionCertificate {
    pub system: String,
    pub source_name: String,
    pub source_vertices: usize,
    pub source_legs: usize,
    pub source_edges: Vec<Edge>,
    pub r_c_count: usize,
    pub kempe_count: usize,
    pub kempe_rounds: usize,
    pub mode: ReductionMode,
    pub replacements: Vec<PartitionReplacement>,
}

fn edge_to_json(e: &Edge) -> String {
    let ep = |p: Endpoint| match p {
        Endpoint::Vertex(v) => format!("\"v{v}\""),
        Endpoint::Leg(l) => format!("\"l{l}\""),
    };
    format!("[{},{}]", ep(e.a), ep(e.b))
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

impl ReductionCertificate {
    /// Format the certificate as a human-readable text block.
    pub fn to_text(&self) -> String {
        let mut s = String::new();
        let _ = writeln!(
            s,
            "ReductionCertificate [{}]: {} ({}v, {} legs) | mode={} | |R(C)|={} | |K(C)|={} (rounds={})",
            self.system,
            self.source_name,
            self.source_vertices,
            self.source_legs,
            self.mode.as_str(),
            self.r_c_count,
            self.kempe_count,
            self.kempe_rounds
        );
        for pr in &self.replacements {
            let part_str: Vec<String> = pr
                .partition
                .iter()
                .map(|b| {
                    let items: Vec<String> = b.iter().map(|x| x.to_string()).collect();
                    format!("{{{}}}", items.join(","))
                })
                .collect();
            let _ = writeln!(
                s,
                "  partition {} -> {} ({}v) | |R(C')|={} | conn={} | sub={} | disjK={} | contracted_bl={} | cut_ref_bl={}",
                part_str.join(" "),
                pr.replacement_name,
                pr.replacement_vertices,
                pr.r_c_prime_count,
                pr.c_prime_connected,
                pr.contained_in_r_c,
                pr.disjoint_from_kempe,
                pr.contracted_bridgeless,
                pr.internal_cut_refinements_bridgeless
            );
            let edges_str: Vec<String> = pr
                .contracted_multigraph_edges
                .iter()
                .map(|&(u, v)| format!("({u},{v})"))
                .collect();
            let _ = writeln!(s, "    contracted_edges: [{}]", edges_str.join(", "));
            for cav in &pr.caveats {
                let _ = writeln!(s, "    caveat: {cav}");
            }
        }
        s
    }

    /// Format the certificate as self-contained JSON (no external serde dependency).
    pub fn to_json(&self) -> String {
        let mut s = String::new();
        s.push('{');
        let _ = write!(
            s,
            "\"system\":\"{}\",\"source_name\":\"{}\",\"source_vertices\":{},\"source_legs\":{},",
            json_escape(&self.system),
            json_escape(&self.source_name),
            self.source_vertices,
            self.source_legs
        );
        let src_edges: Vec<String> = self.source_edges.iter().map(edge_to_json).collect();
        let _ = write!(
            s,
            "\"source_edges\":[{}],\"r_c_count\":{},\"kempe_count\":{},\"kempe_rounds\":{},\"mode\":\"{}\",\"replacements\":[",
            src_edges.join(","),
            self.r_c_count,
            self.kempe_count,
            self.kempe_rounds,
            self.mode.as_str()
        );
        for (i, pr) in self.replacements.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            let part_json: Vec<String> = pr
                .partition
                .iter()
                .map(|b| {
                    let items: Vec<String> = b.iter().map(|x| x.to_string()).collect();
                    format!("[{}]", items.join(","))
                })
                .collect();
            let rep_edges: Vec<String> = pr.replacement_edges.iter().map(edge_to_json).collect();
            let c_edges: Vec<String> = pr
                .contracted_multigraph_edges
                .iter()
                .map(|&(u, v)| format!("[{u},{v}]"))
                .collect();
            let caveats: Vec<String> = pr
                .caveats
                .iter()
                .map(|c| format!("\"{}\"", json_escape(c)))
                .collect();
            let _ = write!(
                s,
                "{{\"partition\":[{}],\"replacement_name\":\"{}\",\"replacement_vertices\":{},\"replacement_edges\":[{}],\"r_c_prime_count\":{},\"c_prime_connected\":{},\"has_closed_component\":{},\"contained_in_r_c\":{},\"disjoint_from_kempe\":{},\"contracted_multigraph_edges\":[{}],\"contracted_connected\":{},\"contracted_bridgeless\":{},\"internal_cut_refinements_bridgeless\":{},\"caveats\":[{}]}}",
                part_json.join(","),
                json_escape(&pr.replacement_name),
                pr.replacement_vertices,
                rep_edges.join(","),
                pr.r_c_prime_count,
                pr.c_prime_connected,
                pr.has_closed_component,
                pr.contained_in_r_c,
                pr.disjoint_from_kempe,
                c_edges.join(","),
                pr.contracted_connected,
                pr.contracted_bridgeless,
                pr.internal_cut_refinements_bridgeless,
                caveats.join(",")
            );
        }
        s.push_str("]}");
        s
    }
}

/// Precomputed candidate replacement with its relation.
pub struct CandidateRelation {
    pub name: String,
    pub multipole: Multipole,
    pub relation: Relation,
    pub connected: bool,
    pub has_closed_component: bool,
    pub has_parallel: bool,
    pub has_loop: bool,
}

/// Precompute relations for all enumerated smaller `k`-poles (filtering out empty relations).
pub fn prepare_candidates<S: LabelSystem>(
    candidates: &[NamedMultipole],
    sys: &S,
) -> Result<Vec<CandidateRelation>, String> {
    let mut out = Vec::with_capacity(candidates.len());
    for cand in candidates {
        let rel = relation(&cand.multipole, sys, false)?;
        if rel.is_empty() {
            // Never allow empty R(C') as a replacement.
            continue;
        }
        let connected = cand.multipole.is_connected();
        let has_closed = has_closed_component(&cand.multipole);
        let (has_parallel, has_loop) = has_parallel_or_loop(&cand.multipole);
        out.push(CandidateRelation {
            name: cand.name.clone(),
            multipole: cand.multipole.clone(),
            relation: rel,
            connected,
            has_closed_component: has_closed,
            has_parallel,
            has_loop,
        });
    }
    // Prefer fewer vertices, then connected, then simple (no parallel/loops).
    out.sort_by_key(|c| {
        (
            c.multipole.num_vertices(),
            !c.connected,
            c.has_parallel,
            c.has_loop,
            c.name.clone(),
        )
    });
    Ok(out)
}

/// Attempt to certify a reduction of `c` using `candidates` under `sys`.
///
/// If `use_kempe` is true, computes the Kempe closure `K(C)` and accepts either direct containment
/// `R(C') ⊆ R(C)` or Kempe disjointness `K(C) ∩ R(C') = ∅` (or `K(C) = ∅` outright).
/// Returns `Ok(None)` if some leg partition lacks a valid smaller bridgeless replacement.
pub fn try_reduce<S: LabelSystem>(
    c_name: &str,
    c: &Multipole,
    sys: &S,
    candidates: &[CandidateRelation],
    use_kempe: bool,
) -> Result<Option<ReductionCertificate>, String> {
    c.validate()?;
    let k = c.num_legs();
    let r_c = relation(c, sys, false)?;
    let kempe = kempe_closure(&r_c, sys)?;
    let (c_parallel, c_loop) = has_parallel_or_loop(c);

    let partitions = leg_partitions(k);
    if partitions.is_empty() {
        return Err(format!("no valid leg partitions (all blocks >= 2) for k={k}"));
    }

    // Filter candidates strictly smaller than C and matching leg count & system.
    let mut usable: Vec<(&CandidateRelation, bool, bool)> = Vec::new();
    for cand in candidates {
        if cand.multipole.num_legs() != k || cand.multipole.num_vertices() >= c.num_vertices() {
            continue;
        }
        if cand.has_closed_component || cand.relation.is_empty() {
            continue;
        }
        let contained = check_containment(&r_c, &cand.relation)?.contained;
        let disj_k = if use_kempe {
            kempe.is_disjoint_from(&cand.relation)?
        } else {
            false
        };
        if contained || disj_k {
            usable.push((cand, contained, disj_k));
        }
    }

    let mut all_direct = true;
    let mut replacements = Vec::with_capacity(partitions.len());
    for partition in &partitions {
        let mut chosen: Option<PartitionReplacement> = None;
        for &(cand, contained, disj_k) in &usable {
            let mg = MultiGraph::from_contraction(&cand.multipole, partition)?;
            let analysis = mg.analyze_connectivity();
            if !analysis.bridgeless {
                continue;
            }
            let cut_ref_ok = if cand.connected {
                true
            } else {
                check_internal_cut_refinements(&cand.multipole, partition)?
            };
            if !cut_ref_ok {
                continue;
            }

            let mut caveats = Vec::new();
            if !cand.connected {
                caveats.push(
                    "C' is disconnected; general contraction lemma assumes connected C' (verified all internal single-cut refinements stay bridgeless)."
                        .to_string(),
                );
            }
            if cand.has_parallel {
                caveats.push("C' contains parallel internal edges.".to_string());
            }
            if cand.has_loop {
                caveats.push("C' contains a self-loop.".to_string());
            }
            if c_parallel {
                caveats.push("Source C contains parallel internal edges.".to_string());
            }
            if c_loop {
                caveats.push("Source C contains a self-loop.".to_string());
            }
            if !contained {
                all_direct = false;
            }

            chosen = Some(PartitionReplacement {
                partition: partition.clone(),
                replacement_name: cand.name.clone(),
                replacement_vertices: cand.multipole.num_vertices(),
                replacement_edges: cand.multipole.edges().to_vec(),
                r_c_prime_count: cand.relation.len(),
                c_prime_connected: cand.connected,
                has_closed_component: cand.has_closed_component,
                contained_in_r_c: contained,
                disjoint_from_kempe: disj_k,
                contracted_multigraph_edges: mg.edges,
                contracted_connected: analysis.connected,
                contracted_bridgeless: analysis.bridgeless,
                internal_cut_refinements_bridgeless: cut_ref_ok,
                caveats,
            });
            break;
        }
        match chosen {
            Some(pr) => replacements.push(pr),
            None => return Ok(None),
        }
    }

    let mode = if kempe.is_empty() && use_kempe {
        ReductionMode::KempeEmpty
    } else if all_direct {
        ReductionMode::DirectContainment
    } else {
        ReductionMode::KempeDisjoint
    };

    Ok(Some(ReductionCertificate {
        system: sys.name().to_string(),
        source_name: c_name.to_string(),
        source_vertices: c.num_vertices(),
        source_legs: k,
        source_edges: c.edges().to_vec(),
        r_c_count: r_c.len(),
        kempe_count: kempe.len(),
        kempe_rounds: kempe.rounds,
        mode,
        replacements,
    }))
}

// ---------------------------------------------------------------------------
// 6. Three-edge cuts, and pieces made of two short cycles
// ---------------------------------------------------------------------------

/// Distribution of unordered leg label-size patterns for a 3-pole.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThreeCutAnalysis {
    pub system_name: &'static str,
    pub total_tuples: usize,
    /// Map from sorted label-size triple `[s0, s1, s2]` to tuple count.
    pub size_pattern_counts: BTreeMap<[usize; 3], usize>,
}

/// Analyze which unordered label-size patterns occur on the 3 legs of a 3-pole `m`.
pub fn analyze_three_edge_cut<S: LabelSystem>(
    m: &Multipole,
    sys: &S,
) -> Result<ThreeCutAnalysis, String> {
    if m.num_legs() != 3 {
        return Err(format!(
            "analyze_three_edge_cut requires a 3-pole (got {} legs)",
            m.num_legs()
        ));
    }
    let rel = relation(m, sys, false)?;
    let mut counts: BTreeMap<[usize; 3], usize> = BTreeMap::new();
    for (tup, _) in rel.iter_tuples() {
        let mut sizes = [
            sys.label_size(tup[0]),
            sys.label_size(tup[1]),
            sys.label_size(tup[2]),
        ];
        sizes.sort_unstable();
        *counts.entry(sizes).or_insert(0) += 1;
    }
    Ok(ThreeCutAnalysis {
        system_name: sys.name(),
        total_tuples: rel.len(),
        size_pattern_counts: counts,
    })
}

/// Build two cycles of lengths `a` and `b` sharing a single edge (a theta-like 2-cycle patch).
/// Vertex count is `a + b - 2`, leg count is `a + b - 4`.
pub fn two_cycles_sharing_edge(a: usize, b: usize) -> Result<Multipole, String> {
    if a < 3 || b < 3 {
        return Err("cycle lengths must be >= 3".to_string());
    }
    // Shared edge (0, 1). Cycle A continues through 2..a-1. Cycle B continues through a..a+b-3.
    let n = a + b - 2;
    let mut edges = Vec::new();
    edges.push(Edge {
        a: Endpoint::Vertex(0),
        b: Endpoint::Vertex(1),
    });
    // Cycle A path: 1 -> 2 -> ... -> (a-1) -> 0
    let mut prev = 1;
    for v in 2..a {
        edges.push(Edge {
            a: Endpoint::Vertex(prev),
            b: Endpoint::Vertex(v),
        });
        prev = v;
    }
    edges.push(Edge {
        a: Endpoint::Vertex(prev),
        b: Endpoint::Vertex(0),
    });
    // Cycle B path: 1 -> a -> ... -> (a+b-3) -> 0
    prev = 1;
    for v in a..n {
        edges.push(Edge {
            a: Endpoint::Vertex(prev),
            b: Endpoint::Vertex(v),
        });
        prev = v;
    }
    edges.push(Edge {
        a: Endpoint::Vertex(prev),
        b: Endpoint::Vertex(0),
    });
    // Vertices 0 and 1 already have degree 3; vertices 2..n have degree 2 -> 1 leg each.
    let mut leg = 0usize;
    for v in 2..n {
        edges.push(Edge {
            a: Endpoint::Vertex(v),
            b: Endpoint::Leg(leg),
        });
        leg += 1;
    }
    Multipole::new(n, leg, edges)
}

/// Build two cycles of lengths `a` and `b` sharing a path of length 2 (3 vertices, 2 edges).
/// Of the `a + b - 3` vertices, the two ends of the path have degree 3 and every other vertex
/// carries one leg, which gives `a + b - 5` legs.
pub fn two_cycles_sharing_2path(a: usize, b: usize) -> Result<Multipole, String> {
    if a < 4 || b < 4 {
        return Err("cycle lengths sharing a 2-path in a cubic graph must be >= 4".to_string());
    }
    // Shared path: 0 - 1 - 2.
    // Cycle A closes 2 -> 3..a-1 -> 0.
    // Cycle B closes 2 -> a..a+b-4 -> 0.
    let n = a + b - 3;
    let mut edges = vec![
        Edge { a: Endpoint::Vertex(0), b: Endpoint::Vertex(1) },
        Edge { a: Endpoint::Vertex(1), b: Endpoint::Vertex(2) },
    ];
    let mut prev = 2;
    for v in 3..a {
        edges.push(Edge { a: Endpoint::Vertex(prev), b: Endpoint::Vertex(v) });
        prev = v;
    }
    edges.push(Edge { a: Endpoint::Vertex(prev), b: Endpoint::Vertex(0) });
    prev = 2;
    for v in a..n {
        edges.push(Edge { a: Endpoint::Vertex(prev), b: Endpoint::Vertex(v) });
        prev = v;
    }
    edges.push(Edge { a: Endpoint::Vertex(prev), b: Endpoint::Vertex(0) });

    // Vertex 1 and vertices 3..n have degree 2 -> 1 leg each.
    let mut leg = 0usize;
    edges.push(Edge { a: Endpoint::Vertex(1), b: Endpoint::Leg(leg) });
    leg += 1;
    for v in 3..n {
        edges.push(Edge { a: Endpoint::Vertex(v), b: Endpoint::Leg(leg) });
        leg += 1;
    }
    Multipole::new(n, leg, edges)
}

/// Build two cycles of lengths `a` and `b` sharing a path of length 3 (4 vertices, 3 edges).
/// Vertex count is `a + b - 4`, leg count is `a + b - 6`.
pub fn two_cycles_sharing_3path(a: usize, b: usize) -> Result<Multipole, String> {
    if a < 5 || b < 5 {
        return Err("cycle lengths sharing a 3-path in a cubic graph must be >= 5".to_string());
    }
    // Shared path: 0 - 1 - 2 - 3.
    let n = a + b - 4;
    let mut edges = vec![
        Edge { a: Endpoint::Vertex(0), b: Endpoint::Vertex(1) },
        Edge { a: Endpoint::Vertex(1), b: Endpoint::Vertex(2) },
        Edge { a: Endpoint::Vertex(2), b: Endpoint::Vertex(3) },
    ];
    // Cycle A closes 3 -> 4..a-1 -> 0.
    let mut prev = 3;
    for v in 4..a {
        edges.push(Edge { a: Endpoint::Vertex(prev), b: Endpoint::Vertex(v) });
        prev = v;
    }
    edges.push(Edge { a: Endpoint::Vertex(prev), b: Endpoint::Vertex(0) });
    // Cycle B closes 3 -> a..a+b-5 -> 0.
    prev = 3;
    for v in a..n {
        edges.push(Edge { a: Endpoint::Vertex(prev), b: Endpoint::Vertex(v) });
        prev = v;
    }
    edges.push(Edge { a: Endpoint::Vertex(prev), b: Endpoint::Vertex(0) });

    // Vertices 1, 2 and 4..n have degree 2 -> 1 leg each.
    let mut leg = 0usize;
    for v in [1, 2] {
        edges.push(Edge { a: Endpoint::Vertex(v), b: Endpoint::Leg(leg) });
        leg += 1;
    }
    for v in 4..n {
        edges.push(Edge { a: Endpoint::Vertex(v), b: Endpoint::Leg(leg) });
        leg += 1;
    }
    Multipole::new(n, leg, edges)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cat::multipole::{BergeFulkerson, FanRaspaud, FourCover};

    fn straight_pair_4(a: usize, b: usize, c: usize, d: usize) -> Multipole {
        Multipole::new(
            0,
            4,
            vec![
                Edge { a: Endpoint::Leg(a), b: Endpoint::Leg(b) },
                Edge { a: Endpoint::Leg(c), b: Endpoint::Leg(d) },
            ],
        )
        .unwrap()
    }

    fn tree_4(a: usize, b: usize, c: usize, d: usize) -> Multipole {
        Multipole::new(
            2,
            4,
            vec![
                Edge { a: Endpoint::Vertex(0), b: Endpoint::Vertex(1) },
                Edge { a: Endpoint::Vertex(0), b: Endpoint::Leg(a) },
                Edge { a: Endpoint::Vertex(0), b: Endpoint::Leg(b) },
                Edge { a: Endpoint::Vertex(1), b: Endpoint::Leg(c) },
                Edge { a: Endpoint::Vertex(1), b: Endpoint::Leg(d) },
            ],
        )
        .unwrap()
    }

    #[test]
    fn leg_partition_counts() {
        assert_eq!(leg_partitions(0).len(), 1);
        assert_eq!(leg_partitions(1).len(), 0);
        assert_eq!(leg_partitions(2).len(), 1);
        assert_eq!(leg_partitions(3).len(), 1);
        assert_eq!(leg_partitions(4).len(), 4);
        assert_eq!(leg_partitions(5).len(), 11);
        assert_eq!(leg_partitions(6).len(), 41);
    }

    #[test]
    fn multigraph_tarjan_handles_parallel_and_loops() {
        // Two parallel edges: connected and bridgeless.
        let mg = MultiGraph { num_vertices: 2, edges: vec![(0, 1), (0, 1)] };
        let a = mg.analyze_connectivity();
        assert!(a.connected && a.bridgeless && a.bridge_edges.is_empty());

        // Single edge: connected, NOT bridgeless.
        let mg1 = MultiGraph { num_vertices: 2, edges: vec![(0, 1)] };
        let a1 = mg1.analyze_connectivity();
        assert!(a1.connected && !a1.bridgeless && a1.bridge_edges == vec![0]);

        // Two triangles joined by a bridge, with self-loops on vertices 0 and 5.
        let mg2 = MultiGraph {
            num_vertices: 6,
            edges: vec![
                (0, 0), (0, 1), (1, 2), (2, 0),
                (2, 3), // bridge index 4
                (3, 4), (4, 5), (5, 3), (5, 5),
            ],
        };
        let a2 = mg2.analyze_connectivity();
        assert!(a2.connected && !a2.bridgeless && a2.bridge_edges == vec![4]);
    }

    #[test]
    fn rejects_empty_replacement_relation() {
        let c4 = Multipole::cycle(4).unwrap();
        let rc = relation(&c4, &FanRaspaud, false).unwrap();
        let empty = Relation::empty(FanRaspaud.name(), 4, FanRaspaud.num_labels());
        let err = check_containment(&rc, &empty).unwrap_err();
        assert!(err.contains("empty"));
    }

    #[test]
    fn enumerate_smaller_kpoles_counts() {
        let k4_gd = enumerate_smaller_kpoles(4, &EnumerateOptions::gate_gd(4)).unwrap();
        assert_eq!(k4_gd.len(), 6); // 3 straight pairs + 3 trees

        let k4_all = enumerate_smaller_kpoles(4, &EnumerateOptions::all_loopless(4)).unwrap();
        assert_eq!(k4_all.len(), 12); // 3 straight + 3 trees + 6 digon+straight

        let k5_gd = enumerate_smaller_kpoles(5, &EnumerateOptions::gate_gd(5)).unwrap();
        assert_eq!(k5_gd.len(), 25); // 10 (1v+straight) + 15 (3v path)

        let k5_all = enumerate_smaller_kpoles(5, &EnumerateOptions::all_loopless(5)).unwrap();
        // Verify all_loopless includes the 25 gate_gd plus digon+1v (10), triangle+straight (10),
        // digon+pendant+straight (30), and K3-doubled+2straight (15) = 90 total loopless 5-poles
        // with |V| in {1, 3} and no closed 0-leg components.
        println!("k5_all count = {}", k5_all.len());
        assert_eq!(k5_all.len(), 90);
        // Without excess straight edges on 3v (only e_int=2 on 3v, e_int=0 on 1v): 10 + 15 + 10 = 35.
        let k5_no_excess = enumerate_smaller_kpoles(
            5,
            &EnumerateOptions {
                max_vertices: 5,
                allow_parallel: true,
                allow_disconnected: true,
                allow_straight_edges_with_vertices: false,
            },
        )
        .unwrap();
        assert_eq!(k5_no_excess.len(), 35);

        // Ensure all generated k-poles validate and have no closed components.
        for nm in &k5_all {
            nm.multipole.validate().unwrap();
            assert!(!has_closed_component(&nm.multipole));
        }
    }

    #[test]
    fn gate_gd_c4_containments_and_kempe() {
        let c4 = Multipole::cycle(4).unwrap();
        let s01_23 = straight_pair_4(0, 1, 2, 3);
        let s02_13 = straight_pair_4(0, 2, 1, 3);
        let s03_12 = straight_pair_4(0, 3, 1, 2);
        let t01_23 = tree_4(0, 1, 2, 3);
        let t02_13 = tree_4(0, 2, 1, 3);
        let t03_12 = tree_4(0, 3, 1, 2);

        // #57 FourCover: only tree 02|13 contained; K = 210
        let rc57 = relation(&c4, &FourCover, false).unwrap();
        let k57 = kempe_closure(&rc57, &FourCover).unwrap();
        assert_eq!(k57.len(), 210);
        assert!(!check_containment(&rc57, &relation(&s01_23, &FourCover, false).unwrap()).unwrap().contained);
        assert!(!check_containment(&rc57, &relation(&s02_13, &FourCover, false).unwrap()).unwrap().contained);
        assert!(!check_containment(&rc57, &relation(&s03_12, &FourCover, false).unwrap()).unwrap().contained);
        assert!(!check_containment(&rc57, &relation(&t01_23, &FourCover, false).unwrap()).unwrap().contained);
        assert!(check_containment(&rc57, &relation(&t02_13, &FourCover, false).unwrap()).unwrap().contained);
        assert!(!check_containment(&rc57, &relation(&t03_12, &FourCover, false).unwrap()).unwrap().contained);

        // #99 FanRaspaud: straight 01|23, straight 03|12, tree 02|13; K = 126
        let rc99 = relation(&c4, &FanRaspaud, false).unwrap();
        let k99 = kempe_closure(&rc99, &FanRaspaud).unwrap();
        assert_eq!(k99.len(), 126);
        assert!(check_containment(&rc99, &relation(&s01_23, &FanRaspaud, false).unwrap()).unwrap().contained);
        assert!(!check_containment(&rc99, &relation(&s02_13, &FanRaspaud, false).unwrap()).unwrap().contained);
        assert!(check_containment(&rc99, &relation(&s03_12, &FanRaspaud, false).unwrap()).unwrap().contained);
        assert!(!check_containment(&rc99, &relation(&t01_23, &FanRaspaud, false).unwrap()).unwrap().contained);
        assert!(check_containment(&rc99, &relation(&t02_13, &FanRaspaud, false).unwrap()).unwrap().contained);
        assert!(!check_containment(&rc99, &relation(&t03_12, &FanRaspaud, false).unwrap()).unwrap().contained);

        // #98 BergeFulkerson: straight 01|23, straight 03|12, tree 02|13; K = 0
        let rc98 = relation(&c4, &BergeFulkerson, false).unwrap();
        let k98 = kempe_closure(&rc98, &BergeFulkerson).unwrap();
        assert_eq!(k98.len(), 0);
        assert!(check_containment(&rc98, &relation(&s01_23, &BergeFulkerson, false).unwrap()).unwrap().contained);
        assert!(!check_containment(&rc98, &relation(&s02_13, &BergeFulkerson, false).unwrap()).unwrap().contained);
        assert!(check_containment(&rc98, &relation(&s03_12, &BergeFulkerson, false).unwrap()).unwrap().contained);
        assert!(!check_containment(&rc98, &relation(&t01_23, &BergeFulkerson, false).unwrap()).unwrap().contained);
        assert!(check_containment(&rc98, &relation(&t02_13, &BergeFulkerson, false).unwrap()).unwrap().contained);
        assert!(!check_containment(&rc98, &relation(&t03_12, &BergeFulkerson, false).unwrap()).unwrap().contained);

        // Certified reduction of C4 in #99 must succeed across all 4 partitions!
        let cands99 = prepare_candidates(
            &enumerate_smaller_kpoles(4, &EnumerateOptions::gate_gd(4)).unwrap(),
            &FanRaspaud,
        )
        .unwrap();
        let cert99 = try_reduce("C4", &c4, &FanRaspaud, &cands99, true)
            .unwrap()
            .expect("C4 must be reducible in #99");
        assert_eq!(cert99.mode, ReductionMode::DirectContainment);
        assert_eq!(cert99.replacements.len(), 4);
        assert!(cert99.to_json().contains("\"replacement_name\""));
        assert!(cert99.to_text().contains("ReductionCertificate"));
        // Verify partition {0,2},{1,3} uses disconnected straight 01|23 and has caveat + cut refinement check!
        let p_02_13 = cert99
            .replacements
            .iter()
            .find(|r| r.partition == vec![vec![0, 2], vec![1, 3]])
            .unwrap();
        assert!(!p_02_13.c_prime_connected);
        assert!(p_02_13.contracted_bridgeless);
        assert!(p_02_13.internal_cut_refinements_bridgeless);
        assert!(!p_02_13.caveats.is_empty());
    }

    #[test]
    fn gate_gd_c5_not_reducible_and_kempe() {
        let c5 = Multipole::cycle(5).unwrap();
        let k5_raw = enumerate_smaller_kpoles(5, &EnumerateOptions::gate_gd(5)).unwrap();
        assert_eq!(k5_raw.len(), 25);
        let k5_all = enumerate_smaller_kpoles(5, &EnumerateOptions::all_loopless(5)).unwrap();

        // #57 FourCover: K = 4740, not reducible even with Kempe (across ALL loopless 5-poles).
        let r57 = relation(&c5, &FourCover, false).unwrap();
        let k57 = kempe_closure(&r57, &FourCover).unwrap();
        assert_eq!(k57.len(), 4740);
        let cands57 = prepare_candidates(&k5_all, &FourCover).unwrap();
        assert!(try_reduce("C5", &c5, &FourCover, &cands57, true).unwrap().is_none());

        // #99 FanRaspaud: K = 1320, not reducible even with Kempe (across ALL loopless 5-poles).
        let r99 = relation(&c5, &FanRaspaud, false).unwrap();
        let k99 = kempe_closure(&r99, &FanRaspaud).unwrap();
        assert_eq!(k99.len(), 1320);
        let cands99 = prepare_candidates(&k5_all, &FanRaspaud).unwrap();
        assert!(try_reduce("C5", &c5, &FanRaspaud, &cands99, true).unwrap().is_none());

        // #98 BergeFulkerson: K = 16650, not reducible even with Kempe (across ALL loopless 5-poles).
        let r98 = relation(&c5, &BergeFulkerson, false).unwrap();
        let k98 = kempe_closure(&r98, &BergeFulkerson).unwrap();
        assert_eq!(k98.len(), 16650);
        let cands98 = prepare_candidates(&k5_all, &BergeFulkerson).unwrap();
        assert!(try_reduce("C5", &c5, &BergeFulkerson, &cands98, true).unwrap().is_none());
    }
}
