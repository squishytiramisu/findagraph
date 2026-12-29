//! Boundary relations of cubic multipoles under local edge-labelling rules.
//!
//! A cubic `k`-pole `M` consists of degree-3 vertices, internal edges (parallel edges and
//! self-loops allowed), and `k` ordered boundary legs (each either dangling at a vertex or one end
//! of a straight edge joining two legs directly). Given a [`LabelSystem`] (such as
//! [`FourCover`] for #57, [`FanRaspaud`] for #99, or [`BergeFulkerson`] for #98), the boundary
//! relation `R(M)` is the set of all boundary label tuples extendable to a valid labelling of `M`,
//! optionally weighted by exact extension counts using [`crate::cat::exact::Exact`].
//!
//! Tuple indexing uses little-endian base-`L`:
//! `index = t[0] + t[1]*L + ... + t[k-1]*L^(k-1)`.
//!
//! Leg permutations use the gather convention: `new_tuple[i] = old_tuple[perm[i]]`, so `perm[i]`
//! names the old leg placed at new position `i`.

use crate::bits::Bits;
use crate::cat::exact::Exact;
use crate::graph::Graph;
use crate::graph6::decode_graph6;
use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::OnceLock;

/// Default upper limit on relation entries and intermediate DP table entries.
pub const DEFAULT_MAX_ENTRIES: usize = 20_000_000;

/// Fast non-cryptographic hasher matching `crate::cat::fold::FastHasher`.
#[derive(Default)]
struct FastHasher(u64);

impl Hasher for FastHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 32)
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.write_u64(u64::from(b));
        }
    }

    #[inline]
    fn write_u64(&mut self, x: u64) {
        let y = (self.0.rotate_left(5) ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        self.0 = y ^ (y >> 29);
    }

    #[inline]
    fn write_u128(&mut self, x: u128) {
        self.write_u64(x as u64);
        self.write_u64((x >> 64) as u64);
    }
}

type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FastHasher>>;

/// A local edge-labelling rule for cubic multipoles.
///
/// Each edge and leg carries a label in `0..self.num_labels()`. At every degree-3 vertex, the
/// ordered triple `(a, b, c)` of incident half-edge labels must satisfy `is_valid_triple`. When
/// two half-edges are glued across an edge or leg join, their labels satisfy `b == self.dual(a)`.
/// For matching-cover systems, `dual` is the identity.
pub trait LabelSystem: Clone + std::fmt::Debug {
    /// Short canonical name of this label system.
    fn name(&self) -> &'static str;

    /// Total number of edge labels `L`.
    fn num_labels(&self) -> usize;

    /// Number of matching indices (`0` for non-matching systems such as flows).
    fn num_indices(&self) -> usize;

    /// Bitmask of matching indices present in `label` (`0` for non-matching systems).
    fn label_mask(&self, label: u8) -> u32;

    /// Inverse lookup from matching-index bitmask to label id, if valid.
    fn label_from_mask(&self, mask: u32) -> Option<u8> {
        if self.num_indices() == 0 {
            return None;
        }
        (0..self.num_labels() as u8).find(|&l| self.label_mask(l) == mask)
    }

    /// Number of matching indices contained in `label`.
    fn label_size(&self, label: u8) -> usize {
        self.label_mask(label).count_ones() as usize
    }

    /// Whether `label` contains matching index `idx`.
    fn contains_index(&self, label: u8, idx: usize) -> bool {
        idx < self.num_indices() && (self.label_mask(label) & (1u32 << idx)) != 0
    }

    /// Dual label on the opposite half-edge when gluing two legs.
    fn dual(&self, label: u8) -> u8;

    /// All valid ordered triples `(a, b, c)` at a degree-3 vertex.
    fn valid_triples(&self) -> &[(u8, u8, u8)];

    /// Whether `(a, b, c)` is a valid ordered triple at a degree-3 vertex.
    fn is_valid_triple(&self, a: u8, b: u8, c: u8) -> bool {
        self.valid_triples().contains(&(a, b, c))
    }

    /// Label permutations induced by the index-symmetry group `S_n`.
    /// Each entry maps `label -> perm[label]` and acts on all legs simultaneously.
    fn symmetries(&self) -> &[Vec<u8>];

    /// Optional additive edge cost (used e.g. for shortest cycle covers #94).
    fn edge_cost(&self, _label: u8) -> Option<i64> {
        None
    }

    /// Whether `tuple` satisfies the parity invariant for a cubic multipole on `num_vertices`
    /// vertices: each matching index appears on a number of legs congruent to `num_vertices mod 2`
    /// (and `num_vertices % 2 == tuple.len() % 2`).
    fn is_parity_admissible(&self, tuple: &[u8], num_vertices: usize) -> bool {
        if tuple.iter().any(|&l| usize::from(l) >= self.num_labels()) {
            return false;
        }
        let n_idx = self.num_indices();
        if n_idx == 0 {
            return true;
        }
        if (num_vertices & 1) != (tuple.len() & 1) {
            return false;
        }
        let target = (num_vertices & 1) as u32;
        let mut parity = 0u32;
        for &l in tuple {
            parity ^= self.label_mask(l);
        }
        let all_mask = (1u32 << n_idx) - 1;
        let expected = if target == 0 { 0 } else { all_mask };
        (parity & all_mask) == expected
    }

    /// Human-readable representation of a label.
    fn format_label(&self, label: u8) -> String {
        if self.num_indices() == 0 {
            return label.to_string();
        }
        let mask = self.label_mask(label);
        let parts: Vec<String> = (0..self.num_indices())
            .filter(|&i| (mask >> i) & 1 != 0)
            .map(|i| i.to_string())
            .collect();
        format!("{{{}}}", parts.join(","))
    }
}

/// Helper data for matching-subset label systems.
struct MatchingSystemData {
    masks: Vec<u32>,
    mask_to_label: Vec<Option<u8>>,
    triples: Vec<(u8, u8, u8)>,
    symmetries: Vec<Vec<u8>>,
}

impl MatchingSystemData {
    fn build(num_indices: usize, allowed_sizes: &[usize]) -> Self {
        let total_masks = 1usize << num_indices;
        let all_mask = (total_masks - 1) as u32;
        let mut masks = Vec::new();
        let mut mask_to_label = vec![None; total_masks];
        for m in 0..total_masks {
            let sz = m.count_ones() as usize;
            if allowed_sizes.contains(&sz) {
                let id = masks.len() as u8;
                masks.push(m as u32);
                mask_to_label[m] = Some(id);
            }
        }
        let mut triples = Vec::new();
        let l = masks.len();
        for a in 0..l {
            let ma = masks[a];
            for b in 0..l {
                let mb = masks[b];
                if (ma & mb) != 0 {
                    continue;
                }
                let mc = all_mask ^ (ma | mb);
                if let Some(c) = mask_to_label[mc as usize] {
                    triples.push((a as u8, b as u8, c));
                }
            }
        }
        let symmetries = build_index_symmetries(num_indices, &masks, &mask_to_label);
        Self { masks, mask_to_label, triples, symmetries }
    }
}

fn build_index_symmetries(num_indices: usize, masks: &[u32], mask_to_label: &[Option<u8>]) -> Vec<Vec<u8>> {
    fn gen(
        pos: usize,
        cur: &mut Vec<usize>,
        used: &mut [bool],
        masks: &[u32],
        mask_to_label: &[Option<u8>],
        out: &mut Vec<Vec<u8>>,
    ) {
        if pos == cur.len() {
            let mut label_perm = Vec::with_capacity(masks.len());
            for &m in masks {
                let mut nm = 0u32;
                for (i, &pi) in cur.iter().enumerate() {
                    if (m >> i) & 1 != 0 {
                        nm |= 1u32 << pi;
                    }
                }
                label_perm.push(mask_to_label[nm as usize].expect("symmetry preserves allowed sizes"));
            }
            out.push(label_perm);
            return;
        }
        for i in 0..cur.len() {
            if !used[i] {
                used[i] = true;
                cur[pos] = i;
                gen(pos + 1, cur, used, masks, mask_to_label, out);
                used[i] = false;
            }
        }
    }

    let mut out = Vec::new();
    let mut cur = vec![0usize; num_indices];
    let mut used = vec![false; num_indices];
    gen(0, &mut cur, &mut used, masks, mask_to_label, &mut out);
    out
}

/// Problem #57: covering a cubic graph with 4 perfect matchings (repeated allowed).
///
/// 4 indices, label sizes in `{1, 2}` -> 10 labels, 36 ordered triples (6 unordered), 24 symmetries.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FourCover;

impl FourCover {
    fn data() -> &'static MatchingSystemData {
        static DATA: OnceLock<MatchingSystemData> = OnceLock::new();
        DATA.get_or_init(|| MatchingSystemData::build(4, &[1, 2]))
    }
}

impl LabelSystem for FourCover {
    fn name(&self) -> &'static str {
        "four_cover"
    }
    fn num_labels(&self) -> usize {
        Self::data().masks.len()
    }
    fn num_indices(&self) -> usize {
        4
    }
    fn label_mask(&self, label: u8) -> u32 {
        Self::data().masks[label as usize]
    }
    fn label_from_mask(&self, mask: u32) -> Option<u8> {
        Self::data().mask_to_label.get(mask as usize).copied().flatten()
    }
    fn dual(&self, label: u8) -> u8 {
        label
    }
    fn valid_triples(&self) -> &[(u8, u8, u8)] {
        &Self::data().triples
    }
    fn symmetries(&self) -> &[Vec<u8>] {
        &Self::data().symmetries
    }
}

/// Problem #99: Fan-Raspaud conjecture — 3 perfect matchings with no common edge (repeated allowed).
///
/// 3 indices, label sizes in `{0, 1, 2}` -> 7 labels, 24 ordered triples (4 unordered), 6 symmetries.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FanRaspaud;

impl FanRaspaud {
    fn data() -> &'static MatchingSystemData {
        static DATA: OnceLock<MatchingSystemData> = OnceLock::new();
        DATA.get_or_init(|| MatchingSystemData::build(3, &[0, 1, 2]))
    }
}

impl LabelSystem for FanRaspaud {
    fn name(&self) -> &'static str {
        "fan_raspaud"
    }
    fn num_labels(&self) -> usize {
        Self::data().masks.len()
    }
    fn num_indices(&self) -> usize {
        3
    }
    fn label_mask(&self, label: u8) -> u32 {
        Self::data().masks[label as usize]
    }
    fn label_from_mask(&self, mask: u32) -> Option<u8> {
        Self::data().mask_to_label.get(mask as usize).copied().flatten()
    }
    fn dual(&self, label: u8) -> u8 {
        label
    }
    fn valid_triples(&self) -> &[(u8, u8, u8)] {
        &Self::data().triples
    }
    fn symmetries(&self) -> &[Vec<u8>] {
        &Self::data().symmetries
    }
}

/// Problem #98: Berge-Fulkerson conjecture — 6 perfect matchings covering each edge twice (repeated allowed).
///
/// 6 indices, label size `{2}` -> 15 labels, 90 ordered triples (15 unordered), 720 symmetries.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BergeFulkerson;

impl BergeFulkerson {
    fn data() -> &'static MatchingSystemData {
        static DATA: OnceLock<MatchingSystemData> = OnceLock::new();
        DATA.get_or_init(|| MatchingSystemData::build(6, &[2]))
    }
}

impl LabelSystem for BergeFulkerson {
    fn name(&self) -> &'static str {
        "berge_fulkerson"
    }
    fn num_labels(&self) -> usize {
        Self::data().masks.len()
    }
    fn num_indices(&self) -> usize {
        6
    }
    fn label_mask(&self, label: u8) -> u32 {
        Self::data().masks[label as usize]
    }
    fn label_from_mask(&self, mask: u32) -> Option<u8> {
        Self::data().mask_to_label.get(mask as usize).copied().flatten()
    }
    fn dual(&self, label: u8) -> u8 {
        label
    }
    fn valid_triples(&self) -> &[(u8, u8, u8)] {
        &Self::data().triples
    }
    fn symmetries(&self) -> &[Vec<u8>] {
        &Self::data().symmetries
    }
}

/// One end of an edge in a cubic multipole.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Endpoint {
    /// Attached to internal vertex `v` (`0..num_vertices`).
    Vertex(usize),
    /// Exposed as ordered boundary leg `l` (`0..num_legs`).
    Leg(usize),
}

/// An edge in a cubic multipole. Parallel edges and self-loops are permitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Edge {
    pub a: Endpoint,
    pub b: Endpoint,
}

impl Edge {
    pub fn internal(u: usize, v: usize) -> Self {
        Edge { a: Endpoint::Vertex(u), b: Endpoint::Vertex(v) }
    }
    pub fn dangling(v: usize, leg: usize) -> Self {
        Edge { a: Endpoint::Vertex(v), b: Endpoint::Leg(leg) }
    }
    pub fn straight(leg_a: usize, leg_b: usize) -> Self {
        Edge { a: Endpoint::Leg(leg_a), b: Endpoint::Leg(leg_b) }
    }
}

/// A cubic `k`-pole: vertices of degree 3, internal edges, and `k` ordered boundary legs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Multipole {
    num_vertices: usize,
    num_legs: usize,
    edges: Vec<Edge>,
}

impl Multipole {
    /// Build and validate a cubic multipole from vertex count, leg count, and edges.
    pub fn new(num_vertices: usize, num_legs: usize, edges: Vec<Edge>) -> Result<Self, String> {
        let m = Self { num_vertices, num_legs, edges };
        m.validate()?;
        Ok(m)
    }

    /// Build a closed cubic graph (`num_legs == 0`) from an edge list.
    pub fn from_edges(num_vertices: usize, edges: &[(usize, usize)]) -> Result<Self, String> {
        let list = edges.iter().map(|&(u, v)| Edge::internal(u, v)).collect();
        Self::new(num_vertices, 0, list)
    }

    /// Build a closed cubic graph from a [`Graph`].
    pub fn from_graph<B: Bits>(g: &Graph<B>) -> Result<Self, String> {
        Self::from_edges(g.n(), &g.edge_list())
    }

    /// Decode a `graph6` string as a closed cubic graph.
    pub fn from_graph6(s: &str) -> Result<Self, String> {
        let g = decode_graph6::<u128>(s)?;
        Self::from_graph(&g)
    }

    /// Empty closed 0-pole (0 vertices, 0 legs, 0 edges).
    pub fn empty() -> Self {
        Self { num_vertices: 0, num_legs: 0, edges: Vec::new() }
    }

    /// A single straight edge joining legs 0 and 1 (0 vertices, 2 legs).
    pub fn straight_edge() -> Self {
        Self { num_vertices: 0, num_legs: 2, edges: vec![Edge::straight(0, 1)] }
    }

    /// A single vertex with dangling legs 0, 1, 2 (1 vertex, 3 legs).
    pub fn single_vertex() -> Self {
        Self {
            num_vertices: 1,
            num_legs: 3,
            edges: vec![Edge::dangling(0, 0), Edge::dangling(0, 1), Edge::dangling(0, 2)],
        }
    }

    /// A digon: 2 vertices joined by 2 parallel edges, with leg 0 at vertex 0 and leg 1 at vertex 1.
    pub fn digon() -> Self {
        Self {
            num_vertices: 2,
            num_legs: 2,
            edges: vec![
                Edge::internal(0, 1),
                Edge::internal(0, 1),
                Edge::dangling(0, 0),
                Edge::dangling(1, 1),
            ],
        }
    }

    /// A triangle: 3 vertices in a cycle with legs 0, 1, 2 at vertices 0, 1, 2.
    pub fn triangle() -> Self {
        Self::cycle(3).expect("triangle is a valid 3-cycle")
    }

    /// A `k`-cycle (`k >= 2`) with vertices `0..k` and legs `0..k` in cyclic order.
    pub fn cycle(k: usize) -> Result<Self, String> {
        if k < 2 {
            return Err(format!("cycle length must be >= 2, got {k}"));
        }
        let mut edges = Vec::with_capacity(2 * k);
        for i in 0..k {
            edges.push(Edge::internal(i, (i + 1) % k));
            edges.push(Edge::dangling(i, i));
        }
        Self::new(k, k, edges)
    }

    /// A 2-vertex tree (4-pole): vertex 0 has legs 0, 1; vertex 1 has legs 2, 3; edge 0-1.
    pub fn two_vertex_tree() -> Self {
        Self {
            num_vertices: 2,
            num_legs: 4,
            edges: vec![
                Edge::internal(0, 1),
                Edge::dangling(0, 0),
                Edge::dangling(0, 1),
                Edge::dangling(1, 2),
                Edge::dangling(1, 3),
            ],
        }
    }

    /// A 3-vertex path (5-pole): 0-1-2 with legs 0,1 at 0; leg 2 at 1; legs 3,4 at 2.
    pub fn three_vertex_path() -> Self {
        Self {
            num_vertices: 3,
            num_legs: 5,
            edges: vec![
                Edge::internal(0, 1),
                Edge::internal(1, 2),
                Edge::dangling(0, 0),
                Edge::dangling(0, 1),
                Edge::dangling(1, 2),
                Edge::dangling(2, 3),
                Edge::dangling(2, 4),
            ],
        }
    }

    #[inline]
    pub fn num_vertices(&self) -> usize {
        self.num_vertices
    }

    #[inline]
    pub fn num_legs(&self) -> usize {
        self.num_legs
    }

    #[inline]
    pub fn edges(&self) -> &[Edge] {
        &self.edges
    }

    /// Validate that every vertex has degree exactly 3, every leg appears exactly once, and
    /// all indices are in range.
    pub fn validate(&self) -> Result<(), String> {
        let mut deg = vec![0usize; self.num_vertices];
        let mut leg_deg = vec![0usize; self.num_legs];
        for (ei, e) in self.edges.iter().enumerate() {
            if let (Endpoint::Leg(a), Endpoint::Leg(b)) = (e.a, e.b) {
                if a == b {
                    return Err(format!("edge {ei} joins leg {a} to itself"));
                }
            }
            for ep in [e.a, e.b] {
                match ep {
                    Endpoint::Vertex(v) => {
                        if v >= self.num_vertices {
                            return Err(format!(
                                "edge {ei}: vertex {v} out of range 0..{}",
                                self.num_vertices
                            ));
                        }
                        deg[v] += 1;
                    }
                    Endpoint::Leg(l) => {
                        if l >= self.num_legs {
                            return Err(format!(
                                "edge {ei}: leg {l} out of range 0..{}",
                                self.num_legs
                            ));
                        }
                        leg_deg[l] += 1;
                    }
                }
            }
        }
        if let Some((v, &d)) = deg.iter().enumerate().find(|&(_, &d)| d != 3) {
            return Err(format!("vertex {v} has degree {d}, expected 3"));
        }
        if let Some((l, &d)) = leg_deg.iter().enumerate().find(|&(_, &d)| d != 1) {
            return Err(format!("leg {l} appears {d} times, expected 1"));
        }
        self.check_parity()
    }

    /// Check the parity requirement `|V(M)| ≡ k (mod 2)`.
    pub fn check_parity(&self) -> Result<(), String> {
        if (self.num_vertices & 1) != (self.num_legs & 1) {
            return Err(format!(
                "parity violation: |V|={} and k={} have different parity",
                self.num_vertices, self.num_legs
            ));
        }
        Ok(())
    }

    /// Whether the multipole has no parallel edges, no self-loops, and no straight edges.
    pub fn is_simple(&self) -> bool {
        let mut seen = HashSet::new();
        for e in &self.edges {
            match (e.a, e.b) {
                (Endpoint::Vertex(u), Endpoint::Vertex(v)) => {
                    if u == v || !seen.insert((u.min(v), u.max(v))) {
                        return false;
                    }
                }
                (Endpoint::Leg(_), Endpoint::Leg(_)) => return false,
                _ => {}
            }
        }
        true
    }

    /// Whether all vertices and legs lie in a single connected component.
    /// The empty multipole is considered connected.
    pub fn is_connected(&self) -> bool {
        let total = self.num_vertices + self.num_legs;
        if total <= 1 {
            return true;
        }
        let mut adj = vec![Vec::new(); total];
        let node = |ep: Endpoint| match ep {
            Endpoint::Vertex(v) => v,
            Endpoint::Leg(l) => self.num_vertices + l,
        };
        for e in &self.edges {
            let a = node(e.a);
            let b = node(e.b);
            adj[a].push(b);
            adj[b].push(a);
        }
        let mut seen = vec![false; total];
        let mut q = VecDeque::new();
        seen[0] = true;
        q.push_back(0);
        let mut count = 0usize;
        while let Some(u) = q.pop_front() {
            count += 1;
            for &v in &adj[u] {
                if !seen[v] {
                    seen[v] = true;
                    q.push_back(v);
                }
            }
        }
        count == total
    }

    /// Whether `M` contains a forced bridge: an internal edge whose removal splits a component
    /// into two parts, at least one of which has no legs (so it is a bridge in every completion).
    pub fn has_forced_bridge(&self) -> bool {
        let n = self.num_vertices;
        if n == 0 {
            return false;
        }
        let mut has_leg = vec![false; n];
        let mut adj = vec![Vec::new(); n];
        let mut internal_edges = Vec::new();
        for (ei, e) in self.edges.iter().enumerate() {
            match (e.a, e.b) {
                (Endpoint::Vertex(u), Endpoint::Vertex(v)) => {
                    if u == v {
                        // A self-loop leaves 1 other edge at u, which is necessarily a bridge.
                        return true;
                    }
                    internal_edges.push((ei, u, v));
                    adj[u].push((v, ei));
                    adj[v].push((u, ei));
                }
                (Endpoint::Vertex(u), Endpoint::Leg(_))
                | (Endpoint::Leg(_), Endpoint::Vertex(u)) => {
                    has_leg[u] = true;
                }
                (Endpoint::Leg(_), Endpoint::Leg(_)) => {}
            }
        }
        let mut seen = vec![false; n];
        let mut q = VecDeque::new();
        for (skip, u, v) in internal_edges {
            seen.fill(false);
            q.clear();
            seen[u] = true;
            q.push_back(u);
            let mut u_has_leg = false;
            while let Some(x) = q.pop_front() {
                u_has_leg |= has_leg[x];
                for &(y, ei) in &adj[x] {
                    if ei != skip && !seen[y] {
                        seen[y] = true;
                        q.push_back(y);
                    }
                }
            }
            if seen[v] {
                continue;
            }
            if !u_has_leg {
                return true;
            }
            // Check whether v's side has any leg.
            q.clear();
            seen[v] = true;
            q.push_back(v);
            let mut v_has_leg = false;
            while let Some(x) = q.pop_front() {
                v_has_leg |= has_leg[x];
                for &(y, ei) in &adj[x] {
                    if ei != skip && !seen[y] {
                        seen[y] = true;
                        q.push_back(y);
                    }
                }
            }
            if !v_has_leg {
                return true;
            }
        }
        false
    }

    /// Delete the specified vertices, turning edges between kept and removed vertices into new
    /// legs (appended after existing legs, in edge order). Edges between two removed vertices are
    /// dropped. Returns an error if a removed vertex is incident to an existing leg.
    pub fn remove_vertices(&self, removed: &[usize]) -> Result<Self, String> {
        let mut is_removed = vec![false; self.num_vertices];
        for &v in removed {
            if v >= self.num_vertices {
                return Err(format!("vertex {v} out of range 0..{}", self.num_vertices));
            }
            is_removed[v] = true;
        }
        let mut new_id = vec![usize::MAX; self.num_vertices];
        let mut kept = 0usize;
        for v in 0..self.num_vertices {
            if !is_removed[v] {
                new_id[v] = kept;
                kept += 1;
            }
        }
        let mut edges = Vec::new();
        let mut next_leg = self.num_legs;
        for e in &self.edges {
            match (e.a, e.b) {
                (Endpoint::Vertex(u), Endpoint::Vertex(v)) => {
                    match (is_removed[u], is_removed[v]) {
                        (true, true) => {}
                        (false, false) => edges.push(Edge::internal(new_id[u], new_id[v])),
                        (false, true) => {
                            edges.push(Edge::dangling(new_id[u], next_leg));
                            next_leg += 1;
                        }
                        (true, false) => {
                            edges.push(Edge::dangling(new_id[v], next_leg));
                            next_leg += 1;
                        }
                    }
                }
                (Endpoint::Vertex(u), Endpoint::Leg(l))
                | (Endpoint::Leg(l), Endpoint::Vertex(u)) => {
                    if is_removed[u] {
                        return Err(format!("removing vertex {u} orphans existing leg {l}"));
                    }
                    edges.push(Edge::dangling(new_id[u], l));
                }
                (Endpoint::Leg(a), Endpoint::Leg(b)) => edges.push(Edge::straight(a, b)),
            }
        }
        Self::new(kept, next_leg, edges)
    }

    /// Cut the specified edges by index. Each removed edge splits into two new legs appended
    /// after existing legs (endpoint `a` first, then endpoint `b`).
    pub fn remove_edges(&self, removed: &[usize]) -> Result<Self, String> {
        let mut is_cut = vec![false; self.edges.len()];
        for &ei in removed {
            if ei >= self.edges.len() {
                return Err(format!("edge index {ei} out of range 0..{}", self.edges.len()));
            }
            is_cut[ei] = true;
        }
        let mut edges = Vec::new();
        let mut next_leg = self.num_legs;
        for (ei, &e) in self.edges.iter().enumerate() {
            if !is_cut[ei] {
                edges.push(e);
            } else {
                edges.push(Edge { a: e.a, b: Endpoint::Leg(next_leg) });
                next_leg += 1;
                edges.push(Edge { a: e.b, b: Endpoint::Leg(next_leg) });
                next_leg += 1;
            }
        }
        Self::new(self.num_vertices, next_leg, edges)
    }

    /// Reorder legs using gather convention: old leg `perm[i]` becomes new leg `i`.
    pub fn permute_legs(&self, perm: &[usize]) -> Result<Self, String> {
        check_leg_perm(self.num_legs, perm)?;
        let mut inv = vec![0usize; self.num_legs];
        for (new_l, &old_l) in perm.iter().enumerate() {
            inv[old_l] = new_l;
        }
        let map_ep = |ep| match ep {
            Endpoint::Vertex(v) => Endpoint::Vertex(v),
            Endpoint::Leg(l) => Endpoint::Leg(inv[l]),
        };
        let edges = self.edges.iter().map(|e| Edge { a: map_ep(e.a), b: map_ep(e.b) }).collect();
        Self::new(self.num_vertices, self.num_legs, edges)
    }

    /// Structurally glue `self` and `other` along `pairs` of `(leg_in_self, leg_in_other)`.
    /// Remaining legs are those of `self` in ascending order followed by `other` in ascending order.
    pub fn compose(&self, other: &Self, pairs: &[(usize, usize)]) -> Result<Self, String> {
        let mut used_a = vec![false; self.num_legs];
        let mut used_b = vec![false; other.num_legs];
        for &(la, lb) in pairs {
            if la >= self.num_legs {
                return Err(format!("leg {la} out of range for left multipole ({} legs)", self.num_legs));
            }
            if lb >= other.num_legs {
                return Err(format!("leg {lb} out of range for right multipole ({} legs)", other.num_legs));
            }
            if used_a[la] {
                return Err(format!("left leg {la} glued more than once"));
            }
            if used_b[lb] {
                return Err(format!("right leg {lb} glued more than once"));
            }
            used_a[la] = true;
            used_b[lb] = true;
        }
        let mut rem_a = vec![usize::MAX; self.num_legs];
        let mut next_leg = 0usize;
        for (l, &u) in used_a.iter().enumerate() {
            if !u {
                rem_a[l] = next_leg;
                next_leg += 1;
            }
        }
        let mut rem_b = vec![usize::MAX; other.num_legs];
        for (l, &u) in used_b.iter().enumerate() {
            if !u {
                rem_b[l] = next_leg;
                next_leg += 1;
            }
        }
        let v_off = self.num_vertices;
        let mut nodes: Vec<(Endpoint, Endpoint)> = Vec::with_capacity(self.edges.len() + other.edges.len());
        for e in &self.edges {
            nodes.push((e.a, e.b));
        }
        for e in &other.edges {
            let shift = |ep| match ep {
                Endpoint::Vertex(v) => Endpoint::Vertex(v + v_off),
                Endpoint::Leg(l) => Endpoint::Leg(self.num_legs + l),
            };
            nodes.push((shift(e.a), shift(e.b)));
        }
        // Build combined edge list by merging half-edges at glued leg pairs.
        let mut leg_owner = vec![(0usize, 0usize); self.num_legs + other.num_legs];
        for (ei, &(a, b)) in nodes.iter().enumerate() {
            if let Endpoint::Leg(l) = a {
                leg_owner[l] = (ei, 0);
            }
            if let Endpoint::Leg(l) = b {
                leg_owner[l] = (ei, 1);
            }
        }
        let mut merged_edges = Vec::new();
        let mut adj_edge: HashMap<usize, (usize, usize)> = HashMap::new();
        for &(la, lb) in pairs {
            let lb_idx = self.num_legs + lb;
            adj_edge.insert(la, leg_owner[lb_idx]);
            adj_edge.insert(lb_idx, leg_owner[la]);
        }
        let mut visited_port = vec![[false; 2]; nodes.len()];
        let get_ep = |ei: usize, side: usize| if side == 0 { nodes[ei].0 } else { nodes[ei].1 };
        let remap_open = |l: usize| -> Endpoint {
            if l < self.num_legs {
                Endpoint::Leg(rem_a[l])
            } else {
                Endpoint::Leg(rem_b[l - self.num_legs])
            }
        };
        for ei in 0..nodes.len() {
            for side in 0..2 {
                if visited_port[ei][side] {
                    continue;
                }
                let ep = get_ep(ei, side);
                if let Endpoint::Leg(l) = ep {
                    if adj_edge.contains_key(&l) {
                        continue;
                    }
                }
                let start_ep = match ep {
                    Endpoint::Vertex(v) => Endpoint::Vertex(v),
                    Endpoint::Leg(l) => remap_open(l),
                };
                visited_port[ei][side] = true;
                let mut cur_e = ei;
                let mut cur_side = 1 - side;
                loop {
                    visited_port[cur_e][cur_side] = true;
                    match get_ep(cur_e, cur_side) {
                        Endpoint::Vertex(v) => {
                            merged_edges.push(Edge { a: start_ep, b: Endpoint::Vertex(v) });
                            break;
                        }
                        Endpoint::Leg(l) => {
                            if let Some(&(ne, ns)) = adj_edge.get(&l) {
                                if visited_port[ne][ns] {
                                    break;
                                }
                                visited_port[ne][ns] = true;
                                cur_e = ne;
                                cur_side = 1 - ns;
                            } else {
                                merged_edges.push(Edge { a: start_ep, b: remap_open(l) });
                                break;
                            }
                        }
                    }
                }
            }
        }
        Self::new(self.num_vertices + other.num_vertices, next_leg, merged_edges)
    }

    /// Structurally self-glue pairs of legs of `self`. Remaining legs stay in ascending order.
    pub fn self_glue(&self, pairs: &[(usize, usize)]) -> Result<Self, String> {
        let mut used = vec![false; self.num_legs];
        let mut partner = vec![None; self.num_legs];
        for &(a, b) in pairs {
            if a >= self.num_legs || b >= self.num_legs {
                return Err(format!("leg pair ({a}, {b}) out of range 0..{}", self.num_legs));
            }
            if a == b {
                return Err(format!("cannot self-glue leg {a} to itself"));
            }
            if used[a] || used[b] {
                return Err(format!("leg in pair ({a}, {b}) glued more than once"));
            }
            used[a] = true;
            used[b] = true;
            partner[a] = Some(b);
            partner[b] = Some(a);
        }
        let mut rem = vec![usize::MAX; self.num_legs];
        let mut next_leg = 0usize;
        for (l, &u) in used.iter().enumerate() {
            if !u {
                rem[l] = next_leg;
                next_leg += 1;
            }
        }
        let mut leg_owner = vec![(0usize, 0usize); self.num_legs];
        for (ei, e) in self.edges.iter().enumerate() {
            if let Endpoint::Leg(l) = e.a {
                leg_owner[l] = (ei, 0);
            }
            if let Endpoint::Leg(l) = e.b {
                leg_owner[l] = (ei, 1);
            }
        }
        let mut visited_port = vec![[false; 2]; self.edges.len()];
        let get_ep = |ei: usize, side: usize| if side == 0 { self.edges[ei].a } else { self.edges[ei].b };
        let mut merged_edges = Vec::new();
        for ei in 0..self.edges.len() {
            for side in 0..2 {
                if visited_port[ei][side] {
                    continue;
                }
                let ep = get_ep(ei, side);
                if let Endpoint::Leg(l) = ep {
                    if partner[l].is_some() {
                        continue;
                    }
                }
                let start_ep = match ep {
                    Endpoint::Vertex(v) => Endpoint::Vertex(v),
                    Endpoint::Leg(l) => Endpoint::Leg(rem[l]),
                };
                visited_port[ei][side] = true;
                let mut cur_e = ei;
                let mut cur_side = 1 - side;
                loop {
                    visited_port[cur_e][cur_side] = true;
                    match get_ep(cur_e, cur_side) {
                        Endpoint::Vertex(v) => {
                            merged_edges.push(Edge { a: start_ep, b: Endpoint::Vertex(v) });
                            break;
                        }
                        Endpoint::Leg(l) => {
                            if let Some(pl) = partner[l] {
                                let (ne, ns) = leg_owner[pl];
                                if visited_port[ne][ns] {
                                    break;
                                }
                                visited_port[ne][ns] = true;
                                cur_e = ne;
                                cur_side = 1 - ns;
                            } else {
                                merged_edges.push(Edge { a: start_ep, b: Endpoint::Leg(rem[l]) });
                                break;
                            }
                        }
                    }
                }
            }
        }
        Self::new(self.num_vertices, next_leg, merged_edges)
    }

    /// Convert a closed simple cubic multipole to a [`Graph`].
    pub fn to_graph<B: Bits>(&self) -> Result<Graph<B>, String> {
        if self.num_legs != 0 {
            return Err(format!("expected closed graph (0 legs), got {} legs", self.num_legs));
        }
        if self.num_vertices > B::CAPACITY {
            return Err(format!(
                "vertex count {} exceeds graph capacity {}",
                self.num_vertices,
                B::CAPACITY
            ));
        }
        if !self.is_simple() {
            return Err("multipole is not simple (has parallel edges or self-loops)".to_string());
        }
        let mut g = Graph::empty(self.num_vertices);
        for e in &self.edges {
            if let (Endpoint::Vertex(u), Endpoint::Vertex(v)) = (e.a, e.b) {
                g.add_edge(u, v);
            }
        }
        Ok(g)
    }
}

fn check_leg_perm(k: usize, perm: &[usize]) -> Result<(), String> {
    if perm.len() != k {
        return Err(format!("permutation length {} does not match leg count {k}", perm.len()));
    }
    let mut seen = vec![false; k];
    for &p in perm {
        if p >= k {
            return Err(format!("permutation index {p} out of range 0..{k}"));
        }
        if seen[p] {
            return Err(format!("permutation repeats leg index {p}"));
        }
        seen[p] = true;
    }
    Ok(())
}

/// Number of tuples `num_labels^num_legs`, or `None` if it overflows `u64`.
pub fn total_tuple_space(num_legs: usize, num_labels: usize) -> Option<u64> {
    if num_legs == 0 {
        return Some(1);
    }
    if num_labels == 0 {
        return Some(0);
    }
    let mut acc = 1u64;
    for _ in 0..num_legs {
        acc = acc.checked_mul(num_labels as u64)?;
    }
    Some(acc)
}

/// Encode a tuple `t[0..k]` as a little-endian base-`num_labels` index.
pub fn encode_tuple(tuple: &[u8], num_labels: usize) -> Result<u64, String> {
    if num_labels == 0 {
        return if tuple.is_empty() {
            Ok(0)
        } else {
            Err("cannot encode non-empty tuple with 0 labels".to_string())
        };
    }
    let mut idx = 0u64;
    let mut mult = 1u64;
    let base = num_labels as u64;
    for (i, &l) in tuple.iter().enumerate() {
        if usize::from(l) >= num_labels {
            return Err(format!("label {l} at leg {i} out of range 0..{num_labels}"));
        }
        let term = u64::from(l)
            .checked_mul(mult)
            .ok_or_else(|| "tuple index overflows u64".to_string())?;
        idx = idx
            .checked_add(term)
            .ok_or_else(|| "tuple index overflows u64".to_string())?;
        if i + 1 < tuple.len() {
            mult = mult
                .checked_mul(base)
                .ok_or_else(|| "tuple index space overflows u64".to_string())?;
        }
    }
    Ok(idx)
}

/// Decode a little-endian base-`num_labels` index into `out[0..num_legs]`.
pub fn decode_tuple(mut index: u64, num_legs: usize, num_labels: usize, out: &mut [u8]) {
    debug_assert_eq!(out.len(), num_legs);
    if num_legs == 0 {
        return;
    }
    let base = num_labels as u64;
    for slot in out.iter_mut() {
        *slot = (index % base) as u8;
        index /= base;
    }
}

/// Enumerate all parity-admissible boundary tuples for a cubic `num_legs`-pole.
pub fn parity_admissible_tuples<S: LabelSystem>(sys: &S, num_legs: usize) -> Result<Vec<Vec<u8>>, String> {
    let space = total_tuple_space(num_legs, sys.num_labels())
        .ok_or_else(|| format!("tuple space {}^{} overflows u64", sys.num_labels(), num_legs))?;
    if space > DEFAULT_MAX_ENTRIES as u64 {
        return Err(format!(
            "tuple space {}^{} = {} exceeds limit {}",
            sys.num_labels(),
            num_legs,
            space,
            DEFAULT_MAX_ENTRIES
        ));
    }
    let mut out = Vec::new();
    let mut buf = vec![0u8; num_legs];
    let n_idx = sys.num_indices();
    let all_mask = if n_idx == 0 { 0 } else { (1u32 << n_idx) - 1 };
    let target = if (num_legs & 1) == 0 { 0 } else { all_mask };
    let masks: Vec<u32> = (0..sys.num_labels() as u8).map(|l| sys.label_mask(l)).collect();

    fn rec(
        pos: usize,
        parity: u32,
        target: u32,
        masks: &[u32],
        buf: &mut [u8],
        out: &mut Vec<Vec<u8>>,
    ) {
        if pos == buf.len() {
            if parity == target {
                out.push(buf.to_vec());
            }
            return;
        }
        for (l, &m) in masks.iter().enumerate() {
            buf[pos] = l as u8;
            rec(pos + 1, parity ^ m, target, masks, buf, out);
        }
    }

    rec(0, 0, target, &masks, &mut buf, &mut out);
    Ok(out)
}

/// Enumerate all parity-admissible tuple indices (sorted ascending) for a cubic `num_legs`-pole.
pub fn parity_admissible_indices<S: LabelSystem>(sys: &S, num_legs: usize) -> Result<Vec<u64>, String> {
    let tuples = parity_admissible_tuples(sys, num_legs)?;
    let l = sys.num_labels();
    let mut out = Vec::with_capacity(tuples.len());
    for t in tuples {
        out.push(encode_tuple(&t, l)?);
    }
    out.sort_unstable();
    Ok(out)
}

/// Return the lexicographically smallest image of `tuple` under `sys.symmetries()`, together with
/// the index of the symmetry permutation used.
pub fn canonicalize_tuple<S: LabelSystem>(sys: &S, tuple: &[u8]) -> (Vec<u8>, usize) {
    let syms = sys.symmetries();
    if syms.is_empty() {
        return (tuple.to_vec(), 0);
    }
    let mut best = tuple.to_vec();
    let mut best_idx = 0usize;
    let mut cand = vec![0u8; tuple.len()];
    for (si, perm) in syms.iter().enumerate() {
        for (c, &l) in cand.iter_mut().zip(tuple.iter()) {
            *c = perm[l as usize];
        }
        if si == 0 || cand < best {
            best.copy_from_slice(&cand);
            best_idx = si;
        }
    }
    (best, best_idx)
}

/// Boundary relation of a cubic `k`-pole, stored as sorted unique tuple indices with optional
/// exact counts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Relation {
    system_name: &'static str,
    num_legs: usize,
    num_labels: usize,
    indices: Vec<u64>,
    counts: Option<Vec<Exact>>,
}

impl Relation {
    /// Construct a relation from sorted unique tuple indices and optional matching counts.
    pub fn new(
        system_name: &'static str,
        num_legs: usize,
        num_labels: usize,
        indices: Vec<u64>,
        counts: Option<Vec<Exact>>,
    ) -> Result<Self, String> {
        if let Some(ref c) = counts {
            if c.len() != indices.len() {
                return Err(format!(
                    "counts length {} does not match indices length {}",
                    c.len(),
                    indices.len()
                ));
            }
            if c.iter().any(Exact::is_zero) {
                return Err("relation counts must be strictly positive (omit zero entries)".to_string());
            }
        }
        if indices.windows(2).any(|w| w[0] >= w[1]) {
            return Err("relation indices must be strictly sorted and unique".to_string());
        }
        if let Some(space) = total_tuple_space(num_legs, num_labels) {
            if indices.last().is_some_and(|&x| x >= space) {
                return Err(format!("tuple index exceeds space size {space}"));
            }
        }
        Ok(Self { system_name, num_legs, num_labels, indices, counts })
    }

    pub fn empty(system_name: &'static str, num_legs: usize, num_labels: usize) -> Self {
        Self { system_name, num_legs, num_labels, indices: Vec::new(), counts: None }
    }

    #[inline]
    pub fn system_name(&self) -> &'static str {
        self.system_name
    }

    #[inline]
    pub fn num_legs(&self) -> usize {
        self.num_legs
    }

    #[inline]
    pub fn num_labels(&self) -> usize {
        self.num_labels
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.indices.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.indices.is_empty()
    }

    #[inline]
    pub fn has_counts(&self) -> bool {
        self.counts.is_some()
    }

    #[inline]
    pub fn indices(&self) -> &[u64] {
        &self.indices
    }

    #[inline]
    pub fn counts(&self) -> Option<&[Exact]> {
        self.counts.as_deref()
    }

    #[inline]
    pub fn contains_index(&self, idx: u64) -> bool {
        self.indices.binary_search(&idx).is_ok()
    }

    pub fn contains_tuple(&self, tuple: &[u8]) -> Result<bool, String> {
        if tuple.len() != self.num_legs {
            return Err(format!("tuple length {} does not match leg count {}", tuple.len(), self.num_legs));
        }
        Ok(self.contains_index(encode_tuple(tuple, self.num_labels)?))
    }

    pub fn count_of_index(&self, idx: u64) -> Option<&Exact> {
        let pos = self.indices.binary_search(&idx).ok()?;
        self.counts.as_ref().map(|c| &c[pos])
    }

    pub fn count_of_tuple(&self, tuple: &[u8]) -> Result<Option<&Exact>, String> {
        if tuple.len() != self.num_legs {
            return Err(format!("tuple length {} does not match leg count {}", tuple.len(), self.num_legs));
        }
        Ok(self.count_of_index(encode_tuple(tuple, self.num_labels)?))
    }

    /// Total number of labellings across all tuples, or `None` if counts were not tracked.
    pub fn total_count(&self) -> Option<Exact> {
        let c = self.counts.as_ref()?;
        let mut sum = Exact::from(0);
        for x in c {
            sum = sum.plus(x);
        }
        Some(sum)
    }

    /// Return whether every tuple in `self` is also present in `other`.
    pub fn is_subset_of(&self, other: &Self) -> Result<bool, String> {
        if self.system_name != other.system_name
            || self.num_legs != other.num_legs
            || self.num_labels != other.num_labels
        {
            return Err(format!(
                "incompatible relations: ({}, k={}, L={}) vs ({}, k={}, L={})",
                self.system_name,
                self.num_legs,
                self.num_labels,
                other.system_name,
                other.num_legs,
                other.num_labels
            ));
        }
        let mut j = 0usize;
        let b = &other.indices;
        for &x in &self.indices {
            while j < b.len() && b[j] < x {
                j += 1;
            }
            if j == b.len() || b[j] != x {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub fn decode_at(&self, pos: usize, out: &mut [u8]) {
        decode_tuple(self.indices[pos], self.num_legs, self.num_labels, out);
    }

    /// Decode all tuples in ascending index order.
    pub fn tuples(&self) -> Vec<Vec<u8>> {
        let mut out = Vec::with_capacity(self.indices.len());
        for &idx in &self.indices {
            let mut t = vec![0u8; self.num_legs];
            decode_tuple(idx, self.num_legs, self.num_labels, &mut t);
            out.push(t);
        }
        out
    }

    /// Iterate over decoded tuples and optional exact counts.
    pub fn iter_tuples(&self) -> impl Iterator<Item = (Vec<u8>, Option<&Exact>)> + '_ {
        self.indices.iter().enumerate().map(move |(i, &idx)| {
            let mut t = vec![0u8; self.num_legs];
            decode_tuple(idx, self.num_legs, self.num_labels, &mut t);
            let c = self.counts.as_ref().map(|cs| &cs[i]);
            (t, c)
        })
    }

    /// Apply a label permutation `perm` simultaneously to all legs.
    pub fn apply_symmetry(&self, perm: &[u8]) -> Result<Self, String> {
        if perm.len() != self.num_labels {
            return Err(format!(
                "symmetry length {} does not match label count {}",
                perm.len(),
                self.num_labels
            ));
        }
        let mut buf = vec![0u8; self.num_legs];
        let mut entries: Vec<(u64, Option<Exact>)> = Vec::with_capacity(self.indices.len());
        for (i, &idx) in self.indices.iter().enumerate() {
            decode_tuple(idx, self.num_legs, self.num_labels, &mut buf);
            for slot in &mut buf {
                let p = perm[*slot as usize];
                if usize::from(p) >= self.num_labels {
                    return Err(format!("symmetry maps label {} to out-of-range {p}", *slot));
                }
                *slot = p;
            }
            let nidx = encode_tuple(&buf, self.num_labels)?;
            entries.push((nidx, self.counts.as_ref().map(|c| c[i].clone())));
        }
        entries.sort_unstable_by_key(|e| e.0);
        if entries.windows(2).any(|w| w[0].0 == w[1].0) {
            return Err("symmetry map is not injective".to_string());
        }
        let indices = entries.iter().map(|e| e.0).collect();
        let counts = self
            .counts
            .as_ref()
            .map(|_| entries.into_iter().map(|e| e.1.unwrap()).collect());
        Ok(Self {
            system_name: self.system_name,
            num_legs: self.num_legs,
            num_labels: self.num_labels,
            indices,
            counts,
        })
    }

    /// Verify that `self` is invariant under every symmetry in `sys.symmetries()`.
    pub fn is_symmetry_closed<S: LabelSystem>(&self, sys: &S) -> bool {
        if self.system_name != sys.name() || self.num_labels != sys.num_labels() {
            return false;
        }
        let mut buf = vec![0u8; self.num_legs];
        for perm in sys.symmetries() {
            for (i, &idx) in self.indices.iter().enumerate() {
                decode_tuple(idx, self.num_legs, self.num_labels, &mut buf);
                for slot in &mut buf {
                    *slot = perm[*slot as usize];
                }
                let Ok(nidx) = encode_tuple(&buf, self.num_labels) else {
                    return false;
                };
                match self.indices.binary_search(&nidx) {
                    Err(_) => return false,
                    Ok(j) => {
                        if let Some(ref c) = self.counts {
                            if c[i] != c[j] {
                                return false;
                            }
                        }
                    }
                }
            }
        }
        true
    }

    /// Drop exact counts and return a support-only copy.
    pub fn without_counts(&self) -> Self {
        Self {
            system_name: self.system_name,
            num_legs: self.num_legs,
            num_labels: self.num_labels,
            indices: self.indices.clone(),
            counts: None,
        }
    }
}

/// Precomputed lookup tables for fast vertex-triple completion during DP.
struct TripleTable {
    num_labels: usize,
    duals: Vec<u8>,
    /// All valid triples `(a, b, c)`.
    all: Vec<(u8, u8, u8)>,
    /// Given `a`, pairs `(b, c)`.
    by_0: Vec<Vec<(u8, u8)>>,
    /// Given `b`, pairs `(a, c)`.
    by_1: Vec<Vec<(u8, u8)>>,
    /// Given `c`, pairs `(a, b)`.
    by_2: Vec<Vec<(u8, u8)>>,
    /// Given `(a, b)`, valid `c` values.
    by_01: Vec<Vec<u8>>,
    /// Given `(a, c)`, valid `b` values.
    by_02: Vec<Vec<u8>>,
    /// Given `(b, c)`, valid `a` values.
    by_12: Vec<Vec<u8>>,
    /// Given `(a, b, c)`, whether valid.
    valid_set: HashSet<(u8, u8, u8)>,
}

impl TripleTable {
    fn build<S: LabelSystem>(sys: &S) -> Self {
        let l = sys.num_labels();
        let duals: Vec<u8> = (0..l as u8).map(|x| sys.dual(x)).collect();
        let all = sys.valid_triples().to_vec();
        let mut by_0 = vec![Vec::new(); l];
        let mut by_1 = vec![Vec::new(); l];
        let mut by_2 = vec![Vec::new(); l];
        let mut by_01 = vec![Vec::new(); l * l];
        let mut by_02 = vec![Vec::new(); l * l];
        let mut by_12 = vec![Vec::new(); l * l];
        let mut valid_set = HashSet::with_capacity(all.len());
        for &(a, b, c) in &all {
            let (ai, bi, ci) = (a as usize, b as usize, c as usize);
            by_0[ai].push((b, c));
            by_1[bi].push((a, c));
            by_2[ci].push((a, b));
            by_01[ai * l + bi].push(c);
            by_02[ai * l + ci].push(b);
            by_12[bi * l + ci].push(a);
            valid_set.insert((a, b, c));
        }
        Self { num_labels: l, duals, all, by_0, by_1, by_2, by_01, by_02, by_12, valid_set }
    }

    #[inline]
    fn complete(&self, fixed: [Option<u8>; 3], out: &mut Vec<[u8; 3]>) {
        out.clear();
        let l = self.num_labels;
        match fixed {
            [Some(a), Some(b), Some(c)] => {
                if self.valid_set.contains(&(a, b, c)) {
                    out.push([a, b, c]);
                }
            }
            [Some(a), Some(b), None] => {
                for &c in &self.by_01[a as usize * l + b as usize] {
                    out.push([a, b, c]);
                }
            }
            [Some(a), None, Some(c)] => {
                for &b in &self.by_02[a as usize * l + c as usize] {
                    out.push([a, b, c]);
                }
            }
            [None, Some(b), Some(c)] => {
                for &a in &self.by_12[b as usize * l + c as usize] {
                    out.push([a, b, c]);
                }
            }
            [Some(a), None, None] => {
                for &(b, c) in &self.by_0[a as usize] {
                    out.push([a, b, c]);
                }
            }
            [None, Some(b), None] => {
                for &(a, c) in &self.by_1[b as usize] {
                    out.push([a, b, c]);
                }
            }
            [None, None, Some(c)] => {
                for &(a, b) in &self.by_2[c as usize] {
                    out.push([a, b, c]);
                }
            }
            [None, None, None] => {
                for &(a, b, c) in &self.all {
                    out.push([a, b, c]);
                }
            }
        }
    }
}

/// One incident half-edge slot at a vertex.
#[derive(Clone, Copy, Debug)]
struct SlotInfo {
    edge_id: usize,
    /// `true` if this half-edge is `edge.a`, `false` if `edge.b`.
    is_a: bool,
    /// Opposite endpoint of this edge.
    other: Endpoint,
}

/// Build the 3 incident half-edge slots per vertex in `m`.
fn build_vertex_slots(m: &Multipole) -> Vec<[SlotInfo; 3]> {
    let mut raw: Vec<Vec<SlotInfo>> = vec![Vec::with_capacity(3); m.num_vertices];
    for (ei, e) in m.edges.iter().enumerate() {
        if let Endpoint::Vertex(u) = e.a {
            raw[u].push(SlotInfo { edge_id: ei, is_a: true, other: e.b });
        }
        if let Endpoint::Vertex(v) = e.b {
            raw[v].push(SlotInfo { edge_id: ei, is_a: false, other: e.a });
        }
    }
    raw.into_iter()
        .map(|v| [v[0], v[1], v[2]])
        .collect()
}

/// Choose a vertex ordering that keeps the number of open frontier edges small.
fn good_vertex_order(m: &Multipole, slots: &[[SlotInfo; 3]]) -> Vec<usize> {
    let n = m.num_vertices;
    if n <= 1 {
        return (0..n).collect();
    }
    let starts: Vec<usize> = if n <= 64 {
        (0..n).collect()
    } else {
        // Pick vertices with lowest internal degree plus a few spread-out samples.
        let mut s: Vec<usize> = (0..n).collect();
        s.sort_by_key(|&v| {
            slots[v]
                .iter()
                .filter(|sl| matches!(sl.other, Endpoint::Vertex(u) if u != v))
                .count()
        });
        s.truncate(12);
        s
    };

    let mut best_order = Vec::new();
    let mut best_score = (usize::MAX, usize::MAX);
    let mut placed = vec![false; n];
    let mut order = Vec::with_capacity(n);

    for start in starts {
        placed.fill(false);
        order.clear();
        let mut frontier = 0usize;
        let mut max_f = 0usize;
        let mut sum_f = 0usize;

        for step in 0..n {
            let v = if step == 0 {
                start
            } else {
                let mut best_v = 0usize;
                let mut best_key = (isize::MAX, isize::MAX, usize::MAX);
                for u in 0..n {
                    if placed[u] {
                        continue;
                    }
                    let mut closed = 0isize;
                    let mut opened = 0isize;
                    let mut has_self = false;
                    for sl in &slots[u] {
                        match sl.other {
                            Endpoint::Vertex(w) if w == u => has_self = true,
                            Endpoint::Vertex(w) => {
                                if placed[w] {
                                    closed += 1;
                                } else {
                                    opened += 1;
                                }
                            }
                            Endpoint::Leg(_) => opened += 1,
                        }
                    }
                    let delta = opened - closed;
                    // Prefer closing vertices first, then connected vertices, avoiding isolated opens.
                    let unconnected = if closed == 0 && !has_self { 1 } else { 0 };
                    let key = if closed == 3 || (has_self && closed == 1) {
                        (-10, delta, u)
                    } else {
                        (unconnected, delta, u)
                    };
                    if key < best_key {
                        best_key = key;
                        best_v = u;
                    }
                }
                best_v
            };

            placed[v] = true;
            order.push(v);
            for sl in &slots[v] {
                match sl.other {
                    Endpoint::Vertex(w) if w == v => {}
                    Endpoint::Vertex(w) => {
                        if placed[w] {
                            frontier -= 1;
                        } else {
                            frontier += 1;
                        }
                    }
                    Endpoint::Leg(_) => frontier += 1,
                }
            }
            max_f = max_f.max(frontier);
            sum_f += frontier;
        }

        let score = (max_f, sum_f);
        if score < best_score {
            best_score = score;
            best_order = order.clone();
        }
    }
    best_order
}

/// Packed frontier state for `num_labels <= 16` (4 bits per open half-edge, up to 32 edges).
#[inline]
fn pack_get(state: u128, pos: usize) -> u8 {
    ((state >> (pos * 4)) & 0xf) as u8
}

#[inline]
fn pack_push(state: u128, pos: usize, val: u8) -> u128 {
    state | (u128::from(val) << (pos * 4))
}

#[inline]
fn pack_remove_positions(state: u128, len: usize, remove_mask: u32) -> u128 {
    let mut out = 0u128;
    let mut dst = 0usize;
    for src in 0..len {
        if (remove_mask >> src) & 1 == 0 {
            out |= ((state >> (src * 4)) & 0xf) << (dst * 4);
            dst += 1;
        }
    }
    out
}

/// One element of the DP frontier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FrontierItem {
    /// Open internal edge waiting for its other endpoint; stores the label at the placed end.
    Internal(usize),
    /// Dangling leg already placed; stores the label at the leg.
    Leg(usize),
}

/// Compute the boundary relation of `m` under `sys` with default entry limits.
pub fn relation<S: LabelSystem>(m: &Multipole, sys: &S, with_counts: bool) -> Result<Relation, String> {
    relation_with_limit(m, sys, with_counts, DEFAULT_MAX_ENTRIES)
}

/// Compute the boundary relation of `m` under `sys`, returning `Err` if validation fails or any
/// table exceeds `max_entries`.
pub fn relation_with_limit<S: LabelSystem>(
    m: &Multipole,
    sys: &S,
    with_counts: bool,
    max_entries: usize,
) -> Result<Relation, String> {
    m.validate()?;
    let l = sys.num_labels();
    if l == 0 {
        return Ok(Relation::empty(sys.name(), m.num_legs, l));
    }
    if m.num_legs > 0 {
        let space = total_tuple_space(m.num_legs, l)
            .ok_or_else(|| format!("relation space {}^{} overflows u64", l, m.num_legs))?;
        let _ = space;
    }

    // For matching-cover systems without an all-indices label, any forced bridge kills R(M).
    if sys.num_indices() > 0 {
        let all_mask = (1u32 << sys.num_indices()) - 1;
        if sys.label_from_mask(all_mask).is_none() && m.has_forced_bridge() {
            return Ok(Relation::empty(sys.name(), m.num_legs, l));
        }
    }

    // Collect straight edges to expand after contracting vertices.
    let mut straight_edges: Vec<(usize, usize)> = Vec::new();
    for e in &m.edges {
        if let (Endpoint::Leg(a), Endpoint::Leg(b)) = (e.a, e.b) {
            straight_edges.push((a, b));
        }
    }

    let tt = TripleTable::build(sys);
    let slots = build_vertex_slots(m);
    let order = good_vertex_order(m, &slots);

    // Use fast packed u128 frontier if num_labels <= 16 and max frontier width <= 32.
    // For larger graphs whose pathwidth exceeds 6 (e.g. W34 with 3-edge cuts under #98),
    // prefer greedy min-leg tensor-network contraction, which exploits tree/cut structure.
    let max_fw = max_frontier_width(m, &slots, &order);
    if max_fw > 6 && m.num_vertices >= 4 && m.num_legs == 0 {
        let count = contract_closed_network(m, sys, with_counts, max_entries)?;
        if count.is_zero() {
            return Ok(Relation::empty(sys.name(), 0, l));
        }
        return Ok(Relation {
            system_name: sys.name(),
            num_legs: 0,
            num_labels: l,
            indices: vec![0],
            counts: with_counts.then(|| vec![count]),
        });
    }

    let use_packed = l <= 16 && can_pack_frontier(m, &slots, &order);
    let (frontier, final_states): (Vec<FrontierItem>, Vec<(Vec<u8>, Exact)>) = if use_packed {
        run_dp_packed(m, &slots, &order, &tt, with_counts, max_entries)?
    } else {
        run_dp_vec(m, &slots, &order, &tt, with_counts, max_entries)?
    };

    if final_states.is_empty() {
        return Ok(Relation::empty(sys.name(), m.num_legs, l));
    }

    // Map frontier legs into canonical leg positions 0..num_legs.
    let leg_positions: Vec<usize> = frontier
        .iter()
        .map(|it| match *it {
            FrontierItem::Leg(leg) => leg,
            FrontierItem::Internal(_) => unreachable!("all internal edges are closed after DP"),
        })
        .collect();

    let total_straight = straight_edges.len();
    let straight_mult = total_tuple_space(total_straight, l)
        .ok_or_else(|| format!("straight edge expansion {}^{} overflows u64", l, total_straight))?;
    let expected = (final_states.len() as u128).saturating_mul(u128::from(straight_mult));
    if expected > max_entries as u128 {
        return Err(format!(
            "relation size {expected} exceeds limit {max_entries}"
        ));
    }

    // Verify tuple space fits u64 when encoding indices.
    if total_tuple_space(m.num_legs, l).is_none() {
        return Err(format!("tuple index space {}^{} overflows u64", l, m.num_legs));
    }

    let mut entries: Vec<(u64, Option<Exact>)> = Vec::with_capacity(expected as usize);
    let mut tuple_buf = vec![0u8; m.num_legs];
    let mut straight_vals = vec![0u8; total_straight];
    for (st, cnt) in final_states {
        for (&leg, &val) in leg_positions.iter().zip(st.iter()) {
            tuple_buf[leg] = val;
        }
        expand_straight_edges(
            0,
            &straight_edges,
            &tt.duals,
            &mut straight_vals,
            &mut tuple_buf,
            l,
            if with_counts { Some(&cnt) } else { None },
            &mut entries,
        )?;
    }

    entries.sort_unstable_by_key(|e| e.0);
    let indices: Vec<u64> = entries.iter().map(|e| e.0).collect();
    let counts = if with_counts {
        Some(entries.into_iter().map(|e| e.1.unwrap()).collect())
    } else {
        None
    };
    Ok(Relation {
        system_name: sys.name(),
        num_legs: m.num_legs,
        num_labels: l,
        indices,
        counts,
    })
}

fn expand_straight_edges(
    pos: usize,
    straight: &[(usize, usize)],
    duals: &[u8],
    _vals: &mut [u8],
    tuple_buf: &mut [u8],
    num_labels: usize,
    cnt: Option<&Exact>,
    out: &mut Vec<(u64, Option<Exact>)>,
) -> Result<(), String> {
    if pos == straight.len() {
        let idx = encode_tuple(tuple_buf, num_labels)?;
        out.push((idx, cnt.cloned()));
        return Ok(());
    }
    let (a, b) = straight[pos];
    for x in 0..num_labels as u8 {
        tuple_buf[a] = x;
        tuple_buf[b] = duals[x as usize];
        expand_straight_edges(pos + 1, straight, duals, _vals, tuple_buf, num_labels, cnt, out)?;
    }
    Ok(())
}

fn max_frontier_width(m: &Multipole, slots: &[[SlotInfo; 3]], order: &[usize]) -> usize {
    let mut placed = vec![false; m.num_vertices];
    let mut width = 0usize;
    let mut max_w = 0usize;
    for &v in order {
        placed[v] = true;
        for sl in &slots[v] {
            match sl.other {
                Endpoint::Vertex(w) if w == v => {}
                Endpoint::Vertex(w) => {
                    if placed[w] {
                        width -= 1;
                    } else {
                        width += 1;
                    }
                }
                Endpoint::Leg(_) => width += 1,
            }
        }
        max_w = max_w.max(width);
    }
    max_w
}

/// Contract a closed cubic multipole as a tensor network, repeatedly joining the pair of
/// tensors that minimizes resulting leg count (breaking ties by estimated product size).
/// Handles arbitrary small cuts (such as W34's 3-edge cuts) without pathwidth blowup.
fn contract_closed_network<S: LabelSystem>(
    m: &Multipole,
    sys: &S,
    with_counts: bool,
    max_entries: usize,
) -> Result<Exact, String> {
    let l = sys.num_labels();
    let slots = build_vertex_slots(m);

    // Base 3-leg relation of all valid triples.
    let mut base_entries: Vec<(u64, Option<Exact>)> = sys
        .valid_triples()
        .iter()
        .map(|&(a, b, c)| {
            let idx = u64::from(a) + u64::from(b) * (l as u64) + u64::from(c) * (l as u64) * (l as u64);
            (idx, with_counts.then(|| Exact::from(1)))
        })
        .collect();
    base_entries.sort_unstable_by_key(|e| e.0);
    let base_indices: Vec<u64> = base_entries.iter().map(|e| e.0).collect();
    let base_counts = with_counts.then(|| base_entries.into_iter().map(|e| e.1.unwrap()).collect());
    let base_rel = Relation {
        system_name: sys.name(),
        num_legs: 3,
        num_labels: l,
        indices: base_indices,
        counts: base_counts,
    };

    // Each tensor carries its relation and, for each leg, `(edge_id, is_endpoint_a)`.
    let mut tensors: Vec<(Relation, Vec<(usize, bool)>)> = Vec::with_capacity(m.num_vertices);
    for sl in &slots {
        let mut legs = vec![(sl[0].edge_id, sl[0].is_a), (sl[1].edge_id, sl[1].is_a), (sl[2].edge_id, sl[2].is_a)];
        let mut rel = base_rel.clone();
        // Immediately close any self-loop on this vertex.
        let mut self_pair = None;
        for a in 0..3 {
            for b in (a + 1)..3 {
                if legs[a].0 == legs[b].0 {
                    self_pair = Some((a, b));
                }
            }
        }
        if let Some((a, b)) = self_pair {
            rel = self_glue(&rel, &[(a, b)], sys)?;
            legs = legs
                .into_iter()
                .enumerate()
                .filter(|&(i, _)| i != a && i != b)
                .map(|(_, x)| x)
                .collect();
            if rel.is_empty() {
                return Ok(Exact::from(0));
            }
        }
        tensors.push((rel, legs));
    }

    let mut total_count = Exact::from(1);
    // Precompute a low-width contraction plan (sequence of tensor edge-id pairs to merge)
    // independent of vertex ordering, falling back to greedy min-leg selection if needed.
    let plan = find_contraction_plan(&tensors);
    if let Some(steps) = plan {
        // Track tensor slots by stable ID so plan steps remain valid across merges.
        let mut live: Vec<Option<(Relation, Vec<(usize, bool)>)>> =
            tensors.into_iter().map(Some).collect();
        for (id_a, id_b) in steps {
            let Some((ra, legs_a)) = live[id_a].take() else { continue };
            let Some((rb, legs_b)) = live[id_b].take() else {
                live[id_a] = Some((ra, legs_a));
                continue;
            };
            let mut pairs = Vec::new();
            for (la, &(ea, _)) in legs_a.iter().enumerate() {
                if let Some(lb) = legs_b.iter().position(|&(eb, _)| eb == ea) {
                    pairs.push((la, lb));
                }
            }
            if pairs.is_empty() {
                live[id_a] = Some((ra, legs_a));
                live[id_b] = Some((rb, legs_b));
                continue;
            }
            let mut used_a = vec![false; legs_a.len()];
            let mut used_b = vec![false; legs_b.len()];
            for &(la, lb) in &pairs {
                used_a[la] = true;
                used_b[lb] = true;
            }
            let joined = join(&ra, &rb, &pairs, sys)?;
            if joined.len() > max_entries {
                return Err(format!("contraction tensor exceeded limit {max_entries}"));
            }
            if joined.is_empty() {
                return Ok(Exact::from(0));
            }
            if joined.num_legs() == 0 {
                let c = close(&joined)?;
                if c.is_zero() {
                    return Ok(Exact::from(0));
                }
                total_count = total_count.times(&c);
            } else {
                let mut new_legs = Vec::with_capacity(joined.num_legs());
                for (i, &leg) in legs_a.iter().enumerate() {
                    if !used_a[i] {
                        new_legs.push(leg);
                    }
                }
                for (i, &leg) in legs_b.iter().enumerate() {
                    if !used_b[i] {
                        new_legs.push(leg);
                    }
                }
                live[id_a] = Some((joined, new_legs));
            }
        }
        // Harvest any remaining 0-leg tensors or error if open edges remain.
        for item in live.into_iter().flatten() {
            if item.0.num_legs() == 0 {
                let c = close(&item.0)?;
                if c.is_zero() {
                    return Ok(Exact::from(0));
                }
                total_count = total_count.times(&c);
            } else {
                return Err("disconnected tensor network has open edges".to_string());
            }
        }
        return Ok(total_count);
    }

    while !tensors.is_empty() {
        // Harvest any closed (0-leg) tensors.
        let mut i = 0;
        while i < tensors.len() {
            if tensors[i].0.num_legs() == 0 {
                let c = close(&tensors[i].0)?;
                if c.is_zero() {
                    return Ok(Exact::from(0));
                }
                total_count = total_count.times(&c);
                tensors.swap_remove(i);
            } else {
                i += 1;
            }
        }
        if tensors.is_empty() {
            break;
        }

        // Choose the pair (a, b) sharing at least one edge that minimizes (out_legs, est_work).
        let mut best: Option<((usize, usize, u128), usize, usize, Vec<(usize, usize)>)> = None;
        for a in 0..tensors.len() {
            for b in (a + 1)..tensors.len() {
                let mut pairs = Vec::new();
                for (la, &(ea, _)) in tensors[a].1.iter().enumerate() {
                    if let Some(lb) = tensors[b].1.iter().position(|&(eb, _)| eb == ea) {
                        pairs.push((la, lb));
                    }
                }
                if pairs.is_empty() {
                    continue;
                }
                let out_legs = tensors[a].1.len() + tensors[b].1.len() - 2 * pairs.len();
                let est = (tensors[a].0.len() as u128).saturating_mul(tensors[b].0.len() as u128);
                let size_tie = tensors[a].0.len().min(tensors[b].0.len());
                // Prefer smaller output leg count, then smaller operand product.
                let score = (out_legs, usize::MAX - pairs.len(), est.saturating_add(size_tie as u128));
                if best.as_ref().is_none_or(|cur| score < cur.0) {
                    best = Some((score, a, b, pairs));
                }
            }
        }
        let Some((_, a, b, pairs)) = best else {
            return Err("disconnected tensor network has open edges".to_string());
        };

        let (rb, legs_b) = tensors.swap_remove(b);
        let (ra, legs_a) = tensors.swap_remove(a);
        let mut used_a = vec![false; legs_a.len()];
        let mut used_b = vec![false; legs_b.len()];
        for &(la, lb) in &pairs {
            used_a[la] = true;
            used_b[lb] = true;
        }
        let joined = join(&ra, &rb, &pairs, sys)?;
        if joined.len() > max_entries {
            return Err(format!("contraction tensor exceeded limit {max_entries}"));
        }
        if joined.is_empty() {
            return Ok(Exact::from(0));
        }
        let mut new_legs = Vec::with_capacity(joined.num_legs());
        for (i, &leg) in legs_a.iter().enumerate() {
            if !used_a[i] {
                new_legs.push(leg);
            }
        }
        for (i, &leg) in legs_b.iter().enumerate() {
            if !used_b[i] {
                new_legs.push(leg);
            }
        }
        tensors.push((joined, new_legs));
    }

    Ok(total_count)
}

/// Simulate greedy min-leg tensor contraction plans (trying deterministic tie-breaks) and return
/// the step sequence `(id_a, id_b)` with the smallest `(max_out_legs, sum_of_squared_out_legs)`.
fn find_contraction_plan(tensors: &[(Relation, Vec<(usize, bool)>)]) -> Option<Vec<(usize, usize)>> {
    let n = tensors.len();
    if n <= 1 || n > 128 {
        return None;
    }
    let init_legs: Vec<Vec<usize>> = tensors
        .iter()
        .map(|(_, legs)| legs.iter().map(|&(e, _)| e).collect())
        .collect();

    // Deterministic xorshift64 helper for tie-breaking across independent restarts.
    let mut rng_state = 0x9E37_79B9_7F4A_7C15u64;
    let mut next_u64 = || {
        let mut x = rng_state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        rng_state = x;
        x
    };

    let simulate = |first: Option<(usize, usize)>, seed_prio: &[u64]| -> Option<((usize, u64), Vec<(usize, usize)>)> {
        let mut legs: Vec<Option<Vec<usize>>> = init_legs.iter().cloned().map(Some).collect();
        let mut steps = Vec::with_capacity(n);
        let mut max_out = 0usize;
        let mut sum_sq = 0u64;
        let mut forced = first;

        loop {
            for item in &mut legs {
                if item.as_ref().is_some_and(|v| v.is_empty()) {
                    *item = None;
                }
            }
            let (a, b) = if let Some(pair) = forced.take() {
                pair
            } else {
                let mut best: Option<((usize, usize, u64), usize, usize)> = None;
                for i in 0..n {
                    let Some(ref li) = legs[i] else { continue };
                    for j in (i + 1)..n {
                        let Some(ref lj) = legs[j] else { continue };
                        let shared = li.iter().filter(|e| lj.contains(e)).count();
                        if shared == 0 {
                            continue;
                        }
                        let out_l = li.len() + lj.len() - 2 * shared;
                        let prio = seed_prio[i].wrapping_add(seed_prio[j]);
                        let key = (out_l, usize::MAX - shared, prio);
                        if best.as_ref().is_none_or(|cur| key < cur.0) {
                            best = Some((key, i, j));
                        }
                    }
                }
                let Some((_, i, j)) = best else {
                    break;
                };
                (i, j)
            };

            let li = legs[a].take()?;
            let lj = legs[b].take()?;
            let mut merged = Vec::with_capacity(li.len() + lj.len());
            for &e in &li {
                if !lj.contains(&e) {
                    merged.push(e);
                }
            }
            for &e in &lj {
                if !li.contains(&e) {
                    merged.push(e);
                }
            }
            let out_l = merged.len();
            max_out = max_out.max(out_l);
            sum_sq = sum_sq.saturating_add((out_l as u64).saturating_pow(2));
            steps.push((a, b));
            if !merged.is_empty() {
                legs[a] = Some(merged);
            }
        }
        Some(((max_out, sum_sq), steps))
    };

    let mut best: Option<((usize, u64), Vec<(usize, usize)>)> = None;
    let zero_prio = vec![0u64; n];
    // Try pure deterministic greedy first, then one seed per initial adjacent pair.
    if let Some(res) = simulate(None, &zero_prio) {
        best = Some(res);
    }
    let mut prio = vec![0u64; n];
    // Collect a few initial adjacent pairs for seeding.
    let mut adj_pairs = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            if init_legs[i].iter().any(|e| init_legs[j].contains(e)) {
                adj_pairs.push((i, j));
            }
        }
    }
    for &pair in adj_pairs.iter().take(64) {
        if best.as_ref().is_some_and(|b| b.0 .0 <= 6) {
            break;
        }
        if let Some(res) = simulate(Some(pair), &zero_prio) {
            if best.as_ref().is_none_or(|cur| res.0 < cur.0) {
                best = Some(res);
            }
        }
    }
    // If still above width 6, run deterministic tie-broken restarts to find a low-width plan.
    let trials = 64usize;
    for _ in 0..trials {
        if best.as_ref().is_some_and(|b| b.0 .0 <= 6) {
            break;
        }
        for p in &mut prio {
            *p = next_u64();
        }
        if let Some(res) = simulate(None, &prio) {
            if best.as_ref().is_none_or(|cur| res.0 < cur.0) {
                best = Some(res);
            }
        }
    }
    best.map(|(_, steps)| steps)
}

fn can_pack_frontier(m: &Multipole, slots: &[[SlotInfo; 3]], order: &[usize]) -> bool {
    max_frontier_width(m, slots, order) <= 32
}

/// Internal accumulator value supporting fast support-only and exact counts.
enum StepValue {
    Support,
    Count(Exact),
}

impl StepValue {
    #[inline]
    fn one(with_counts: bool) -> Self {
        if with_counts {
            StepValue::Count(Exact::from(1))
        } else {
            StepValue::Support
        }
    }

    #[inline]
    fn add_assign(&mut self, other: &Self) {
        if let (StepValue::Count(a), StepValue::Count(b)) = (self, other) {
            *a = a.plus(b);
        }
    }

    #[inline]
    fn cloned(&self) -> Self {
        match self {
            StepValue::Support => StepValue::Support,
            StepValue::Count(x) => StepValue::Count(x.clone()),
        }
    }
}

/// Plan for adding one vertex `v` to the current frontier.
struct VertexPlan {
    v: usize,
    /// For each of the 3 slots: `Some((frontier_pos, is_a_at_frontier))` if already in frontier.
    closed_pos: [Option<usize>; 3],
    /// Pairs of slots forming a self-loop `(s1, s2)` on `v` (where `s1 < s2`).
    self_loop: Option<(usize, usize)>,
    /// Slots whose other end is not yet placed (or is a leg), to append to frontier.
    opened_slots: Vec<(usize, FrontierItem)>,
    remove_mask: u32,
    removed_positions: Vec<usize>,
    old_len: usize,
    new_frontier: Vec<FrontierItem>,
}

fn plan_vertex_step(v: usize, slots: &[SlotInfo; 3], frontier: &[FrontierItem]) -> VertexPlan {
    let mut closed_pos = [None; 3];
    let mut self_loop = None;
    let mut opened_slots = Vec::new();
    let mut remove_mask = 0u32;
    let mut removed_positions = Vec::new();

    // Check for self-loop (a cubic vertex can have at most one self-loop).
    let mut loop_pair = Vec::new();
    for s in 0..3 {
        if matches!(slots[s].other, Endpoint::Vertex(w) if w == v) {
            loop_pair.push(s);
        }
    }
    if loop_pair.len() == 2 {
        self_loop = Some((loop_pair[0], loop_pair[1]));
    }

    for s in 0..3 {
        let sl = slots[s];
        if matches!(sl.other, Endpoint::Vertex(w) if w == v) {
            continue;
        }
        if let Endpoint::Leg(l) = sl.other {
            opened_slots.push((s, FrontierItem::Leg(l)));
            continue;
        }
        if let Some(pos) = frontier.iter().position(|it| *it == FrontierItem::Internal(sl.edge_id)) {
            closed_pos[s] = Some(pos);
            remove_mask |= 1u32 << pos;
            removed_positions.push(pos);
        } else {
            opened_slots.push((s, FrontierItem::Internal(sl.edge_id)));
        }
    }

    let mut new_frontier = Vec::with_capacity(frontier.len() - removed_positions.len() + opened_slots.len());
    for (pos, &it) in frontier.iter().enumerate() {
        if !removed_positions.contains(&pos) {
            new_frontier.push(it);
        }
    }
    for &(_, it) in &opened_slots {
        new_frontier.push(it);
    }

    VertexPlan {
        v,
        closed_pos,
        self_loop,
        opened_slots,
        remove_mask,
        removed_positions,
        old_len: frontier.len(),
        new_frontier,
    }
}

fn run_dp_packed(
    m: &Multipole,
    slots: &[[SlotInfo; 3]],
    order: &[usize],
    tt: &TripleTable,
    with_counts: bool,
    max_entries: usize,
) -> Result<(Vec<FrontierItem>, Vec<(Vec<u8>, Exact)>), String> {
    let _ = m;
    let mut frontier: Vec<FrontierItem> = Vec::new();
    let mut table: FastMap<u128, StepValue> = HashMap::default();
    table.insert(0u128, StepValue::one(with_counts));
    let mut completions = Vec::with_capacity(tt.all.len());

    for &v in order {
        let plan = plan_vertex_step(v, &slots[v], &frontier);
        let kept_len = plan.old_len - plan.removed_positions.len();
        let mut next: FastMap<u128, StepValue> = HashMap::default();

        for (state, val) in table {
            let mut fixed = [None; 3];
            for s in 0..3 {
                if let Some(pos) = plan.closed_pos[s] {
                    // Edge connects the previously placed endpoint (in frontier) to slot s at v.
                    fixed[s] = Some(tt.duals[pack_get(state, pos) as usize]);
                }
            }
            tt.complete(fixed, &mut completions);
            if completions.is_empty() {
                continue;
            }
            let base = pack_remove_positions(state, plan.old_len, plan.remove_mask);
            for &triple in &completions {
                if let Some((s1, s2)) = plan.self_loop {
                    if triple[s2] != tt.duals[triple[s1] as usize] {
                        continue;
                    }
                }
                let mut nstate = base;
                for (i, &(s, _)) in plan.opened_slots.iter().enumerate() {
                    nstate = pack_push(nstate, kept_len + i, triple[s]);
                }
                match next.get_mut(&nstate) {
                    Some(existing) => existing.add_assign(&val),
                    None => {
                        if next.len() >= max_entries {
                            return Err(format!(
                                "DP frontier table exceeded limit {max_entries} at vertex {}",
                                plan.v
                            ));
                        }
                        next.insert(nstate, val.cloned());
                    }
                }
            }
        }
        frontier = plan.new_frontier;
        table = next;
        if table.is_empty() {
            return Ok((frontier, Vec::new()));
        }
    }

    let mut out = Vec::with_capacity(table.len());
    let flen = frontier.len();
    for (state, val) in table {
        let mut v = vec![0u8; flen];
        for (i, slot) in v.iter_mut().enumerate() {
            *slot = pack_get(state, i);
        }
        let c = match val {
            StepValue::Support => Exact::from(1),
            StepValue::Count(x) => x,
        };
        out.push((v, c));
    }
    Ok((frontier, out))
}

fn run_dp_vec(
    m: &Multipole,
    slots: &[[SlotInfo; 3]],
    order: &[usize],
    tt: &TripleTable,
    with_counts: bool,
    max_entries: usize,
) -> Result<(Vec<FrontierItem>, Vec<(Vec<u8>, Exact)>), String> {
    let _ = m;
    let mut frontier: Vec<FrontierItem> = Vec::new();
    let mut table: FastMap<Vec<u8>, StepValue> = HashMap::default();
    table.insert(Vec::new(), StepValue::one(with_counts));
    let mut completions = Vec::with_capacity(tt.all.len());

    for &v in order {
        let plan = plan_vertex_step(v, &slots[v], &frontier);
        let mut next: FastMap<Vec<u8>, StepValue> = HashMap::default();

        for (state, val) in table {
            let mut fixed = [None; 3];
            for s in 0..3 {
                if let Some(pos) = plan.closed_pos[s] {
                    fixed[s] = Some(tt.duals[state[pos] as usize]);
                }
            }
            tt.complete(fixed, &mut completions);
            if completions.is_empty() {
                continue;
            }
            let mut base = Vec::with_capacity(plan.new_frontier.len());
            for (pos, &b) in state.iter().enumerate() {
                if !plan.removed_positions.contains(&pos) {
                    base.push(b);
                }
            }
            for &triple in &completions {
                if let Some((s1, s2)) = plan.self_loop {
                    if triple[s2] != tt.duals[triple[s1] as usize] {
                        continue;
                    }
                }
                let mut nstate = base.clone();
                for &(s, _) in &plan.opened_slots {
                    nstate.push(triple[s]);
                }
                match next.get_mut(&nstate) {
                    Some(existing) => existing.add_assign(&val),
                    None => {
                        if next.len() >= max_entries {
                            return Err(format!(
                                "DP frontier table exceeded limit {max_entries} at vertex {}",
                                plan.v
                            ));
                        }
                        next.insert(nstate, val.cloned());
                    }
                }
            }
        }
        frontier = plan.new_frontier;
        table = next;
        if table.is_empty() {
            return Ok((frontier, Vec::new()));
        }
    }

    let mut out = Vec::with_capacity(table.len());
    for (state, val) in table {
        let c = match val {
            StepValue::Support => Exact::from(1),
            StepValue::Count(x) => x,
        };
        out.push((state, c));
    }
    Ok((frontier, out))
}

/// Join two relations along one or more leg pairs `(leg_in_a, leg_in_b)`.
///
/// Tuples are matched when `label_b == sys.dual(label_a)` for every pair in `pairs`, then the
/// glued legs are projected away. Remaining legs are those of `a` in ascending order followed by
/// those of `b` in ascending order. Counts are multiplied and summed over glued labels when both
/// inputs carry counts; otherwise the result is support-only.
pub fn join<S: LabelSystem>(
    a: &Relation,
    b: &Relation,
    pairs: &[(usize, usize)],
    sys: &S,
) -> Result<Relation, String> {
    if a.system_name != sys.name() || b.system_name != sys.name() {
        return Err(format!(
            "relation systems ({}, {}) do not match {}",
            a.system_name,
            b.system_name,
            sys.name()
        ));
    }
    let l = sys.num_labels();
    if a.num_labels != l || b.num_labels != l {
        return Err("relation label counts do not match system".to_string());
    }
    let mut used_a = vec![false; a.num_legs];
    let mut used_b = vec![false; b.num_legs];
    for &(la, lb) in pairs {
        if la >= a.num_legs {
            return Err(format!("left leg {la} out of range 0..{}", a.num_legs));
        }
        if lb >= b.num_legs {
            return Err(format!("right leg {lb} out of range 0..{}", b.num_legs));
        }
        if used_a[la] {
            return Err(format!("left leg {la} glued more than once"));
        }
        if used_b[lb] {
            return Err(format!("right leg {lb} glued more than once"));
        }
        used_a[la] = true;
        used_b[lb] = true;
    }

    let rem_a: Vec<usize> = (0..a.num_legs).filter(|&i| !used_a[i]).collect();
    let rem_b: Vec<usize> = (0..b.num_legs).filter(|&i| !used_b[i]).collect();
    let out_legs = rem_a.len() + rem_b.len();
    let with_counts = a.counts.is_some() && b.counts.is_some();

    if a.is_empty() || b.is_empty() {
        return Ok(Relation::empty(sys.name(), out_legs, l));
    }
    if total_tuple_space(out_legs, l).is_none() {
        return Err(format!("joined tuple space {}^{} overflows u64", l, out_legs));
    }

    let duals: Vec<u8> = (0..l as u8).map(|x| sys.dual(x)).collect();
    // Bucket right-hand tuples by their glued-leg key.
    let mut right_buckets: FastMap<u64, Vec<(u64, Option<Exact>)>> = HashMap::default();
    let mut buf_b = vec![0u8; b.num_legs];
    let mut key_buf = vec![0u8; pairs.len()];
    let mut proj_b = vec![0u8; rem_b.len()];
    for (pos, &idx) in b.indices.iter().enumerate() {
        decode_tuple(idx, b.num_legs, l, &mut buf_b);
        for (ki, &(_, lb)) in pairs.iter().enumerate() {
            key_buf[ki] = buf_b[lb];
        }
        let key = encode_tuple(&key_buf, l)?;
        for (pi, &lb) in rem_b.iter().enumerate() {
            proj_b[pi] = buf_b[lb];
        }
        let pb = encode_tuple(&proj_b, l)?;
        let c = if with_counts {
            Some(b.counts.as_ref().unwrap()[pos].clone())
        } else {
            None
        };
        right_buckets.entry(key).or_default().push((pb, c));
    }

    let mut shift_b = 1u64;
    for _ in 0..rem_a.len() {
        shift_b = shift_b
            .checked_mul(l as u64)
            .ok_or_else(|| "joined index stride overflows u64".to_string())?;
    }

    let mut out_map: FastMap<u64, Option<Exact>> = HashMap::default();
    let mut buf_a = vec![0u8; a.num_legs];
    let mut proj_a = vec![0u8; rem_a.len()];
    for (pos, &idx) in a.indices.iter().enumerate() {
        decode_tuple(idx, a.num_legs, l, &mut buf_a);
        for (ki, &(la, _)) in pairs.iter().enumerate() {
            key_buf[ki] = duals[buf_a[la] as usize];
        }
        let key = encode_tuple(&key_buf, l)?;
        let Some(bucket) = right_buckets.get(&key) else {
            continue;
        };
        for (pi, &la) in rem_a.iter().enumerate() {
            proj_a[pi] = buf_a[la];
        }
        let pa = encode_tuple(&proj_a, l)?;
        let ca = if with_counts {
            Some(&a.counts.as_ref().unwrap()[pos])
        } else {
            None
        };
        for (pb, cb) in bucket {
            let out_idx = pa + pb * shift_b;
            match out_map.get_mut(&out_idx) {
                Some(entry) => {
                    if let (Some(acc), Some(ca), Some(cb)) = (entry.as_mut(), ca, cb.as_ref()) {
                        *acc = acc.plus(&ca.times(cb));
                    }
                }
                None => {
                    if out_map.len() >= DEFAULT_MAX_ENTRIES {
                        return Err(format!("joined relation exceeded limit {DEFAULT_MAX_ENTRIES}"));
                    }
                    let val = if let (Some(ca), Some(cb)) = (ca, cb.as_ref()) {
                        Some(ca.times(cb))
                    } else {
                        None
                    };
                    out_map.insert(out_idx, val);
                }
            }
        }
    }

    let mut entries: Vec<(u64, Option<Exact>)> = out_map.into_iter().collect();
    entries.sort_unstable_by_key(|e| e.0);
    let indices = entries.iter().map(|e| e.0).collect();
    let counts = if with_counts {
        Some(entries.into_iter().map(|e| e.1.unwrap()).collect())
    } else {
        None
    };
    Ok(Relation { system_name: sys.name(), num_legs: out_legs, num_labels: l, indices, counts })
}

/// Self-glue one or more leg pairs within a single relation.
///
/// Keeps tuples where `label_b == sys.dual(label_a)` for every `(a, b)` in `pairs`, projects
/// those legs away, and preserves remaining legs in ascending order.
pub fn self_glue<S: LabelSystem>(r: &Relation, pairs: &[(usize, usize)], sys: &S) -> Result<Relation, String> {
    if r.system_name != sys.name() || r.num_labels != sys.num_labels() {
        return Err(format!("relation system {} does not match {}", r.system_name, sys.name()));
    }
    let mut used = vec![false; r.num_legs];
    for &(a, b) in pairs {
        if a >= r.num_legs || b >= r.num_legs {
            return Err(format!("leg pair ({a}, {b}) out of range 0..{}", r.num_legs));
        }
        if a == b {
            return Err(format!("cannot self-glue leg {a} to itself"));
        }
        if used[a] || used[b] {
            return Err(format!("leg in pair ({a}, {b}) glued more than once"));
        }
        used[a] = true;
        used[b] = true;
    }
    let rem: Vec<usize> = (0..r.num_legs).filter(|&i| !used[i]).collect();
    let l = sys.num_labels();
    let with_counts = r.counts.is_some();
    let duals: Vec<u8> = (0..l as u8).map(|x| sys.dual(x)).collect();

    let mut out_map: FastMap<u64, Option<Exact>> = HashMap::default();
    let mut buf = vec![0u8; r.num_legs];
    let mut proj = vec![0u8; rem.len()];
    for (pos, &idx) in r.indices.iter().enumerate() {
        decode_tuple(idx, r.num_legs, l, &mut buf);
        if pairs.iter().any(|&(a, b)| buf[b] != duals[buf[a] as usize]) {
            continue;
        }
        for (pi, &leg) in rem.iter().enumerate() {
            proj[pi] = buf[leg];
        }
        let nidx = encode_tuple(&proj, l)?;
        match out_map.get_mut(&nidx) {
            Some(entry) => {
                if let (Some(acc), Some(cs)) = (entry.as_mut(), r.counts.as_ref()) {
                    *acc = acc.plus(&cs[pos]);
                }
            }
            None => {
                let val = r.counts.as_ref().map(|cs| cs[pos].clone());
                out_map.insert(nidx, val);
            }
        }
    }

    let mut entries: Vec<(u64, Option<Exact>)> = out_map.into_iter().collect();
    entries.sort_unstable_by_key(|e| e.0);
    let indices = entries.iter().map(|e| e.0).collect();
    let counts = if with_counts {
        Some(entries.into_iter().map(|e| e.1.unwrap()).collect())
    } else {
        None
    };
    Ok(Relation { system_name: sys.name(), num_legs: rem.len(), num_labels: l, indices, counts })
}

/// Permute the legs of a relation using the gather convention: `new_tuple[i] = old_tuple[perm[i]]`.
pub fn permute_legs(r: &Relation, perm: &[usize]) -> Result<Relation, String> {
    check_leg_perm(r.num_legs, perm)?;
    let mut entries: Vec<(u64, Option<Exact>)> = Vec::with_capacity(r.indices.len());
    let mut old_buf = vec![0u8; r.num_legs];
    let mut new_buf = vec![0u8; r.num_legs];
    for (pos, &idx) in r.indices.iter().enumerate() {
        decode_tuple(idx, r.num_legs, r.num_labels, &mut old_buf);
        for (i, &src) in perm.iter().enumerate() {
            new_buf[i] = old_buf[src];
        }
        let nidx = encode_tuple(&new_buf, r.num_labels)?;
        entries.push((nidx, r.counts.as_ref().map(|c| c[pos].clone())));
    }
    entries.sort_unstable_by_key(|e| e.0);
    let indices = entries.iter().map(|e| e.0).collect();
    let counts = r
        .counts
        .as_ref()
        .map(|_| entries.into_iter().map(|e| e.1.unwrap()).collect());
    Ok(Relation {
        system_name: r.system_name,
        num_legs: r.num_legs,
        num_labels: r.num_labels,
        indices,
        counts,
    })
}

/// Extract the exact count of a closed (0-leg) relation.
/// Returns `0` for an empty relation and `1` for a non-empty support-only relation.
pub fn close(r: &Relation) -> Result<Exact, String> {
    if r.num_legs != 0 {
        return Err(format!("expected 0-leg closed relation, got {} legs", r.num_legs));
    }
    if r.is_empty() {
        return Ok(Exact::from(0));
    }
    Ok(match r.counts.as_ref() {
        Some(c) => c[0].clone(),
        None => Exact::from(1),
    })
}

/// Count valid labellings of a closed cubic multipole directly.
pub fn close_multipole<S: LabelSystem>(m: &Multipole, sys: &S) -> Result<Exact, String> {
    if m.num_legs != 0 {
        return Err(format!("expected closed graph (0 legs), got {} legs", m.num_legs));
    }
    let rel = relation(m, sys, true)?;
    close(&rel)
}

/// Find an explicit edge labelling of `m` (one label per edge in `m.edges()` order) matching
/// `target` on the boundary legs (or any valid labelling when `target` is `None`).
///
/// For systems where `dual(x) != x`, the stored label on edge `e` is the label at endpoint `e.a`,
/// and endpoint `e.b` carries `sys.dual(label)`.
pub fn witness<S: LabelSystem>(
    m: &Multipole,
    sys: &S,
    target: Option<&[u8]>,
) -> Result<Option<Vec<u8>>, String> {
    witness_with_limit(m, sys, target, DEFAULT_MAX_ENTRIES)
}

/// [`witness`] with an explicit DP table limit.
pub fn witness_with_limit<S: LabelSystem>(
    m: &Multipole,
    sys: &S,
    target: Option<&[u8]>,
    max_entries: usize,
) -> Result<Option<Vec<u8>>, String> {
    m.validate()?;
    let l = sys.num_labels();
    if let Some(t) = target {
        if t.len() != m.num_legs {
            return Err(format!("target length {} does not match leg count {}", t.len(), m.num_legs));
        }
        if t.iter().any(|&x| usize::from(x) >= l) {
            return Err(format!("target contains label out of range 0..{l}"));
        }
        if !sys.is_parity_admissible(t, m.num_vertices) {
            return Ok(None);
        }
    }
    if l == 0 {
        return Ok(None);
    }

    let tt = TripleTable::build(sys);
    // Check straight edges immediately against target (if provided).
    let mut straight_edges: Vec<(usize, usize, usize)> = Vec::new();
    for (ei, e) in m.edges.iter().enumerate() {
        if let (Endpoint::Leg(a), Endpoint::Leg(b)) = (e.a, e.b) {
            if let Some(t) = target {
                if t[b] != tt.duals[t[a] as usize] {
                    return Ok(None);
                }
            }
            straight_edges.push((ei, a, b));
        }
    }

    if sys.num_indices() > 0 {
        let all_mask = (1u32 << sys.num_indices()) - 1;
        if sys.label_from_mask(all_mask).is_none() && m.has_forced_bridge() {
            return Ok(None);
        }
    }

    let slots = build_vertex_slots(m);
    let order = good_vertex_order(m, &slots);

    // Forward DP recording one predecessor per reachable state at each vertex step.
    let mut frontier: Vec<FrontierItem> = Vec::new();
    let mut states: FastMap<Vec<u8>, ()> = HashMap::default();
    states.insert(Vec::new(), ());
    let mut history: Vec<(VertexPlan, FastMap<Vec<u8>, (Vec<u8>, [u8; 3])>)> =
        Vec::with_capacity(order.len());
    let mut completions = Vec::with_capacity(tt.all.len());

    for &v in &order {
        let plan = plan_vertex_step(v, &slots[v], &frontier);
        let mut next: FastMap<Vec<u8>, (Vec<u8>, [u8; 3])> = HashMap::default();

        for (state, ()) in states {
            let mut fixed = [None; 3];
            for s in 0..3 {
                if let Some(pos) = plan.closed_pos[s] {
                    fixed[s] = Some(tt.duals[state[pos] as usize]);
                } else if let (Some(t), Endpoint::Leg(leg)) = (target, slots[v][s].other) {
                    fixed[s] = Some(t[leg]);
                }
            }
            tt.complete(fixed, &mut completions);
            if completions.is_empty() {
                continue;
            }
            let mut base = Vec::with_capacity(plan.new_frontier.len());
            for (pos, &b) in state.iter().enumerate() {
                if !plan.removed_positions.contains(&pos) {
                    base.push(b);
                }
            }
            for &triple in &completions {
                if let Some((s1, s2)) = plan.self_loop {
                    if triple[s2] != tt.duals[triple[s1] as usize] {
                        continue;
                    }
                }
                let mut nstate = base.clone();
                for &(s, _) in &plan.opened_slots {
                    nstate.push(triple[s]);
                }
                if !next.contains_key(&nstate) {
                    if next.len() >= max_entries {
                        return Err(format!(
                            "witness DP table exceeded limit {max_entries} at vertex {}",
                            plan.v
                        ));
                    }
                    next.insert(nstate, (state.clone(), triple));
                }
            }
        }
        let next_keys: FastMap<Vec<u8>, ()> = next.keys().map(|k| (k.clone(), ())).collect();
        frontier = plan.new_frontier.clone();
        history.push((plan, next));
        states = next_keys;
        if states.is_empty() {
            return Ok(None);
        }
    }

    // Pick a matching final state.
    let mut cur_state = match target {
        Some(t) => {
            let expected: Vec<u8> = frontier
                .iter()
                .map(|it| match *it {
                    FrontierItem::Leg(leg) => t[leg],
                    FrontierItem::Internal(_) => unreachable!(),
                })
                .collect();
            if !states.contains_key(&expected) {
                return Ok(None);
            }
            expected
        }
        None => states.into_keys().next().unwrap(),
    };

    // Reconstruct edge labels by walking backward through vertex steps.
    let mut labelling = vec![0u8; m.edges.len()];
    for (plan, back) in history.into_iter().rev() {
        let (prev_state, triple) = back.get(&cur_state).expect("reachable state has predecessor");
        for (s, &sl) in slots[plan.v].iter().enumerate() {
            // triple[s] is the label at vertex plan.v; edge stores the label at endpoint `a`.
            let edge_label = if sl.is_a { triple[s] } else { tt.duals[triple[s] as usize] };
            labelling[sl.edge_id] = edge_label;
        }
        cur_state = prev_state.clone();
    }
    for (ei, a, b) in straight_edges {
        let val = target.map_or(0, |t| t[a]);
        labelling[ei] = val;
        if let Some(t) = target {
            debug_assert_eq!(t[b], tt.duals[val as usize]);
        }
    }

    verify_witness(m, sys, &labelling, target)?;
    Ok(Some(labelling))
}

/// Independently verify that `labelling` satisfies every vertex triple, edge duality, and
/// optional boundary `target` on `m`.
pub fn verify_witness<S: LabelSystem>(
    m: &Multipole,
    sys: &S,
    labelling: &[u8],
    target: Option<&[u8]>,
) -> Result<(), String> {
    m.validate()?;
    if labelling.len() != m.edges.len() {
        return Err(format!(
            "labelling length {} does not match edge count {}",
            labelling.len(),
            m.edges.len()
        ));
    }
    let l = sys.num_labels();
    if let Some((ei, &x)) = labelling.iter().enumerate().find(|&(_, &x)| usize::from(x) >= l) {
        return Err(format!("edge {ei} has out-of-range label {x} (num_labels={l})"));
    }
    let mut inc: Vec<Vec<u8>> = vec![Vec::with_capacity(3); m.num_vertices];
    for (ei, e) in m.edges.iter().enumerate() {
        let la = labelling[ei];
        let lb = sys.dual(la);
        match e.a {
            Endpoint::Vertex(u) => inc[u].push(la),
            Endpoint::Leg(leg) => {
                if let Some(t) = target {
                    if t[leg] != la {
                        return Err(format!("leg {leg} has label {la}, expected {}", t[leg]));
                    }
                }
            }
        }
        match e.b {
            Endpoint::Vertex(v) => inc[v].push(lb),
            Endpoint::Leg(leg) => {
                if let Some(t) = target {
                    if t[leg] != lb {
                        return Err(format!("leg {leg} has label {lb}, expected {}", t[leg]));
                    }
                }
            }
        }
    }
    for (v, tri) in inc.iter().enumerate() {
        if tri.len() != 3 || !sys.is_valid_triple(tri[0], tri[1], tri[2]) {
            return Err(format!("vertex {v} has invalid incident triple {tri:?}"));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const PETERSEN_G6: &str = "IheA@GUAo";
    const FLOWER_J5_G6: &str = "Ss@HOo?@GD?K???C_@O?K??@?@G_@P??o";
    const W34_G6: &str = "agAQpW?_GP???@?C_@????@G?Ao?Ao????C@??CO??????@???H???C????????Q???@W???Ao????@???OCO???a?G?O?_";

    fn k4() -> Multipole {
        Multipole::from_edges(4, &[(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]).unwrap()
    }

    fn k33() -> Multipole {
        let mut edges = Vec::new();
        for u in 0..3 {
            for v in 3..6 {
                edges.push((u, v));
            }
        }
        Multipole::from_edges(6, &edges).unwrap()
    }

    /// Standard Flower snark `J_k` (`k >= 3` odd, `4k` vertices).
    fn flower_snark(k: usize) -> Multipole {
        assert!(k >= 3 && k % 2 == 1);
        let c = |i: usize| i;
        let a = |i: usize| k + i;
        let b = |i: usize| 2 * k + i;
        let d = |i: usize| 3 * k + i;
        let mut edges = Vec::new();
        for i in 0..k {
            edges.push((c(i), a(i)));
            edges.push((c(i), b(i)));
            edges.push((c(i), d(i)));
            edges.push((a(i), a((i + 1) % k)));
            if i + 1 < k {
                edges.push((b(i), b(i + 1)));
                edges.push((d(i), d(i + 1)));
            } else {
                edges.push((b(i), d(0)));
                edges.push((d(i), b(0)));
            }
        }
        Multipole::from_edges(4 * k, &edges).unwrap()
    }

    /// Heawood graph (14 vertices, 21 edges, bipartite cubic girth 6).
    fn heawood() -> Multipole {
        let mut edges = Vec::new();
        for i in 0..7 {
            let e = 2 * i;
            edges.push((e, (e + 1) % 14));
            edges.push((e, (e + 13) % 14));
            edges.push((e, (e + 5) % 14));
        }
        Multipole::from_edges(14, &edges).unwrap()
    }

    /// Remove a 3-vertex path `u-v-w` from a closed cubic graph, returning the 5-pole with legs
    /// ordered `[u0, u1, v0, w0, w1]` (where `u0,u1` were incident to `u`, `v0` to `v`, `w0,w1` to `w`).
    fn remove_p3_ordered(m: &Multipole, u: usize, v: usize, w: usize) -> Multipole {
        let is_del = |x: usize| x == u || x == v || x == w;
        let mut new_id = vec![usize::MAX; m.num_vertices];
        let mut kept = 0usize;
        for x in 0..m.num_vertices {
            if !is_del(x) {
                new_id[x] = kept;
                kept += 1;
            }
        }
        let mut u_legs = Vec::new();
        let mut v_legs = Vec::new();
        let mut w_legs = Vec::new();
        let mut edges = Vec::new();
        for e in &m.edges {
            if let (Endpoint::Vertex(x), Endpoint::Vertex(y)) = (e.a, e.b) {
                match (is_del(x), is_del(y)) {
                    (true, true) => {}
                    (false, false) => edges.push(Edge::internal(new_id[x], new_id[y])),
                    (false, true) => {
                        let slot = if y == u { &mut u_legs } else if y == v { &mut v_legs } else { &mut w_legs };
                        slot.push(new_id[x]);
                    }
                    (true, false) => {
                        let slot = if x == u { &mut u_legs } else if x == v { &mut v_legs } else { &mut w_legs };
                        slot.push(new_id[y]);
                    }
                }
            }
        }
        assert_eq!(u_legs.len(), 2);
        assert_eq!(v_legs.len(), 1);
        assert_eq!(w_legs.len(), 2);
        let all_legs = [u_legs[0], u_legs[1], v_legs[0], w_legs[0], w_legs[1]];
        for (li, &vx) in all_legs.iter().enumerate() {
            edges.push(Edge::dangling(vx, li));
        }
        Multipole::new(kept, 5, edges).unwrap()
    }

    /// Remove an adjacent pair `(p, q)` from a closed cubic graph, returning the 4-pole with legs
    /// ordered `[p0, p1, q0, q1]`.
    fn remove_adj_pair_ordered(m: &Multipole, p: usize, q: usize) -> Multipole {
        let is_del = |x: usize| x == p || x == q;
        let mut new_id = vec![usize::MAX; m.num_vertices];
        let mut kept = 0usize;
        for x in 0..m.num_vertices {
            if !is_del(x) {
                new_id[x] = kept;
                kept += 1;
            }
        }
        let mut p_legs = Vec::new();
        let mut q_legs = Vec::new();
        let mut edges = Vec::new();
        for e in &m.edges {
            if let (Endpoint::Vertex(x), Endpoint::Vertex(y)) = (e.a, e.b) {
                match (is_del(x), is_del(y)) {
                    (true, true) => {}
                    (false, false) => edges.push(Edge::internal(new_id[x], new_id[y])),
                    (false, true) => {
                        if y == p { p_legs.push(new_id[x]); } else { q_legs.push(new_id[x]); }
                    }
                    (true, false) => {
                        if x == p { p_legs.push(new_id[y]); } else { q_legs.push(new_id[y]); }
                    }
                }
            }
        }
        assert_eq!(p_legs.len(), 2);
        assert_eq!(q_legs.len(), 2);
        for (li, &vx) in [p_legs[0], p_legs[1], q_legs[0], q_legs[1]].iter().enumerate() {
            edges.push(Edge::dangling(vx, li));
        }
        Multipole::new(kept, 4, edges).unwrap()
    }

    /// Build the ring graph from 3 copies of `pet_4pole` (4 legs: `[p0,p1,q0,q1]`) and 3 copies
    /// of `b_5pole` (5 legs: `[u0,u1,v0,w0,w1]`), with the 3 middle `v0` legs joined to a center vertex.
    fn build_ring_graph(p: &Multipole, b0: &Multipole, b1: &Multipole, b2: &Multipole) -> Multipole {
        let g0 = p.compose(b0, &[(2, 0), (3, 1)]).unwrap(); // legs: [p0, p1, v0, w0, w1]
        let g1 = p.compose(b1, &[(2, 0), (3, 1)]).unwrap();
        let g2 = p.compose(b2, &[(2, 0), (3, 1)]).unwrap();
        let g01 = g0.compose(&g1, &[(3, 0), (4, 1)]).unwrap(); // legs: [p0_0, p1_0, v0_0, v0_1, w0_1, w1_1]
        let g012 = g01.compose(&g2, &[(4, 0), (5, 1)]).unwrap(); // legs: [p0_0, p1_0, v0_0, v0_1, v0_2, w0_2, w1_2]
        let ring = g012.self_glue(&[(0, 5), (1, 6)]).unwrap(); // legs: [v0_0, v0_1, v0_2]
        ring.compose(&Multipole::single_vertex(), &[(0, 0), (1, 1), (2, 2)]).unwrap()
    }

    #[test]
    fn label_system_counts_and_symmetries() {
        assert_eq!(FourCover.num_labels(), 10);
        assert_eq!(FourCover.valid_triples().len(), 36);
        assert_eq!(FourCover.symmetries().len(), 24);
        assert!(FourCover.contains_index(FourCover.label_from_mask(0b0101).unwrap(), 2));
        assert!(!FourCover.contains_index(FourCover.label_from_mask(0b0101).unwrap(), 1));
        assert_eq!(FourCover.label_size(FourCover.label_from_mask(0b0101).unwrap()), 2);

        assert_eq!(FanRaspaud.num_labels(), 7);
        assert_eq!(FanRaspaud.valid_triples().len(), 24);
        assert_eq!(FanRaspaud.symmetries().len(), 6);
        assert_eq!(FanRaspaud.label_size(FanRaspaud.label_from_mask(0).unwrap()), 0);

        assert_eq!(BergeFulkerson.num_labels(), 15);
        assert_eq!(BergeFulkerson.valid_triples().len(), 90);
        assert_eq!(BergeFulkerson.symmetries().len(), 720);
        assert_eq!(BergeFulkerson.label_size(BergeFulkerson.label_from_mask(0b000011).unwrap()), 2);
    }

    #[test]
    fn gate_a_closed_graphs() {
        let p = Multipole::from_graph6(PETERSEN_G6).unwrap();
        let j5 = Multipole::from_graph6(FLOWER_J5_G6).unwrap();
        let j7 = flower_snark(7);
        let w34 = Multipole::from_graph6(W34_G6).unwrap();

        // K4
        assert_eq!(close_multipole(&k4(), &FourCover).unwrap(), Exact::from(36));
        assert_eq!(close_multipole(&k4(), &FanRaspaud).unwrap(), Exact::from(24));
        assert_eq!(close_multipole(&k4(), &BergeFulkerson).unwrap(), Exact::from(90));

        // K3,3
        assert_eq!(close_multipole(&k33(), &FourCover).unwrap(), Exact::from(216));
        assert_eq!(close_multipole(&k33(), &FanRaspaud).unwrap(), Exact::from(156));
        assert_eq!(close_multipole(&k33(), &BergeFulkerson).unwrap(), Exact::from(900));

        // Petersen
        assert_eq!(close_multipole(&p, &FourCover).unwrap(), Exact::from(0));
        assert_eq!(close_multipole(&p, &FanRaspaud).unwrap(), Exact::from(120));
        assert_eq!(close_multipole(&p, &BergeFulkerson).unwrap(), Exact::from(720));

        // Flower J5
        assert_eq!(close_multipole(&j5, &FourCover).unwrap(), Exact::from(4800));
        assert_eq!(close_multipole(&j5, &FanRaspaud).unwrap(), Exact::from(12060));
        assert_eq!(close_multipole(&j5, &BergeFulkerson).unwrap(), Exact::from(95040));

        // Flower J7 in both (c,a,b,d) and interleaved (a,b,c,d)=4*i+{0,1,2,3} vertex orderings.
        assert_eq!(close_multipole(&j7, &FourCover).unwrap(), Exact::from(231168));
        assert_eq!(close_multipole(&j7, &FanRaspaud).unwrap(), Exact::from(544236));
        assert_eq!(close_multipole(&j7, &BergeFulkerson).unwrap(), Exact::from(9918720));

        let j7_interleaved = {
            let k = 7usize;
            let mut edges = Vec::new();
            for i in 0..k {
                let a = 4 * i;
                let b = 4 * i + 1;
                let c = 4 * i + 2;
                let d = 4 * i + 3;
                let ni = (i + 1) % k;
                let (na, nb, nd) = (4 * ni, 4 * ni + 1, 4 * ni + 3);
                edges.push((c, a));
                edges.push((c, b));
                edges.push((c, d));
                edges.push((a, na));
                if i + 1 < k {
                    edges.push((b, nb));
                    edges.push((d, nd));
                } else {
                    edges.push((b, nd));
                    edges.push((d, nb));
                }
            }
            Multipole::from_edges(4 * k, &edges).unwrap()
        };
        assert_eq!(close_multipole(&j7_interleaved, &BergeFulkerson).unwrap(), Exact::from(9918720));

        // W34
        assert_eq!(close_multipole(&w34, &FourCover).unwrap(), Exact::from(0));
        assert_eq!(close_multipole(&w34, &FanRaspaud).unwrap(), Exact::from(545760));
        assert_eq!(close_multipole(&w34, &BergeFulkerson).unwrap(), Exact::from(5322240));
    }

    #[test]
    fn gate_b_w34_and_order_42_from_pieces() {
        let pet = Multipole::from_graph6(PETERSEN_G6).unwrap();
        let (p_u, p_v) = match pet.edges()[0] {
            Edge { a: Endpoint::Vertex(u), b: Endpoint::Vertex(v) } => (u, v),
            _ => unreachable!(),
        };
        let p_piece = remove_adj_pair_ordered(&pet, p_u, p_v);
        assert_eq!(p_piece.num_vertices(), 8);
        assert_eq!(p_piece.num_legs(), 4);

        let k33_piece = remove_p3_ordered(&k33(), 0, 3, 1);
        assert_eq!(k33_piece.num_vertices(), 3);
        assert_eq!(k33_piece.num_legs(), 5);

        let hw = heawood();
        let hw_piece = remove_p3_ordered(&hw, 0, 1, 2);
        assert_eq!(hw_piece.num_vertices(), 11);
        assert_eq!(hw_piece.num_legs(), 5);

        // Build W34 semantically via Relation join/self_glue.
        // #57 = 0 for W34 via relations
        {
            let rp = relation(&p_piece, &FourCover, true).unwrap();
            let rk = relation(&k33_piece, &FourCover, true).unwrap();
            let g = join(&rp, &rk, &[(2, 0), (3, 1)], &FourCover).unwrap();
            let g01 = join(&g, &g, &[(3, 0), (4, 1)], &FourCover).unwrap();
            let g012 = join(&g01, &g, &[(4, 0), (5, 1)], &FourCover).unwrap();
            let ring = self_glue(&g012, &[(0, 5), (1, 6)], &FourCover).unwrap();
            let center = relation(&Multipole::single_vertex(), &FourCover, true).unwrap();
            let closed = join(&ring, &center, &[(0, 0), (1, 1), (2, 2)], &FourCover).unwrap();
            assert_eq!(close(&closed).unwrap(), Exact::from(0));
        }

        // #99 = 545760 for W34 via relations
        {
            let rp = relation(&p_piece, &FanRaspaud, true).unwrap();
            let rk = relation(&k33_piece, &FanRaspaud, true).unwrap();
            let g = join(&rp, &rk, &[(2, 0), (3, 1)], &FanRaspaud).unwrap();
            let g01 = join(&g, &g, &[(3, 0), (4, 1)], &FanRaspaud).unwrap();
            let g012 = join(&g01, &g, &[(4, 0), (5, 1)], &FanRaspaud).unwrap();
            let ring = self_glue(&g012, &[(0, 5), (1, 6)], &FanRaspaud).unwrap();
            let center = relation(&Multipole::single_vertex(), &FanRaspaud, true).unwrap();
            let closed = join(&ring, &center, &[(0, 0), (1, 1), (2, 2)], &FanRaspaud).unwrap();
            assert_eq!(close(&closed).unwrap(), Exact::from(545760));
        }

        // #98 = 5322240 for W34 via relations
        {
            let rp = relation(&p_piece, &BergeFulkerson, true).unwrap();
            let rk = relation(&k33_piece, &BergeFulkerson, true).unwrap();
            let g = join(&rp, &rk, &[(2, 0), (3, 1)], &BergeFulkerson).unwrap();
            let g01 = join(&g, &g, &[(3, 0), (4, 1)], &BergeFulkerson).unwrap();
            let g012 = join(&g01, &g, &[(4, 0), (5, 1)], &BergeFulkerson).unwrap();
            let ring = self_glue(&g012, &[(0, 5), (1, 6)], &BergeFulkerson).unwrap();
            let center = relation(&Multipole::single_vertex(), &BergeFulkerson, true).unwrap();
            let closed = join(&ring, &center, &[(0, 0), (1, 1), (2, 2)], &BergeFulkerson).unwrap();
            assert_eq!(close(&closed).unwrap(), Exact::from(5322240));
        }

        // Order-42 graph: replace one K3,3-P3 with Heawood-P3.
        let g42 = build_ring_graph(&p_piece, &hw_piece, &k33_piece, &k33_piece);
        assert_eq!(g42.num_vertices(), 42);
        assert_eq!(g42.edges().len(), 63);
        let g42_simple = g42.to_graph::<u128>().unwrap();
        assert_eq!(g42_simple.girth(), Some(5));

        // Verify via piece relations.
        for (sys_id, exp) in [(0, 0i128), (1, 16770432i128)] {
            if sys_id == 0 {
                let rp = relation(&p_piece, &FourCover, true).unwrap();
                let rk = relation(&k33_piece, &FourCover, true).unwrap();
                let rh = relation(&hw_piece, &FourCover, true).unwrap();
                let gh = join(&rp, &rh, &[(2, 0), (3, 1)], &FourCover).unwrap();
                let gk = join(&rp, &rk, &[(2, 0), (3, 1)], &FourCover).unwrap();
                let g01 = join(&gh, &gk, &[(3, 0), (4, 1)], &FourCover).unwrap();
                let g012 = join(&g01, &gk, &[(4, 0), (5, 1)], &FourCover).unwrap();
                let ring = self_glue(&g012, &[(0, 5), (1, 6)], &FourCover).unwrap();
                let center = relation(&Multipole::single_vertex(), &FourCover, true).unwrap();
                let closed = join(&ring, &center, &[(0, 0), (1, 1), (2, 2)], &FourCover).unwrap();
                assert_eq!(close(&closed).unwrap(), Exact::from(exp));
            } else {
                let rp = relation(&p_piece, &FanRaspaud, true).unwrap();
                let rk = relation(&k33_piece, &FanRaspaud, true).unwrap();
                let rh = relation(&hw_piece, &FanRaspaud, true).unwrap();
                let gh = join(&rp, &rh, &[(2, 0), (3, 1)], &FanRaspaud).unwrap();
                let gk = join(&rp, &rk, &[(2, 0), (3, 1)], &FanRaspaud).unwrap();
                let g01 = join(&gh, &gk, &[(3, 0), (4, 1)], &FanRaspaud).unwrap();
                let g012 = join(&g01, &gk, &[(4, 0), (5, 1)], &FanRaspaud).unwrap();
                let ring = self_glue(&g012, &[(0, 5), (1, 6)], &FanRaspaud).unwrap();
                let center = relation(&Multipole::single_vertex(), &FanRaspaud, true).unwrap();
                let closed = join(&ring, &center, &[(0, 0), (1, 1), (2, 2)], &FanRaspaud).unwrap();
                assert_eq!(close(&closed).unwrap(), Exact::from(exp));
            }
        }
    }

    #[test]
    fn gate_c_relation_sizes_and_parity() {
        let pet = Multipole::from_graph6(PETERSEN_G6).unwrap();
        let (p_u, p_v) = match pet.edges()[0] {
            Edge { a: Endpoint::Vertex(u), b: Endpoint::Vertex(v) } => (u, v),
            _ => unreachable!(),
        };
        let p_piece = remove_adj_pair_ordered(&pet, p_u, p_v);
        let k33_piece = remove_p3_ordered(&k33(), 0, 3, 1);
        let c4 = Multipole::cycle(4).unwrap();
        let c5 = Multipole::cycle(5).unwrap();
        let one_pole = Multipole::new(1, 1, vec![Edge::internal(0, 0), Edge::dangling(0, 0)]).unwrap();

        // Petersen - adj pair
        let r = relation(&p_piece, &FourCover, true).unwrap();
        assert_eq!((r.len(), r.total_count().unwrap()), (412, Exact::from(876)));
        assert!(r.is_symmetry_closed(&FourCover));
        let r = relation(&p_piece, &FanRaspaud, true).unwrap();
        assert_eq!((r.len(), r.total_count().unwrap()), (265, Exact::from(696)));
        assert!(r.is_symmetry_closed(&FanRaspaud));
        let r = relation(&p_piece, &BergeFulkerson, true).unwrap();
        assert_eq!((r.len(), r.total_count().unwrap()), (1305, Exact::from(3870)));

        // K3,3 - P3
        let r = relation(&k33_piece, &FourCover, true).unwrap();
        assert_eq!((r.len(), r.total_count().unwrap()), (720, Exact::from(720)));
        let r = relation(&k33_piece, &FanRaspaud, true).unwrap();
        assert_eq!((r.len(), r.total_count().unwrap()), (360, Exact::from(360)));
        let r = relation(&k33_piece, &BergeFulkerson, true).unwrap();
        assert_eq!((r.len(), r.total_count().unwrap()), (3240, Exact::from(3240)));

        // 4-cycle
        assert_eq!(relation(&c4, &FourCover, false).unwrap().len(), 298);
        assert_eq!(relation(&c4, &FanRaspaud, false).unwrap().len(), 139);
        assert_eq!(relation(&c4, &BergeFulkerson, false).unwrap().len(), 795);

        // 5-cycle
        assert_eq!(relation(&c5, &FourCover, false).unwrap().len(), 1500);
        assert_eq!(relation(&c5, &FanRaspaud, false).unwrap().len(), 780);
        assert_eq!(relation(&c5, &BergeFulkerson, false).unwrap().len(), 6570);

        // Parity-admissible counts
        assert_eq!(parity_admissible_indices(&FourCover, 4).unwrap().len(), 640);
        assert_eq!(parity_admissible_indices(&FanRaspaud, 4).unwrap().len(), 301);
        assert_eq!(parity_admissible_indices(&BergeFulkerson, 4).unwrap().len(), 1725);
        assert_eq!(parity_admissible_indices(&FourCover, 5).unwrap().len(), 6240);
        assert_eq!(parity_admissible_indices(&FanRaspaud, 5).unwrap().len(), 2100);
        assert_eq!(parity_admissible_indices(&BergeFulkerson, 5).unwrap().len(), 23220);

        // Any 1-pole has empty relation
        assert!(one_pole.has_forced_bridge());
        assert_eq!(relation(&one_pole, &FourCover, false).unwrap().len(), 0);
        assert_eq!(relation(&one_pole, &FanRaspaud, false).unwrap().len(), 0);
        assert_eq!(relation(&one_pole, &BergeFulkerson, false).unwrap().len(), 0);
    }

    #[test]
    fn gate_d_containments() {
        let digon = Multipole::digon();
        let edge = Multipole::straight_edge();
        let tri = Multipole::triangle();
        let vert = Multipole::single_vertex();
        let c4 = Multipole::cycle(4).unwrap();

        let s01_23 = Multipole::new(0, 4, vec![Edge::straight(0, 1), Edge::straight(2, 3)]).unwrap();
        let s03_12 = Multipole::new(0, 4, vec![Edge::straight(0, 3), Edge::straight(1, 2)]).unwrap();
        let s02_13 = Multipole::new(0, 4, vec![Edge::straight(0, 2), Edge::straight(1, 3)]).unwrap();
        let t01_23 = Multipole::two_vertex_tree();
        let t02_13 = Multipole::two_vertex_tree().permute_legs(&[0, 2, 1, 3]).unwrap();
        let t03_12 = Multipole::two_vertex_tree().permute_legs(&[0, 2, 3, 1]).unwrap();

        macro_rules! check_sys {
            ($sys:expr, $expect_s01:expr, $expect_s03:expr, $expect_s02:expr, $expect_t01:expr, $expect_t02:expr, $expect_t03:expr) => {{
                let sys = $sys;
                let r_edge = relation(&edge, &sys, false).unwrap();
                let r_digon = relation(&digon, &sys, false).unwrap();
                assert!(r_edge.is_subset_of(&r_digon).unwrap());

                let r_vert = relation(&vert, &sys, false).unwrap();
                let r_tri = relation(&tri, &sys, false).unwrap();
                assert!(r_vert.is_subset_of(&r_tri).unwrap());

                let r_c4 = relation(&c4, &sys, false).unwrap();
                let got = (
                    relation(&s01_23, &sys, false).unwrap().is_subset_of(&r_c4).unwrap(),
                    relation(&s03_12, &sys, false).unwrap().is_subset_of(&r_c4).unwrap(),
                    relation(&s02_13, &sys, false).unwrap().is_subset_of(&r_c4).unwrap(),
                    relation(&t01_23, &sys, false).unwrap().is_subset_of(&r_c4).unwrap(),
                    relation(&t02_13, &sys, false).unwrap().is_subset_of(&r_c4).unwrap(),
                    relation(&t03_12, &sys, false).unwrap().is_subset_of(&r_c4).unwrap(),
                );
                assert_eq!(
                    got,
                    ($expect_s01, $expect_s03, $expect_s02, $expect_t01, $expect_t02, $expect_t03),
                    "sys={}",
                    sys.name()
                );
            }};
        }

        check_sys!(FanRaspaud, true, true, false, false, true, false);
        check_sys!(BergeFulkerson, true, true, false, false, true, false);
        check_sys!(FourCover, false, false, false, false, true, false);
    }

    #[test]
    fn witness_and_validation() {
        let pet = Multipole::from_graph6(PETERSEN_G6).unwrap();
        assert!(witness(&pet, &FourCover, None).unwrap().is_none());
        let w99 = witness(&pet, &FanRaspaud, None).unwrap().expect("Petersen has #99 witness");
        verify_witness(&pet, &FanRaspaud, &w99, None).unwrap();
        let w98 = witness(&pet, &BergeFulkerson, None).unwrap().expect("Petersen has #98 witness");
        verify_witness(&pet, &BergeFulkerson, &w98, None).unwrap();

        let c4 = Multipole::cycle(4).unwrap();
        let r = relation(&c4, &FourCover, false).unwrap();
        let mut t = vec![0u8; 4];
        r.decode_at(0, &mut t);
        let wc = witness(&c4, &FourCover, Some(&t)).unwrap().expect("boundary tuple has witness");
        verify_witness(&c4, &FourCover, &wc, Some(&t)).unwrap();

        // Validation errors return Err instead of panicking.
        assert!(Multipole::from_edges(2, &[(0, 1)]).is_err());
        assert!(Multipole::new(1, 2, vec![Edge::dangling(0, 0), Edge::dangling(0, 1)]).is_err());
        assert!(Multipole::new(0, 1, vec![]).is_err());
        assert!(relation_with_limit(&c4, &BergeFulkerson, false, 10).is_err());
        assert!(c4.permute_legs(&[0, 0, 1, 2]).is_err());
        assert!(join(&r, &r, &[(0, 0), (0, 1)], &FourCover).is_err());
    }

    // Extension-proof test #95: Tutte 5-flow (values 1..4 mod 5, dual(x) = -x mod 5, sum = 0 mod 5).
    #[derive(Clone, Copy, Debug)]
    struct TutteFiveFlow;

    impl TutteFiveFlow {
        fn triples() -> &'static [(u8, u8, u8)] {
            static T: OnceLock<Vec<(u8, u8, u8)>> = OnceLock::new();
            T.get_or_init(|| {
                let mut out = Vec::new();
                for a in 0u8..4 {
                    for b in 0u8..4 {
                        for c in 0u8..4 {
                            if ((a + 1) + (b + 1) + (c + 1)) % 5 == 0 {
                                out.push((a, b, c));
                            }
                        }
                    }
                }
                out
            })
        }
    }

    impl LabelSystem for TutteFiveFlow {
        fn name(&self) -> &'static str { "tutte_5_flow" }
        fn num_labels(&self) -> usize { 4 }
        fn num_indices(&self) -> usize { 0 }
        fn label_mask(&self, _label: u8) -> u32 { 0 }
        fn dual(&self, label: u8) -> u8 { 3 - label } // (label+1) + (3-label+1) = 5 ≡ 0 mod 5
        fn valid_triples(&self) -> &[(u8, u8, u8)] { Self::triples() }
        fn symmetries(&self) -> &[Vec<u8>] { &[] }
        fn format_label(&self, label: u8) -> String { (label + 1).to_string() }
    }

    #[test]
    fn extension_proof_tutte_5_flow() {
        let k4_count = close_multipole(&k4(), &TutteFiveFlow).unwrap();
        // Flow polynomial of K4 at q=5: (q-1)(q-2)(q-3) = 4*3*2 = 24.
        assert_eq!(k4_count, Exact::from(24));
        let wk = witness(&k4(), &TutteFiveFlow, None).unwrap().unwrap();
        verify_witness(&k4(), &TutteFiveFlow, &wk, None).unwrap();

        let pet = Multipole::from_graph6(PETERSEN_G6).unwrap();
        let pet_count = close_multipole(&pet, &TutteFiveFlow).unwrap();
        // Flow polynomial of Petersen at q=5: (q-1)(q-2)(q-3)(q-4)^2... = 240.
        assert_eq!(pet_count, Exact::from(240));
        let wp = witness(&pet, &TutteFiveFlow, None).unwrap().unwrap();
        verify_witness(&pet, &TutteFiveFlow, &wp, None).unwrap();
    }

    // Extension-proof test #94: even subgraphs (4 layers, each edge in >= 1 layer) with cost = total size.
    // Note: a fixed number of even subgraphs gives an UPPER bound on shortest cycle cover length.
    #[derive(Clone, Copy, Debug)]
    struct FourEvenCover;

    impl FourEvenCover {
        fn data() -> &'static (Vec<u32>, Vec<(u8, u8, u8)>) {
            static D: OnceLock<(Vec<u32>, Vec<(u8, u8, u8)>)> = OnceLock::new();
            D.get_or_init(|| {
                let masks: Vec<u32> = (1u32..16).collect(); // non-empty subsets of {0,1,2,3}
                let mut triples = Vec::new();
                for (a, &ma) in masks.iter().enumerate() {
                    for (b, &mb) in masks.iter().enumerate() {
                        let mc = ma ^ mb; // even degree in every layer: xor == 0
                        if mc != 0 {
                            triples.push((a as u8, b as u8, (mc - 1) as u8));
                        }
                    }
                }
                (masks, triples)
            })
        }
    }

    impl LabelSystem for FourEvenCover {
        fn name(&self) -> &'static str { "four_even_cover" }
        fn num_labels(&self) -> usize { 15 }
        fn num_indices(&self) -> usize { 4 }
        fn label_mask(&self, label: u8) -> u32 { Self::data().0[label as usize] }
        fn dual(&self, label: u8) -> u8 { label }
        fn valid_triples(&self) -> &[(u8, u8, u8)] { &Self::data().1 }
        fn symmetries(&self) -> &[Vec<u8>] { &[] }
        fn edge_cost(&self, label: u8) -> Option<i64> {
            Some(self.label_mask(label).count_ones() as i64)
        }
    }

    #[test]
    fn extension_proof_shortest_cycle_cover_upper_bound() {
        let pet = Multipole::from_graph6(PETERSEN_G6).unwrap();
        let w = witness(&pet, &FourEvenCover, None).unwrap().expect("Petersen has 4-even-subgraph cover");
        verify_witness(&pet, &FourEvenCover, &w, None).unwrap();
        let cost: i64 = w.iter().map(|&l| FourEvenCover.edge_cost(l).unwrap()).sum();
        // Every edge is covered >= 1 time, and Petersen's shortest cycle cover length is 21 = 7/5 * 15.
        assert!(cost >= 21, "expected cover cost >= 21, got {cost}");
    }
}
