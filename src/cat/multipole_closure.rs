//! Decides edge-labelling questions for all cubic graphs of small carving width at once.
//!
//! A carving takes a graph apart into two pieces, each of these into two, and so on down to single
//! vertices. Its width is the largest number of edges that leave a piece. [`close`] goes the other
//! way. It starts with one vertex and joins pieces in every possible way, as long as at most `width`
//! edges stay open. What matters about a piece is its relation: which labels its open edges can
//! have together. There are finitely many relations, and a piece can be dropped if another piece
//! allows less. So the list of pieces is finite. If it is complete and no two pieces contradict each
//! other, then every bridgeless cubic graph with a carving of this width has a labelling. If two do,
//! joining them gives a graph without one.
//!
//! It is enough to join connected pieces: a 2-connected graph has a carving of smallest width in
//! which both sides of every cut are connected (Seymour and Thomas, Call routing and the ratcatcher,
//! Combinatorica 14, 1994), and a bridgeless connected cubic graph is 2-connected. A bridge has no
//! labelling in most of these systems, so bridges must be told apart from real counterexamples. For
//! this, a piece also records how its own bridges divide its open edges. An edge that would end up
//! with no open edge on one side is a bridge in every graph that contains the piece.

use super::multipole::LabelSystem;
use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::OnceLock;

/// Largest width that is supported.
pub const WIDEST: usize = 6;

/// Five even subgraphs that together contain every edge exactly twice. A label is a pair of them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FiveCycleDoubleCover;

/// Three perfect matchings without a common edge: a colouring of the edges with three colours.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ThreeEdgeColouring;

struct Tables {
    masks: Vec<u32>,
    triples: Vec<(u8, u8, u8)>,
    symmetries: Vec<Vec<u8>>,
}

impl Tables {
    fn new(indices: usize, size: u32, fits: impl Fn(u32, u32, u32) -> bool) -> Self {
        let masks: Vec<u32> = (0..1u32 << indices).filter(|m| m.count_ones() == size).collect();
        let labels = 0..masks.len() as u8;
        let mut triples = Vec::new();
        for a in labels.clone() {
            for b in labels.clone() {
                let third = labels.clone().filter(|&c| fits(masks[a as usize], masks[b as usize], masks[c as usize]));
                triples.extend(third.map(|c| (a, b, c)));
            }
        }
        let moved = |m: u32, p: &[usize]| (0..indices).filter(|&i| m >> i & 1 == 1).fold(0, |out, i| out | 1 << p[i]);
        let place = |m: u32| masks.iter().position(|&x| x == m).expect("the same size") as u8;
        let symmetries = orders(indices).iter().map(|p| masks.iter().map(|&m| place(moved(m, p))).collect()).collect();
        Tables { masks, triples, symmetries }
    }
}

macro_rules! label_system {
    ($system:ty, $name:literal, $indices:literal, $size:literal, $fits:expr) => {
        impl $system {
            fn tables() -> &'static Tables {
                static TABLES: OnceLock<Tables> = OnceLock::new();
                TABLES.get_or_init(|| Tables::new($indices, $size, $fits))
            }
        }

        impl LabelSystem for $system {
            fn name(&self) -> &'static str {
                $name
            }
            fn num_labels(&self) -> usize {
                Self::tables().masks.len()
            }
            fn num_indices(&self) -> usize {
                $indices
            }
            fn label_mask(&self, label: u8) -> u32 {
                Self::tables().masks[label as usize]
            }
            fn dual(&self, label: u8) -> u8 {
                label
            }
            fn valid_triples(&self) -> &[(u8, u8, u8)] {
                &Self::tables().triples
            }
            fn symmetries(&self) -> &[Vec<u8>] {
                &Self::tables().symmetries
            }
            /// Every even subgraph contains an even number of the open edges; every matching meets
            /// their number in the parity of the number of vertices.
            fn is_parity_admissible(&self, tuple: &[u8], vertices: usize) -> bool {
                let sum = tuple.iter().fold(0, |sum, &l| sum ^ self.label_mask(l));
                let odd = $size == 1 && vertices % 2 == 1;
                tuple.len() % 2 == vertices % 2 && sum == if odd { (1 << $indices) - 1 } else { 0 }
            }
        }
    };
}

label_system!(FiveCycleDoubleCover, "five_cycle_double_cover", 5, 2, |a, b, c| a ^ b == c);
label_system!(ThreeEdgeColouring, "three_edge_colouring", 3, 1, |a, b, c| a | b | c == 0b111);

/// A map to the edges of the Petersen graph that takes the three edges at a vertex to the three edges
/// at a vertex. Jaeger conjectured that every bridgeless cubic graph has one, which is false:
/// <https://arxiv.org/abs/2608.10028>.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PetersenColouring;

struct PetersenTables {
    tables: Tables,
    /// Sums of labels, as sets, that are sums of valid triples.
    sums: Vec<bool>,
}

impl PetersenColouring {
    fn tables() -> &'static PetersenTables {
        static TABLES: OnceLock<PetersenTables> = OnceLock::new();
        TABLES.get_or_init(|| {
            // Vertices are the pairs out of five things, and disjoint pairs are joined.
            let vertices: Vec<u32> = (0..32u32).filter(|v| v.count_ones() == 2).collect();
            let mut masks = Vec::new();
            for (i, u) in vertices.iter().enumerate() {
                masks.extend((i + 1..10).filter(|&j| u & vertices[j] == 0).map(|j| 1u32 << i | 1 << j));
            }
            let label = |m: u32| masks.iter().position(|&x| x == m).expect("an edge") as u8;
            let mut triples = Vec::new();
            for v in 0..10 {
                let at: Vec<u8> = masks.iter().filter(|&&m| m >> v & 1 == 1).map(|&m| label(m)).collect();
                triples.extend(orders(3).iter().map(|o| (at[o[0]], at[o[1]], at[o[2]])));
            }
            let symmetries = orders(5)
                .iter()
                .map(|p| {
                    let pair = |v: u32| (0..5).filter(|&i| v >> i & 1 == 1).fold(0u32, |out, i| out | 1 << p[i]);
                    let to: Vec<usize> =
                        vertices.iter().map(|&v| vertices.iter().position(|&w| w == pair(v)).expect("a pair")).collect();
                    let image = |m: u32| (0..10).filter(|&i| m >> i & 1 == 1).fold(0, |out, i| out | 1 << to[i]);
                    masks.iter().map(|&m| label(image(m))).collect()
                })
                .collect();
            let mut sums = vec![false; 1 << 15];
            sums[0] = true;
            for &(a, b, c) in &triples {
                let triple = 1usize << a | 1 << b | 1 << c;
                let old: Vec<usize> = (0..sums.len()).filter(|&s| sums[s]).collect();
                old.into_iter().for_each(|s| sums[s ^ triple] = true);
            }
            PetersenTables { tables: Tables { masks, triples, symmetries }, sums }
        })
    }
}

impl LabelSystem for PetersenColouring {
    fn name(&self) -> &'static str {
        "petersen_colouring"
    }
    fn num_labels(&self) -> usize {
        15
    }
    fn num_indices(&self) -> usize {
        0
    }
    fn label_mask(&self, _label: u8) -> u32 {
        0
    }
    fn dual(&self, label: u8) -> u8 {
        label
    }
    fn valid_triples(&self) -> &[(u8, u8, u8)] {
        &Self::tables().tables.triples
    }
    fn symmetries(&self) -> &[Vec<u8>] {
        &Self::tables().tables.symmetries
    }
    /// The open edges of a piece add up to the sum over its vertices.
    fn is_parity_admissible(&self, tuple: &[u8], vertices: usize) -> bool {
        tuple.len() % 2 == vertices % 2 && Self::tables().sums[tuple.iter().fold(0, |sum, &l| sum ^ 1 << l)]
    }
}

/// Result of [`close`].
#[derive(Clone, Debug, PartialEq)]
pub enum Closure {
    /// Every bridgeless cubic graph with a carving of this width has a labelling. `pieces[k]` is the
    /// number of pieces with `k` open edges that are left, none of which allows less than another.
    Complete { pieces: Vec<usize>, joins: u64 },
    /// The edges of a bridgeless cubic graph without a labelling, possibly with parallel edges.
    Counterexample(Vec<(usize, usize)>),
    /// The limit was reached first.
    Stopped { pieces: Vec<usize>, joins: u64 },
}

/// A set of classes of label tuples, as bits.
type Relation = Vec<u64>;

fn is_subset(a: &[u64], b: &[u64]) -> bool {
    a.iter().zip(b).all(|(x, y)| x & !y == 0)
}

fn has(set: &[u64], i: usize) -> bool {
    set[i / 64] >> (i % 64) & 1 == 1
}

fn members(set: &[u64]) -> impl Iterator<Item = usize> + '_ {
    (0..64 * set.len()).filter(|&i| has(set, i))
}

/// All orders of `n` things. The first one changes nothing.
fn orders(n: usize) -> Vec<Vec<usize>> {
    let mut out = vec![Vec::new()];
    for i in 0..n {
        out = out
            .into_iter()
            .flat_map(|p| {
                (0..=i).rev().map(move |at| {
                    let mut p = p.clone();
                    p.insert(at, i);
                    p
                })
            })
            .collect();
    }
    out
}

/// The label tuples of `legs` open edges, in classes that the symmetries of the labels exchange. A
/// relation contains all of a class or nothing of it.
struct Tuples {
    class: HashMap<Vec<u8>, usize>,
    classes: Vec<Vec<Vec<u8>>>,
    orders: Vec<Vec<usize>>,
    /// Where each order of the open edges takes each class.
    moved: Vec<Vec<usize>>,
}

impl Tuples {
    fn new<S: LabelSystem>(system: &S, legs: usize) -> Self {
        let labels = system.num_labels();
        let (mut class, mut classes) = (HashMap::new(), Vec::new());
        let mut tuple = vec![0u8; legs];
        'tuples: loop {
            if system.is_parity_admissible(&tuple, legs) && !class.contains_key(&tuple) {
                let mut all = Vec::new();
                for symmetry in system.symmetries() {
                    let image: Vec<u8> = tuple.iter().map(|&l| symmetry[l as usize]).collect();
                    if class.insert(image.clone(), classes.len()).is_none() {
                        all.push(image);
                    }
                }
                classes.push(all);
            }
            for l in tuple.iter_mut().rev() {
                *l += 1;
                if usize::from(*l) < labels {
                    continue 'tuples;
                }
                *l = 0;
            }
            break;
        }
        let orders = orders(legs);
        let image = |order: &[usize], all: &Vec<Vec<u8>>| class[&order.iter().map(|&i| all[0][i]).collect::<Vec<u8>>()];
        let moved = orders.iter().map(|order| classes.iter().map(|all| image(order, all)).collect()).collect();
        Tuples { class, classes, orders, moved }
    }

    fn empty(&self) -> Relation {
        vec![0; self.classes.len().div_ceil(64)]
    }

    fn reorder(&self, relation: &[u64], order: usize) -> Relation {
        let mut out = self.empty();
        for i in members(relation) {
            let to = self.moved[order][i];
            out[to / 64] |= 1 << (to % 64);
        }
        out
    }

    /// Bridges after giving the open edges another order. See [`Piece::bridges`].
    fn reorder_bridges(&self, bridges: u64, order: usize) -> u64 {
        let order = &self.orders[order];
        sides(bridges).fold(0, |out, side| {
            let to = (0..order.len()).filter(|&i| side >> order[i] & 1 == 1).fold(0, |s, i| s | 1 << i);
            out | bridge(to, order.len())
        })
    }
}

/// The bit for a bridge with these open edges on one side. The side without the first one counts.
fn bridge(side: usize, legs: usize) -> u64 {
    let side = if side & 1 == 1 { (1 << legs) - 1 - side } else { side };
    1 << (side / 2)
}

fn sides(bridges: u64) -> impl Iterator<Item = usize> {
    (0..64).filter(move |i| bridges >> i & 1 == 1).map(|i| 2 * i)
}

#[derive(Clone, Debug)]
struct Piece {
    relation: Relation,
    /// The ways in which bridges of the piece divide its open edges.
    bridges: u64,
    /// All different (relation, bridges) for the orders of the open edges.
    turned: Vec<(Relation, u64)>,
    vertices: usize,
    edges: Vec<(usize, usize)>,
    /// The vertex at each open edge.
    legs: Vec<usize>,
    dropped: bool,
}

/// For each class of the first piece: classes of the second that fit, and what they give together.
type JoinTable = Vec<Vec<(usize, Relation)>>;

/// Join the last `glued` open edges of one tuple to the first ones of another.
fn join_table(a: &Tuples, b: &Tuples, c: &Tuples, glued: usize) -> JoinTable {
    let mut starts: HashMap<&[u8], Vec<(usize, &[u8])>> = HashMap::new();
    for (i, all) in b.classes.iter().enumerate() {
        for tuple in all {
            starts.entry(&tuple[..glued]).or_default().push((i, &tuple[glued..]));
        }
    }
    let row = |all: &Vec<Vec<u8>>| {
        let (free, end) = all[0].split_at(all[0].len() - glued);
        let mut out: HashMap<usize, Relation> = HashMap::new();
        for &(i, rest) in starts.get(end).into_iter().flatten() {
            let to = c.class[&[free, rest].concat()];
            out.entry(i).or_insert_with(|| c.empty())[to / 64] |= 1 << (to % 64);
        }
        let mut out: Vec<_> = out.into_iter().collect();
        out.sort_unstable();
        out
    };
    a.classes.iter().map(row).collect()
}

/// Bridges of one of two joined pieces, seen from the whole. `None` if one of them has no open edge
/// left on one side. `kept` says where the open edges on one side go that are not `glued`, and
/// `others` are those of the other piece, out of `legs` of the whole.
fn bridges_after(bridges: u64, glued: usize, kept: impl Fn(usize) -> usize, others: usize, legs: usize) -> Option<u64> {
    let mut out = 0;
    for side in sides(bridges) {
        let on_side = side & glued;
        if on_side != 0 && on_side != glued {
            // The other piece is connected and joins both sides.
            continue;
        }
        let whole = kept(side) | if on_side == glued { others } else { 0 };
        if whole == 0 || whole == (1 << legs) - 1 {
            return None;
        }
        out |= bridge(whole, legs);
    }
    Some(out)
}

struct Lists {
    tuples: Vec<Tuples>,
    pieces: Vec<Vec<Piece>>,
    /// Relations that were looked at before.
    seen: Vec<HashSet<(Relation, u64)>>,
    waiting: VecDeque<(usize, usize)>,
    joins: u64,
}

impl Lists {
    fn count(&self) -> Vec<usize> {
        self.pieces.iter().map(|list| list.iter().filter(|p| !p.dropped).count()).collect()
    }

    /// Whether some piece in the list allows at most this much.
    fn is_covered(&self, legs: usize, relation: &[u64], bridges: u64) -> bool {
        let below = |p: &Piece| p.turned.iter().any(|(r, b)| b & !bridges == 0 && is_subset(r, relation));
        self.pieces[legs].iter().any(|p| !p.dropped && below(p))
    }

    fn add(&mut self, mut piece: Piece) {
        let legs = piece.legs.len();
        let tuples = &self.tuples[legs];
        piece.turned = (0..tuples.orders.len())
            .map(|o| (tuples.reorder(&piece.relation, o), tuples.reorder_bridges(piece.bridges, o)))
            .collect();
        piece.turned.sort_unstable();
        piece.turned.dedup();
        for old in &mut self.pieces[legs] {
            if piece.turned.iter().any(|(r, b)| b & !old.bridges == 0 && is_subset(r, &old.relation)) {
                old.dropped = true;
            }
        }
        self.waiting.push_back((legs, self.pieces[legs].len()));
        self.pieces[legs].push(piece);
    }

    /// The edges of two pieces, joined at the last open edges of `a` and the first ones of `b`, each
    /// in the given order. Also returns the vertices at the edges that stay open.
    #[allow(clippy::type_complexity)]
    fn assemble(&self, a: &Piece, order_a: usize, b: &Piece, order_b: usize, glued: usize) -> (Vec<(usize, usize)>, Vec<usize>) {
        let at = |p: &Piece, order: usize, first: usize| -> Vec<usize> {
            self.tuples[p.legs.len()].orders[order].iter().map(|&i| first + p.legs[i]).collect()
        };
        let (legs_a, legs_b) = (at(a, order_a, 0), at(b, order_b, a.vertices));
        let (free, ends) = legs_a.split_at(legs_a.len() - glued);
        let mut edges = a.edges.clone();
        edges.extend(b.edges.iter().map(|&(u, v)| (u + a.vertices, v + a.vertices)));
        edges.extend(ends.iter().copied().zip(legs_b[..glued].iter().copied()));
        (edges, [free, &legs_b[glued..]].concat())
    }
}

/// Orders of the open edges that give different relations, among those with increasing `free` ones.
fn different(tuples: &Tuples, piece: &Piece, fits: impl Fn(&[usize]) -> bool) -> Vec<(Relation, u64, usize)> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for o in (0..tuples.orders.len()).filter(|&o| fits(&tuples.orders[o])) {
        let key = (tuples.reorder(&piece.relation, o), tuples.reorder_bridges(piece.bridges, o));
        if seen.insert(key.clone()) {
            out.push((key.0, key.1, o));
        }
    }
    out
}

/// Join pieces with at most `width` open edges in all ways. Stops after `most_joins` joins.
///
/// The labels at the two ends of an edge must be the same, so `system.dual` must not change them.
pub fn close<S: LabelSystem>(system: &S, width: usize, most_joins: u64) -> Result<Closure, String> {
    if !(3..=WIDEST).contains(&width) {
        return Err(format!("the width must be between 3 and {WIDEST}"));
    }
    if (0..system.num_labels() as u8).any(|l| system.dual(l) != l) || system.symmetries().is_empty() {
        return Err(format!("{} needs the same label at both ends of an edge, and symmetries", system.name()));
    }
    let tuples: Vec<Tuples> = (0..=width).map(|k| Tuples::new(system, k)).collect();
    let mut tables: HashMap<(usize, usize, usize), JoinTable> = HashMap::new();
    for a in 2..=width {
        for b in 2..=a {
            for glued in 1..=b {
                if (a + b).checked_sub(2 * glued).is_some_and(|c| (2..=width).contains(&c)) {
                    let c = a + b - 2 * glued;
                    tables.insert((a, b, glued), join_table(&tuples[a], &tuples[b], &tuples[c], glued));
                }
            }
        }
    }
    let mut vertex = tuples[3].empty();
    for &(a, b, c) in system.valid_triples() {
        let i = tuples[3].class[&vec![a, b, c]];
        vertex[i / 64] |= 1 << (i % 64);
    }
    let mut lists = Lists {
        pieces: vec![Vec::new(); width + 1],
        seen: vec![HashSet::new(); width + 1],
        waiting: VecDeque::new(),
        joins: 0,
        tuples,
    };
    lists.add(Piece {
        relation: vertex,
        bridges: 0,
        turned: Vec::new(),
        vertices: 1,
        edges: Vec::new(),
        legs: vec![0; 3],
        dropped: false,
    });

    while let Some((legs, i)) = lists.waiting.pop_front() {
        for other in 2..=width {
            for j in 0..lists.pieces[other].len() {
                if lists.pieces[legs][i].dropped || lists.pieces[other][j].dropped {
                    continue;
                }
                let (mut a, mut b) = (lists.pieces[legs][i].clone(), lists.pieces[other][j].clone());
                if a.legs.len() < b.legs.len() {
                    std::mem::swap(&mut a, &mut b);
                }
                if let Some(edges) = contradiction(&lists, &a, &b) {
                    return Ok(Closure::Counterexample(edges));
                }
                for glued in 1..=b.legs.len() {
                    let Some(table) = tables.get(&(a.legs.len(), b.legs.len(), glued)) else { continue };
                    if let Some(edges) = join(&mut lists, &a, &b, glued, table) {
                        return Ok(Closure::Counterexample(edges));
                    }
                    if lists.joins > most_joins {
                        return Ok(Closure::Stopped { pieces: lists.count(), joins: lists.joins });
                    }
                }
            }
        }
    }
    Ok(Closure::Complete { pieces: lists.count(), joins: lists.joins })
}

/// The graph made of two pieces with as many open edges, if some way to join them has no labelling.
fn contradiction(lists: &Lists, a: &Piece, b: &Piece) -> Option<Vec<(usize, usize)>> {
    if a.legs.len() != b.legs.len() {
        return None;
    }
    let tuples = &lists.tuples[a.legs.len()];
    let disjoint = |r: &[u64]| r.iter().zip(&b.relation).all(|(x, y)| x & y == 0);
    a.turned.iter().find(|(r, _)| disjoint(r))?;
    let order = (0..tuples.orders.len()).find(|&o| disjoint(&tuples.reorder(&a.relation, o)))?;
    Some(lists.assemble(a, order, b, 0, a.legs.len()).0)
}

/// Add all pieces that come from joining `glued` open edges. Returns a graph without a labelling if
/// one of them has none and no bridge is the reason.
fn join(lists: &mut Lists, a: &Piece, b: &Piece, glued: usize, table: &JoinTable) -> Option<Vec<(usize, usize)>> {
    let (free_a, free_b) = (a.legs.len() - glued, b.legs.len() - glued);
    let legs = free_a + free_b;
    let (low, high) = ((1usize << free_a) - 1, ((1usize << free_b) - 1) << free_a);
    let increases = |s: &[usize]| s.windows(2).all(|w| w[0] < w[1]);
    // Only the pairing of the glued edges matters, so those of the first piece keep their order.
    let first = different(&lists.tuples[a.legs.len()], a, |o| increases(&o[..free_a]) && increases(&o[free_a..]));
    let second = different(&lists.tuples[b.legs.len()], b, |o| increases(&o[glued..]));
    for (relation_a, bridges_a, order_a) in &first {
        let rows: Vec<&Vec<(usize, Relation)>> = members(relation_a).map(|i| &table[i]).collect();
        let Some(from_a) = bridges_after(*bridges_a, ((1 << glued) - 1) << free_a, |s| s & low, high, legs) else { continue };
        for (relation_b, bridges_b, order_b) in &second {
            lists.joins += 1;
            let moved = |s: usize| (s >> glued) << free_a;
            let Some(from_b) = bridges_after(*bridges_b, (1 << glued) - 1, moved, low, legs) else { continue };
            let mut bridges = from_a | from_b;
            if glued == 1 {
                if low == 0 || high == 0 {
                    continue;
                }
                bridges |= bridge(low, legs);
            }
            let mut relation = lists.tuples[legs].empty();
            for (i, gives) in rows.iter().copied().flatten() {
                if has(relation_b, *i) {
                    relation.iter_mut().zip(gives).for_each(|(x, y)| *x |= y);
                }
            }
            let is_impossible = relation.iter().all(|&x| x == 0);
            if !is_impossible
                && (!lists.seen[legs].insert((relation.clone(), bridges)) || lists.is_covered(legs, &relation, bridges))
            {
                continue;
            }
            let (edges, open) = lists.assemble(a, *order_a, b, *order_b, glued);
            let vertices = a.vertices + b.vertices;
            if is_impossible {
                return Some(completed(edges, &open, vertices));
            }
            lists.add(Piece { relation, bridges, turned: Vec::new(), vertices, edges, legs: open, dropped: false });
        }
    }
    None
}

/// Any cubic graph that contains the piece: its mirror image is joined to it.
fn completed(mut edges: Vec<(usize, usize)>, open: &[usize], vertices: usize) -> Vec<(usize, usize)> {
    let mirror: Vec<_> = edges.iter().map(|&(u, v)| (u + vertices, v + vertices)).collect();
    edges.extend(mirror);
    edges.extend(open.iter().map(|&v| (v, v + vertices)));
    edges
}

#[cfg(test)]
mod tests {
    use super::super::multipole::{close_multipole, BergeFulkerson, FanRaspaud, FourCover, Multipole};
    use super::super::exact::Exact;
    use super::*;

    const ANY: u64 = u64::MAX;

    /// Checks a counterexample without the lists: cubic, without a bridge, and without a labelling.
    fn check_counterexample<S: LabelSystem>(system: &S, edges: &[(usize, usize)]) {
        let n = 1 + edges.iter().map(|&(u, v)| u.max(v)).max().unwrap();
        let mut degree = vec![0; n];
        edges.iter().for_each(|&(u, v)| (degree[u], degree[v]) = (degree[u] + 1, degree[v] + 1));
        assert!(degree.iter().all(|&d| d == 3), "{edges:?}");
        for skip in 0..edges.len() {
            let mut part: Vec<usize> = (0..n).collect();
            for (_, &(u, v)) in edges.iter().enumerate().filter(|(i, _)| *i != skip) {
                let (from, to) = (part[u], part[v]);
                part.iter_mut().filter(|p| **p == from).for_each(|p| *p = to);
            }
            assert!(part.iter().all(|&p| p == part[0]), "edge {skip} of {edges:?} is a bridge");
        }
        let graph = Multipole::from_edges(n, edges).unwrap();
        assert_eq!(close_multipole(&graph, system).unwrap(), Exact::from(0));
    }

    #[test]
    fn known_counterexamples_are_found() {
        for width in [5, 6] {
            let Ok(Closure::Counterexample(edges)) = close(&ThreeEdgeColouring, width, ANY) else { panic!() };
            check_counterexample(&ThreeEdgeColouring, &edges);
        }
        // The Petersen graph has no cover by four perfect matchings, and carving width 5.
        let Ok(Closure::Counterexample(edges)) = close(&FourCover, 5, ANY) else { panic!() };
        check_counterexample(&FourCover, &edges);
    }

    #[test]
    fn the_lists_for_small_widths_are_complete() {
        let pieces = |closure| match closure {
            Ok(Closure::Complete { pieces, .. }) => pieces,
            other => panic!("{other:?}"),
        };
        // Up to width 4 there is no snark.
        assert_eq!(pieces(close(&ThreeEdgeColouring, 4, ANY)), [0, 0, 1, 1, 3]);
        assert_eq!(pieces(close(&FourCover, 4, ANY)), [0, 0, 1, 1, 3]);
        assert_eq!(pieces(close(&BergeFulkerson, 4, ANY)), [0, 0, 1, 1, 3]);
        assert_eq!(pieces(close(&FanRaspaud, 4, ANY)), [0, 0, 1, 1, 3]);
        assert_eq!(pieces(close(&FiveCycleDoubleCover, 5, ANY)), [0, 0, 1, 1, 3, 6]);
        assert_eq!(pieces(close(&PetersenColouring, 4, ANY)), [0, 0, 1, 1, 4]);
    }

    /// Slow without optimisation: `cargo test --release -- --ignored closure`.
    #[test]
    #[ignore]
    fn the_lists_for_larger_widths_are_complete() {
        let complete = |closure| matches!(closure, Ok(Closure::Complete { .. }));
        assert!(complete(close(&BergeFulkerson, 5, ANY)));
        assert!(complete(close(&FanRaspaud, 5, ANY)));
        assert!(complete(close(&FiveCycleDoubleCover, 6, ANY)));
    }

    #[test]
    fn limits_and_wrong_widths_are_reported() {
        assert!(matches!(close(&BergeFulkerson, 5, 100), Ok(Closure::Stopped { .. })));
        assert!(close(&BergeFulkerson, 2, ANY).is_err() && close(&BergeFulkerson, 7, ANY).is_err());
    }
}
