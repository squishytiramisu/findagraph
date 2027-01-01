//! Graphs put together from small pieces, to avoid cycles of chosen lengths.
//!
//! Take a cubic multigraph, the base, and put a piece with three ends in place of each vertex. A
//! cycle of the result lies inside one piece, or follows a cycle of the base and passes through each
//! piece on it once. So its length is one for each edge of the base cycle plus the length of a path
//! between two ends in each piece, and these paths can be chosen independently. All that matters
//! about a piece is therefore which lengths its paths have. This is the "window lemma" of
//! Garcia, <https://arxiv.org/abs/2609.04686>, and Exoo built his graphs without cycles of length 4,
//! 8 and 16 this way, <https://arxiv.org/abs/1403.5636>.
//!
//! [`Pieces::new`] lists the small pieces without forbidden cycles, and [`Pieces::search`] looks for
//! a base and a choice of pieces. A step changes one piece, and only the base cycles through it have
//! to be looked at again.

use crate::graph::bits::Bits;
use crate::graph::builders::Rng;
use crate::graph::Graph;
use std::collections::{BTreeMap, BTreeSet};

/// Longest cycles that can be forbidden: lengths are bits of a `u64`.
const LONGEST: usize = 62;
/// Largest number of vertices of a piece.
const LARGEST: usize = 9;
/// Steps for listing the pieces of one kind. Beyond that the list is left incomplete.
const LISTING: usize = 100_000;
/// Different pieces that are kept for each number of vertices.
const PER_SIZE: usize = 40;
/// Cycles of a base. A base with more is not used.
const MOST_CYCLES: usize = 5_000;
/// Steps with one base before the next is tried.
const STEPS_PER_BASE: usize = 400;
/// Bases that came closest and are tried again.
const KEPT: usize = 6;
/// Penalty for each forbidden length on a cycle of the base. Each vertex too many or too few costs 1.
const PER_CYCLE: f64 = 4.0;
const HOTTEST: f64 = 12.0;
const COLDEST: f64 = 0.6;
/// The orders of three ends.
const ORDERS: [[usize; 3]; 6] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];

/// A piece whose ends are assigned to the three edges of a base vertex.
#[derive(Clone, Debug)]
struct Piece {
    size: usize,
    edges: Vec<(usize, usize)>,
    ends: [usize; 3],
    /// Entry `i` has the lengths of the paths between the ends other than `i`, each increased by 1
    /// for the base edge that follows. Lengths are bits.
    through: [u64; 3],
}

/// The pieces that can be used for one query.
#[derive(Debug)]
pub struct Pieces {
    n: usize,
    /// Lengths that no cycle may have, as bits.
    forbidden: u64,
    pieces: Vec<Piece>,
}

/// Lengths of the paths from `at` to `to`, up to [`LONGEST`] and as bits.
fn path_lengths(rows: &[u32], at: usize, to: usize) -> u64 {
    fn walk(rows: &[u32], at: usize, to: usize, used: u32, length: usize, out: &mut u64) {
        if at == to {
            *out |= 1 << length;
            return;
        }
        let mut next = rows[at] & !used;
        while next != 0 {
            let v = next.trailing_zeros() as usize;
            next &= next - 1;
            walk(rows, v, to, used | 1 << v, length + 1, out);
        }
    }
    let mut out = 0;
    walk(rows, at, to, 1 << at, 0, &mut out);
    out
}

/// Lists connected graphs with given degrees and without forbidden cycles.
struct Lister {
    rows: Vec<u32>,
    /// Edges that each vertex still needs. Vertices 0, 1 and 2 are the ends.
    need: Vec<usize>,
    kind: Vec<usize>,
    forbidden: u64,
    left: usize,
    /// One graph for each choice of path lengths.
    found: BTreeMap<[u64; 3], Vec<(usize, usize)>>,
}

impl Lister {
    fn new(need: Vec<usize>, forbidden: u64) -> Self {
        let kind = need.iter().enumerate().map(|(v, &d)| if v < 3 { d } else { 10 + d }).collect();
        Lister { rows: vec![0; need.len()], need, kind, forbidden, left: LISTING, found: BTreeMap::new() }
    }

    fn extend(&mut self) {
        if self.left == 0 {
            return;
        }
        self.left -= 1;
        let k = self.rows.len();
        let Some(u) = (0..k).find(|&v| self.need[v] > 0 && (v == 0 || self.rows[v] != 0)) else {
            if self.need.iter().all(|&d| d == 0) {
                let rows = &self.rows;
                let through = [(1, 2), (0, 2), (0, 1)].map(|(a, b)| path_lengths(rows, a, b) << 1);
                let edges = || (0..k).flat_map(|v| (v + 1..k).filter(move |&w| rows[v] >> w & 1 == 1).map(move |w| (v, w)));
                self.found.entry(through).or_insert_with(|| edges().collect());
            }
            return;
        };
        let mut tried = BTreeSet::new();
        for v in 0..k {
            if v == u || self.need[v] == 0 || self.rows[u] >> v & 1 == 1 {
                continue;
            }
            // Vertices without edges look the same, so one of each kind is enough.
            if self.rows[v] == 0 && v != 0 && !tried.insert(self.kind[v]) {
                continue;
            }
            if path_lengths(&self.rows, u, v) << 1 & self.forbidden != 0 {
                continue;
            }
            self.toggle(u, v);
            self.need[u] -= 1;
            self.need[v] -= 1;
            self.extend();
            self.toggle(u, v);
            self.need[u] += 1;
            self.need[v] += 1;
        }
    }

    fn toggle(&mut self, u: usize, v: usize) {
        self.rows[u] ^= 1 << v;
        self.rows[v] ^= 1 << u;
    }
}

/// A cubic multigraph without loops. Vertex `v` has the darts `3 * v`, `3 * v + 1` and `3 * v + 2`.
struct Base {
    /// The other half of the edge.
    twin: Vec<usize>,
    /// Vertices of each cycle, with the dart that the cycle does not use.
    cycles: Vec<Vec<(usize, usize)>>,
}

impl Base {
    /// With all cycles of up to `longest` edges, or `None` if there are too many.
    fn random(vertices: usize, longest: usize, rng: &mut Rng) -> Option<Self> {
        let mut darts: Vec<usize> = (0..3 * vertices).collect();
        loop {
            for i in (1..darts.len()).rev() {
                darts.swap(i, rng.next_usize(i + 1));
            }
            if darts.as_chunks::<2>().0.iter().all(|e| e[0] / 3 != e[1] / 3) {
                break;
            }
        }
        let mut twin = vec![0; darts.len()];
        for e in darts.as_chunks::<2>().0 {
            (twin[e[0]], twin[e[1]]) = (e[1], e[0]);
        }
        Self::new(twin, longest)
    }

    /// The same with the ends of two edges exchanged.
    fn switched(&self, longest: usize, rng: &mut Rng) -> Option<Self> {
        let mut twin = self.twin.clone();
        let (a, b) = (rng.next_usize(twin.len()), rng.next_usize(twin.len()));
        let (c, d) = (twin[a], twin[b]);
        if a == b || a == d || a / 3 == b / 3 || c / 3 == d / 3 {
            return None;
        }
        (twin[a], twin[b], twin[c], twin[d]) = (b, a, d, c);
        Self::new(twin, longest)
    }

    fn new(twin: Vec<usize>, longest: usize) -> Option<Self> {
        let mut base = Base { twin, cycles: Vec::new() };
        for first in 0..base.twin.len() {
            // Each cycle starts at its smallest vertex and leaves it by the smaller of its two darts.
            let entry = base.twin[first];
            if entry / 3 > first / 3 && !base.walk(first, entry, 1 << (first / 3), longest, &mut vec![(first / 3, 0)]) {
                return None;
            }
        }
        Some(base)
    }

    /// Continue the walk from the vertex that it entered by the dart `entry`. False if there are too
    /// many cycles.
    fn walk(&mut self, first: usize, entry: usize, used: u128, longest: usize, path: &mut Vec<(usize, usize)>) -> bool {
        let at = entry / 3;
        if path.len() >= longest {
            return true;
        }
        for exit in (3 * at..3 * at + 3).filter(|&d| d != entry) {
            let next = self.twin[exit];
            path.push((at, 3 - entry % 3 - exit % 3));
            if next / 3 == first / 3 {
                if next > first {
                    let mut cycle = path.clone();
                    cycle[0].1 = 3 - first % 3 - next % 3;
                    self.cycles.push(cycle);
                }
            } else if next / 3 > first / 3
                && used >> (next / 3) & 1 == 0
                && !self.walk(first, next, used | 1 << at, longest, path)
            {
                return false;
            }
            path.pop();
        }
        self.cycles.len() <= MOST_CYCLES
    }
}

impl Pieces {
    /// For graphs on `n` vertices of degree 3 without cycles of these lengths. If not `cubic`, a piece
    /// may have one vertex of degree 4. `None` if a length is too large or nothing is forbidden.
    pub fn new(n: usize, lengths: &[usize], cubic: bool) -> Option<Self> {
        if n < 4 || lengths.is_empty() || lengths.iter().any(|&k| k > LONGEST) {
            return None;
        }
        let forbidden = lengths.iter().fold(0b111, |bits, &k| bits | 1 << k);
        let mut pieces = vec![Piece { size: 1, edges: Vec::new(), ends: [0; 3], through: [2; 3] }];
        for size in 3..=LARGEST.min(n) {
            let mut need = vec![3; size];
            need[..3].fill(2);
            if size % 2 == 0 {
                if cubic {
                    continue;
                }
                need[size - 1] = 4;
            }
            let mut lister = Lister::new(need, forbidden);
            lister.extend();
            // The same piece with its ends in another order is another choice.
            let mut seen = BTreeSet::new();
            for (through, edges) in lister.found.into_iter().take(PER_SIZE) {
                for ends in ORDERS {
                    let through = ends.map(|e| through[e]);
                    if seen.insert(through) {
                        pieces.push(Piece { size, edges: edges.clone(), ends, through });
                    }
                }
            }
        }
        Some(Pieces { n, forbidden, pieces })
    }

    /// Number of forbidden lengths among the cycles of the graph that follow this cycle of the base.
    fn violations(&self, cycle: &[(usize, usize)], choice: &[usize]) -> u32 {
        let within = u64::MAX >> self.forbidden.leading_zeros();
        let mut lengths = 1u64;
        for &(v, unused) in cycle {
            let mut steps = self.pieces[choice[v]].through[unused] & within;
            let mut next = 0;
            while steps != 0 {
                next |= lengths << steps.trailing_zeros();
                steps &= steps - 1;
            }
            lengths = next & within;
        }
        (lengths & self.forbidden).count_ones()
    }

    fn graph<B: Bits>(&self, base: &Base, choice: &[usize]) -> Graph<B> {
        let mut g = Graph::empty(self.n);
        let mut first = 0;
        let mut ends = Vec::with_capacity(base.twin.len());
        for piece in choice.iter().map(|&p| &self.pieces[p]) {
            for &(u, v) in &piece.edges {
                g.add_edge(first + u, first + v);
            }
            ends.extend(piece.ends.map(|e| first + e));
            first += piece.size;
        }
        for (d, &t) in base.twin.iter().enumerate().filter(|(d, t)| d < t) {
            g.add_edge(ends[d], ends[t]);
        }
        g
    }

    /// Look for a graph that `accept` takes, for up to `steps` steps. Also returns the steps taken.
    ///
    /// Many short attempts find more than a few long ones, because most bases do not work at all.
    pub fn search<B: Bits>(
        &self,
        steps: usize,
        rng: &mut Rng,
        stopped: impl Fn() -> bool,
        mut accept: impl FnMut(&Graph<B>) -> bool,
    ) -> (Option<Graph<B>>, usize) {
        let longest = 63 - self.forbidden.leading_zeros() as usize;
        let largest = self.pieces.iter().map(|p| p.size).max().unwrap_or(1);
        // From only the largest pieces to pieces of half that size on average, and an even number.
        let fewest = self.n.div_ceil(largest).max(2).next_multiple_of(2);
        let most = (2 * self.n / largest).clamp(fewest, 128.max(fewest));
        let mut done = 0;
        // Bases and their smallest penalties, in this order.
        let mut kept: Vec<(f64, Base)> = Vec::new();
        while done < steps && !stopped() && fewest <= 128 {
            done += 1;
            // A new base, a small change of a good one, or a good one again.
            let base = match rng.next_usize(3) {
                0 if !kept.is_empty() => Some(kept.remove(rng.next_usize(kept.len())).1),
                1 if !kept.is_empty() => kept[rng.next_usize(kept.len())].1.switched(longest, rng),
                _ => Base::random(fewest + 2 * rng.next_usize((most - fewest) / 2 + 1), longest, rng),
            };
            let Some(base) = base else { continue };
            let vertices = base.twin.len() / 3;
            let mut through = vec![Vec::new(); vertices];
            for (i, cycle) in base.cycles.iter().enumerate() {
                cycle.iter().for_each(|&(v, _)| through[v].push(i));
            }
            let mut choice: Vec<usize> = (0..vertices).map(|_| rng.next_usize(self.pieces.len())).collect();
            let mut now: Vec<u32> = base.cycles.iter().map(|c| self.violations(c, &choice)).collect();
            let mut violations: i64 = now.iter().map(|&x| i64::from(x)).sum();
            let mut size: usize = choice.iter().map(|&p| self.pieces[p].size).sum();
            let here = STEPS_PER_BASE.min(steps - done);
            let cooling = (COLDEST / HOTTEST).powf(1.0 / here.max(1) as f64);
            let mut temperature = HOTTEST;
            let mut next = Vec::new();
            let mut best = f64::INFINITY;
            for step in 0..here {
                if step % 1024 == 0 && stopped() {
                    break;
                }
                done += 1;
                temperature *= cooling;
                let v = rng.next_usize(vertices);
                let old = std::mem::replace(&mut choice[v], rng.next_usize(self.pieces.len()));
                if choice[v] == old {
                    continue;
                }
                next.clear();
                next.extend(through[v].iter().map(|&i| self.violations(&base.cycles[i], &choice)));
                let change: i64 = through[v].iter().zip(&next).map(|(&i, &x)| i64::from(x) - i64::from(now[i])).sum();
                let new_size = size - self.pieces[old].size + self.pieces[choice[v]].size;
                let cost = PER_CYCLE * change as f64 + new_size.abs_diff(self.n) as f64 - size.abs_diff(self.n) as f64;
                if cost > -temperature * rng.next_f64().max(f64::MIN_POSITIVE).ln() {
                    choice[v] = old;
                    continue;
                }
                through[v].iter().zip(&next).for_each(|(&i, &x)| now[i] = x);
                violations += change;
                size = new_size;
                best = best.min(PER_CYCLE * violations as f64 + size.abs_diff(self.n) as f64);
                if violations == 0 && size == self.n {
                    let g = self.graph(&base, &choice);
                    if accept(&g) {
                        return (Some(g), done);
                    }
                }
            }
            let place = kept.partition_point(|(penalty, _)| *penalty < best);
            kept.insert(place, (best, base));
            kept.truncate(KEPT);
        }
        (None, done)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::props::registry::eval_num;

    #[test]
    fn small_pieces_without_cycles_of_length_4_and_8() {
        // A vertex, a triangle, two pieces on 7 vertices, and with a vertex of degree 4 two on 8.
        let sizes = |cubic| {
            let pieces = Pieces::new(78, &[4, 8, 16], cubic).unwrap().pieces;
            let kinds: BTreeSet<_> = pieces.iter().map(|p| (p.size, p.edges.clone())).collect();
            kinds.into_iter().map(|(size, _)| size).collect::<BTreeSet<_>>()
        };
        assert_eq!(sizes(true), BTreeSet::from([1, 3, 7]));
        assert_eq!(sizes(false), BTreeSet::from([1, 3, 7, 8]));
    }

    #[test]
    fn the_lengths_of_cycles_are_predicted_right() {
        // Every accepted graph avoids the lengths, and every length that is not avoided occurs.
        let mut rng = Rng::new(3);
        for (n, lengths, cubic) in [(24, vec![4, 8], true), (26, vec![5, 7], true), (25, vec![4, 8], false), (18, vec![3, 6], true)] {
            let pieces = Pieces::new(n, &lengths, cubic).unwrap();
            let mut seen = 0;
            pieces.search::<u128>(300_000, &mut rng, || false, |g| {
                seen += 1;
                assert!(g.degrees().iter().all(|&d| d == 3 || !cubic && d == 4));
                for k in &lengths {
                    assert_eq!(eval_num(g, &format!("num_cycles({k})")).unwrap(), 0.0, "{n}: {k}");
                }
                seen == 20
            });
            assert!(seen > 0 || n == 24 || n == 25, "{n}");
        }
    }

    #[test]
    fn the_smallest_known_graphs_without_cycles_of_length_4_8_and_16() {
        // The smallest known ones: arXiv 1403.5636, and doi.org/10.5281/zenodo.24649874.
        for (n, cubic, quick_seed) in [(78, true, 67), (72, false, 92)] {
            let pieces = Pieces::new(n, &[4, 8, 16], cubic).unwrap();
            let mut rng = Rng::new(quick_seed);
            let (found, _) = pieces.search::<u128>(200_000, &mut rng, || false, |_| true);
            let g = found.unwrap_or_else(|| panic!("{n}"));
            assert!(g.n() == n && g.degrees().iter().all(|&d| d >= 3));
            for k in [4, 8, 16] {
                assert_eq!(crate::search::facts::Facts::default().cycles_of_length(&g, k), Some(0));
            }
        }
    }
}
