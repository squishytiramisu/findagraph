//! Proves by computer that every outerplanar graph with n vertices has an odd independent set of at
//! least n / 7 vertices. The proof is in docs/odd-independent-sets.md.
//!
//! cargo run --release --example outerplanar_odd
//!
//! An independent set S is odd if every vertex outside S has no neighbour in S or an odd number of
//! them. Every vertex weighs 6 if it is in S and -1 otherwise, so the claim is that some S has weight
//! at least 0. The program makes a finite list of tables such that every piece of an outerplanar
//! graph is at least as good as some table of the list. Then it checks the list from the beginning.

use std::collections::HashSet;

/// What is known about a vertex: in S, or outside with no, an odd or an even positive number of
/// neighbours in S. A finished vertex must not be `EVEN`.
const IN: usize = 0;
const NONE: usize = 1;
const ODD: usize = 2;
const EVEN: usize = 3;
const WEIGHT: [i32; 4] = [6, -1, -1, -1];

/// The entry of a table for states that are impossible.
const NEVER: i32 = -10_000;
/// Entries above `HIGH` are lowered to it, and entries below `LOW` to `NEVER`. This makes the list
/// finite. It only makes tables worse, so the conclusion stays valid.
const HIGH: i32 = 6;
const LOW: i32 = -6;

/// Best weight of a piece without its root, for each state of the root.
type Rooted = [i32; 4];
/// Best weight of a piece without its two ends u and v, for states `4 * u + v`.
type Ended = [i32; 16];

fn clip<const K: usize>(table: [i32; K]) -> [i32; K] {
    table.map(|x| if x < LOW { NEVER } else { x.min(HIGH) })
}

/// The state of a vertex that has state `a` in one piece and `b` in another.
fn merge(a: usize, b: usize) -> Option<usize> {
    match (a, b) {
        (IN, IN) => Some(IN),
        (IN, _) | (_, IN) => None,
        (NONE, x) | (x, NONE) => Some(x),
        _ => Some(if a == b { EVEN } else { ODD }),
    }
}

/// Adds the edge between the two ends.
fn with_edge(table: &Ended) -> Ended {
    let one_more = |state: usize| if state == ODD { EVEN } else { ODD };
    let mut out = [NEVER; 16];
    for u in 0..4 {
        for v in 0..4 {
            let to = match (u, v) {
                (IN, IN) => continue,
                (IN, v) => 4 * IN + one_more(v),
                (u, IN) => 4 * one_more(u) + IN,
                _ => 4 * u + v,
            };
            out[to] = out[to].max(table[4 * u + v]);
        }
    }
    out
}

/// Two pieces with the same root.
fn at_root(a: &Rooted, b: &Rooted) -> Rooted {
    let mut out = [NEVER; 4];
    for x in 0..4 {
        for y in 0..4 {
            if let Some(s) = merge(x, y) {
                out[s] = out[s].max(a[x] + b[y]);
            }
        }
    }
    out
}

/// A piece with ends u and w, and a rooted piece at w. Afterwards w is finished and u is the root.
fn hang(piece: &Ended, at_w: &Rooted) -> Rooted {
    let mut out = [NEVER; 4];
    for u in 0..4 {
        for (w, x) in (0..4).flat_map(|w| (0..4).map(move |x| (w, x))) {
            if let Some(s) = merge(w, x).filter(|&s| s != EVEN) {
                out[u] = out[u].max(piece[4 * u + w] + at_w[x] + WEIGHT[s]);
            }
        }
    }
    out
}

/// A rooted piece at the second end, which stays an end.
fn load(chain: &Ended, at_w: &Rooted) -> Ended {
    let mut out = [NEVER; 16];
    for u in 0..4 {
        for (w, x) in (0..4).flat_map(|w| (0..4).map(move |x| (w, x))) {
            if let Some(s) = merge(w, x) {
                out[4 * u + s] = out[4 * u + s].max(chain[4 * u + w] + at_w[x]);
            }
        }
    }
    out
}

/// A chain from u to w and an edge piece from w to v. Afterwards w is finished.
fn extend(chain: &Ended, piece: &Ended) -> Ended {
    let mut out = [NEVER; 16];
    for (w, x) in (0..4).flat_map(|w| (0..4).map(move |x| (w, x))) {
        let Some(s) = merge(w, x).filter(|&s| s != EVEN) else { continue };
        for u in 0..4 {
            for v in 0..4 {
                out[4 * u + v] = out[4 * u + v].max(chain[4 * u + w] + piece[4 * x + v] + WEIGHT[s]);
            }
        }
    }
    out
}

/// The best weight of a whole connected graph.
fn finish(table: &Rooted) -> i32 {
    [IN, NONE, ODD].iter().map(|&s| table[s] + WEIGHT[s]).max().unwrap()
}

/// Tables such that none is at least another one everywhere, with the round in which each came.
struct Tables<const K: usize>(Vec<([i32; K], usize)>);

impl<const K: usize> Tables<K> {
    fn covers(&self, table: &[i32; K]) -> bool {
        self.0.iter().any(|(t, _)| t.iter().zip(table).all(|(a, b)| a <= b))
    }

    fn add(&mut self, table: [i32; K], round: usize) {
        let table = clip(table);
        if !self.covers(&table) {
            self.0.retain(|(t, _)| !table.iter().zip(t).all(|(a, b)| a <= b));
            self.0.push((table, round));
        }
    }
}

/// The smallest pieces: a single root, and an edge.
fn start() -> (Rooted, Ended) {
    let mut free = [NEVER; 16];
    for u in [IN, NONE] {
        for v in [IN, NONE] {
            free[4 * u + v] = 0;
        }
    }
    ([0, 0, NEVER, NEVER], with_edge(&free))
}

/// Calls the functions for every result of joining listed pieces of which at least one satisfies
/// `new`. Chains consist of at least one edge piece; a chain of two or more can be closed by an edge.
fn join_all(
    lists: (&[(Rooted, usize)], &[(Ended, usize)], &[(Ended, usize)]),
    new: impl Fn(usize) -> bool,
    mut rooted: impl FnMut(Rooted),
    mut chain: impl FnMut(Ended),
) {
    let (roots, pieces, chains) = lists;
    for (a, i) in roots {
        roots.iter().filter(|(_, j)| new(*i) || new(*j)).for_each(|(b, _)| rooted(at_root(a, b)));
        pieces.iter().filter(|(_, j)| new(*i) || new(*j)).for_each(|(p, _)| rooted(hang(p, a)));
    }
    let mut seen: HashSet<Ended> = HashSet::new();
    let mut loaded: HashSet<(Ended, bool)> = HashSet::new();
    for (c, i) in chains {
        for (r, j) in roots {
            let (table, is_new) = (load(c, r), new(*i) || new(*j));
            if !loaded.insert((table, is_new)) {
                continue;
            }
            for (p, _) in pieces.iter().filter(|(_, k)| is_new || new(*k)) {
                let table = clip(extend(&table, p));
                if seen.insert(table) {
                    chain(table);
                }
            }
        }
    }
}

/// Compares the tables with the definition on random outerplanar graphs with at most 15 vertices.
fn compare_with_definition(graphs: usize) {
    let mut seed = 1u64;
    let mut random = move |k: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed >> 20) as usize % k
    };
    let mut edges = Vec::new();
    for _ in 0..graphs {
        edges.clear();
        let mut n = 1;
        let table = random_rooted(0, 3, &mut n, &mut edges, &mut random);
        if n > 15 {
            continue;
        }
        let mut rows = vec![0u32; n];
        for &(u, v) in &edges {
            rows[u] |= 1 << v;
            rows[v] |= 1 << u;
        }
        let is_odd = |s: u32| (0..n).all(|v| {
            let k = (rows[v] & s).count_ones();
            if s >> v & 1 == 1 { k == 0 } else { k == 0 || k % 2 == 1 }
        });
        let best = (0..1u32 << n).filter(|&s| is_odd(s)).map(|s| s.count_ones() as i32).max().unwrap();
        assert_eq!(finish(&table), 7 * best - n as i32, "{edges:?}");
    }
}

type Edges = Vec<(usize, usize)>;

fn random_rooted(root: usize, depth: usize, n: &mut usize, edges: &mut Edges, random: &mut impl FnMut(usize) -> usize) -> Rooted {
    let mut table = start().0;
    if depth > 0 {
        for _ in 0..random(3) {
            let w = *n;
            *n += 1;
            let piece = random_piece(root, w, depth - 1, n, edges, random);
            let at_w = random_rooted(w, depth - 1, n, edges, random);
            table = at_root(&table, &hang(&piece, &at_w));
        }
    }
    table
}

fn random_piece(u: usize, v: usize, depth: usize, n: &mut usize, edges: &mut Edges, random: &mut impl FnMut(usize) -> usize) -> Ended {
    edges.push((u, v));
    if depth == 0 || random(3) == 0 {
        return start().1;
    }
    let mut chain: Option<Ended> = None;
    let mut from = u;
    for _ in 0..1 + random(2) {
        let w = *n;
        *n += 1;
        let piece = random_piece(from, w, depth - 1, n, edges, random);
        let at_w = random_rooted(w, depth - 1, n, edges, random);
        chain = Some(load(&chain.map_or(piece, |c| extend(&c, &piece)), &at_w));
        from = w;
    }
    let last = random_piece(from, v, depth - 1, n, edges, random);
    with_edge(&extend(&chain.unwrap(), &last))
}

fn main() {
    compare_with_definition(20_000);
    println!("The tables agree with the definition on random graphs.");

    let (root, edge) = start();
    let (mut roots, mut pieces, mut chains) = (Tables(vec![]), Tables(vec![]), Tables(vec![]));
    roots.add(root, 0);
    pieces.add(edge, 0);
    chains.add(edge, 0);
    for round in 1.. {
        let old = (roots.0.clone(), pieces.0.clone(), chains.0.clone());
        join_all((&old.0, &old.1, &old.2), |i| i + 1 == round, |t| roots.add(t, round), |t| {
            chains.add(t, round);
            pieces.add(with_edge(&t), round);
            chains.add(with_edge(&t), round);
        });
        println!("Round {round}: {} rooted pieces, {} edge pieces, {} chains", roots.0.len(), pieces.0.len(), chains.0.len());
        if [&old.1, &old.2].iter().zip([&pieces.0, &chains.0]).all(|(a, b)| *a == b) && old.0 == roots.0 {
            break;
        }
    }

    // The proof uses only this part: nothing outside the list can be made from it.
    let (mut results, mut missing) = (0u64, 0u64);
    let mut count = |covered: bool| {
        results += 1;
        missing += u64::from(!covered);
    };
    count(roots.covers(&root));
    count(pieces.covers(&edge) && chains.covers(&edge));
    let count = std::cell::RefCell::new(count);
    join_all((&roots.0, &pieces.0, &chains.0), |_| true, |t| (count.borrow_mut())(roots.covers(&t)), |t| {
        (count.borrow_mut())(chains.covers(&t));
        let closed = with_edge(&t);
        (count.borrow_mut())(pieces.covers(&closed) && chains.covers(&closed));
    });
    drop(count);
    let worst = roots.0.iter().map(|(t, _)| finish(t)).min().unwrap();
    println!("{results} results checked, {missing} not covered by the list, smallest weight of a whole graph {worst}");
    assert!(missing == 0 && worst >= 0, "no proof");
    println!("Every outerplanar graph with n vertices has an odd independent set of at least n / 7 vertices.");
}
