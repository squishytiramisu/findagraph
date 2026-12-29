//! The graphs of docs/minimally-tough-graphs.md, checked without using the proof.

/// Adjacency of the circulant graph with 6a - 1 vertices and distances a, 2a + 1, ..., 3a - 1.
fn family(a: usize) -> Vec<u128> {
    let n = 6 * a - 1;
    let row = |v: usize| std::iter::once(a).chain(2 * a + 1..3 * a).fold(0u128, |r, x| r | 1 << ((v + x) % n) | 1 << ((v + n - x) % n));
    (0..n).map(row).collect()
}

/// The number of components with one vertex and with more.
fn components(set: u128, rows: &[u128]) -> (u32, u32) {
    let (mut single, mut larger, mut rest) = (0, 0, set);
    while rest != 0 {
        let mut part = rest & rest.wrapping_neg();
        let mut to_do = part;
        while to_do != 0 {
            let new = rows[to_do.trailing_zeros() as usize] & rest & !part;
            part |= new;
            to_do = to_do & (to_do - 1) | new;
        }
        rest &= !part;
        if part.count_ones() == 1 { single += 1 } else { larger += 1 }
    }
    (single, larger)
}

/// Calls `f` for one set of each class of sets of n cyclic positions under rotation.
fn necklaces(n: usize, at: usize, period: usize, set: u128, f: &mut impl FnMut(u128)) {
    if at > n {
        if n % period == 0 {
            f(set);
        }
        return;
    }
    let bit = if at > period { set >> (at - 1 - period) & 1 } else { 0 };
    necklaces(n, at + 1, period, set | bit << (at - 1), f);
    if bit == 0 {
        necklaces(n, at + 1, at, set | 1 << (at - 1), f);
    }
}

/// Toughness of the graph with every vertex doubled. Deleting one of two copies never helps, so only
/// the vertices of which both copies are left matter. A single vertex gives two components.
fn doubled_toughness(rows: &[u128]) -> (u32, u32) {
    let n = rows.len();
    let mut best = (u32::MAX, 1);
    necklaces(n, 1, 1, 0, &mut |left| {
        let (single, larger) = components(left, rows);
        let (removed, parts) = (2 * (n as u32 - left.count_ones()), 2 * single + larger);
        if parts >= 2 && u64::from(removed) * u64::from(best.1) < u64::from(best.0) * u64::from(parts) {
            best = (removed, parts);
        }
    });
    best
}

/// For every edge of the doubled graph, a set of deleted vertices that shows that it is needed.
fn every_edge_is_needed(a: usize) {
    let (rows, n) = (family(a), 6 * a - 1);
    let copies: Vec<(usize, usize)> = (0..n).flat_map(|v| [(v, 0), (v, 1)]).collect();
    for distance in std::iter::once(a).chain(2 * a + 1..3 * a) {
        let k = if distance == a { 1 } else { distance - 2 * a };
        let (u, w) = if distance == a { (1, a + 1) } else { (0, distance) };
        let mut inside: Vec<usize> = vec![0, 2 * a, k];
        inside.extend((1..a).filter(|&m| m != k).map(|m| a + m));
        assert_eq!(inside.len(), a + 1);
        assert!((u + distance) % n == w && rows[u] >> w & 1 == 1);
        // Delete the edge between the first copies of u and w, and all vertices that are not left.
        let left: Vec<_> = copies.iter().copied().filter(|&(v, c)| inside.contains(&v) || (v, c) == (w, 0)).collect();
        let joined = |p: (usize, usize), q: (usize, usize)| {
            let deleted = [(u, 0), (w, 0)];
            rows[p.0] >> q.0 & 1 == 1 && !(deleted.contains(&p) && deleted.contains(&q))
        };
        let mut part: Vec<usize> = (0..left.len()).collect();
        for i in 0..left.len() {
            for j in 0..i {
                if joined(left[i], left[j]) {
                    let (from, to) = (part[i], part[j]);
                    part.iter_mut().filter(|p| **p == from).for_each(|p| *p = to);
                }
            }
        }
        part.sort_unstable();
        part.dedup();
        assert!((2 * n - left.len()) * (a + 1) < (5 * a - 2) * part.len(), "a = {a}, distance {distance}");
    }
}

fn check(a: usize) {
    let (removed, parts) = doubled_toughness(&family(a));
    assert_eq!(removed as usize * (a + 1), (5 * a - 2) * parts as usize, "a = {a}");
}

#[test]
fn toughness_by_all_sets() {
    check(4);
    let (removed, parts) = doubled_toughness(&family(3));
    assert_eq!((7 * removed, parts > 0), (22 * parts, true));
}

/// Slow without optimisation: `cargo test --release --test tough_family -- --ignored`.
#[test]
#[ignore]
fn toughness_by_all_sets_for_larger_graphs() {
    check(5);
    check(6);
}

#[test]
fn edges() {
    (4..=20).for_each(every_edge_is_needed);
}
