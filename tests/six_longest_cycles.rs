//! The graph of docs/six-longest-cycles.md, checked from the definition.

/// The 34 vertices of degree 3 and 2 of degree 4 are joined by paths with these numbers of edges.
const PATHS: [(usize, usize, usize); 55] = [
    (0, 2, 3), (0, 16, 16), (0, 28, 1), (1, 3, 3), (1, 17, 16), (1, 29, 1), (2, 18, 16), (2, 26, 1), (3, 19, 16),
    (3, 27, 1), (4, 6, 4), (4, 20, 15), (4, 28, 1), (5, 7, 4), (5, 21, 15), (5, 29, 1), (6, 24, 16), (6, 32, 1),
    (7, 25, 16), (7, 33, 1), (8, 14, 1), (8, 20, 1), (8, 26, 9), (9, 15, 1), (9, 21, 1), (9, 27, 9), (10, 14, 17),
    (10, 16, 1), (10, 30, 1), (11, 15, 17), (11, 17, 1), (11, 31, 1), (12, 14, 2), (12, 22, 1), (12, 30, 17),
    (13, 15, 2), (13, 23, 1), (13, 31, 17), (16, 18, 1), (17, 19, 1), (18, 19, 94), (20, 24, 3), (21, 25, 3),
    (22, 23, 136), (22, 24, 1), (23, 25, 1), (26, 34, 8), (27, 35, 8), (28, 34, 27), (29, 35, 27), (30, 34, 3),
    (31, 35, 3), (32, 33, 118), (32, 34, 9), (33, 35, 9),
];

/// Goes on from `at` along vertices above the first one, and keeps the longest closed walks without
/// repetition: their length, and their branch vertices (low 36 bits) and paths (high bits).
fn extend(first: usize, at: usize, used: u128, length: usize, best: &mut (usize, Vec<u128>)) {
    for (i, &(a, b, edges)) in PATHS.iter().enumerate() {
        let path = 1u128 << (36 + i);
        if (a != at && b != at) || used & path != 0 {
            continue;
        }
        let (to, used, length) = (a + b - at, used | path, length + edges);
        if to == first {
            if length > best.0 {
                *best = (length, Vec::new());
            }
            if length == best.0 && !best.1.contains(&used) {
                best.1.push(used);
            }
        } else if to > first && used >> to & 1 == 0 {
            extend(first, to, used | 1 << to, length, best);
        }
    }
}

/// The fewest of the sets whose intersection is empty.
fn fewest_disjoint(sets: &[u128], common: u128, from: usize, chosen: usize, best: &mut usize) {
    if common == 0 {
        *best = chosen.min(*best);
    } else if chosen + 1 < *best {
        for i in from..sets.len() {
            fewest_disjoint(sets, common & sets[i], i + 1, chosen + 1, best);
        }
    }
}

#[test]
fn six_longest_cycles_without_a_common_vertex() {
    let inner: usize = PATHS.iter().map(|p| p.2 - 1).sum();
    assert_eq!((36 + inner, 55 + inner), (681, 700));

    let degree = |v: usize| PATHS.iter().filter(|p| p.0 == v || p.1 == v).count();
    assert_eq!([3, 4].map(|d| (0..36).filter(|&v| degree(v) == d).count()), [34, 2]);

    // The graph stays connected without any one branch vertex, so no path between two of them is a
    // bridge, and the whole graph is 2-connected.
    for gone in 0..36 {
        let mut seen = 1u64 << usize::from(gone == 0);
        for _ in 0..36 {
            for &(a, b, _) in PATHS.iter().filter(|p| p.0 != gone && p.1 != gone) {
                if seen >> a & 1 == 1 || seen >> b & 1 == 1 {
                    seen |= 1 << a | 1 << b;
                }
            }
        }
        assert_eq!(seen.count_ones(), 35);
    }

    let mut best = (0, Vec::new());
    for first in 0..36 {
        extend(first, first, 1 << first, 0, &mut best);
    }
    assert_eq!((best.0, best.1.len()), (488, 18));

    // Two cycles share an inner vertex of a path only if they share its ends.
    let vertices: Vec<u128> = best.1.iter().map(|used| used & ((1 << 36) - 1)).collect();
    let mut fewest = usize::MAX;
    fewest_disjoint(&vertices, (1 << 36) - 1, 0, 0, &mut fewest);
    assert_eq!(fewest, 6);
}
