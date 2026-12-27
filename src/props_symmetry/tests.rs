use super::*;
use crate::bits::Wide;
use crate::builders::Rng;

fn by<B: Bits>(n: usize, adjacent: impl Fn(usize, usize) -> bool) -> Graph<B> {
    let mut g = Graph::empty(n);
    for u in 0..n {
        for v in u + 1..n {
            if adjacent(u, v) {
                g.add_edge(u, v);
            }
        }
    }
    g
}

fn cycle<B: Bits>(n: usize) -> Graph<B> {
    by(n, |u, v| v == u + 1 || (u == 0 && v == n - 1))
}

fn random(n: usize, p: f64, rng: &mut Rng) -> Graph<u128> {
    let mut g = Graph::empty(n);
    for u in 0..n {
        for v in u + 1..n {
            if rng.next_f64() < p {
                g.add_edge(u, v);
            }
        }
    }
    g
}

/// `k` disjoint copies.
fn copies<B: Bits>(h: &Graph<B>, k: usize) -> Graph<B> {
    let s = h.n();
    by(s * k, |u, v| u / s == v / s && h.has_edge(u % s, v % s))
}

fn join_side_by_side(a: &Graph<u128>, b: &Graph<u128>) -> Graph<u128> {
    let s = a.n();
    by(s + b.n(), |u, v| if v < s { a.has_edge(u, v) } else { u >= s && b.has_edge(u - s, v - s) })
}

/// Cycle with chords `i -- i + jumps[i mod len]`.
fn lcf(n: usize, jumps: &[usize]) -> Graph<u128> {
    let mut g = cycle(n);
    for i in 0..n {
        g.add_edge(i, (i + jumps[i % jumps.len()]) % n);
    }
    g
}

fn petersen<B: Bits>() -> Graph<B> {
    let pairs: Vec<u32> = (0u32..32).filter(|s| s.count_ones() == 2).collect();
    by(10, |u, v| pairs[u] & pairs[v] == 0)
}

fn cube(d: usize) -> Graph<u128> {
    by(1 << d, |u, v| (u ^ v).count_ones() == 1)
}

fn shrikhande() -> Graph<u128> {
    by(16, |u, v| {
        let d = ((v / 4 + 4 - u / 4) % 4, (v % 4 + 4 - u % 4) % 4);
        [(0, 1), (0, 3), (1, 0), (3, 0), (1, 1), (3, 3)].contains(&d)
    })
}

fn rook(k: usize) -> Graph<u128> {
    by(k * k, |u, v| u / k == v / k || u % k == v % k)
}

fn holt() -> Graph<u128> {
    let mut g = Graph::empty(27);
    for i in 0..9 {
        for j in 0..3 {
            for d in [1, 8] {
                g.add_edge(i * 3 + j, (4 * i + d) % 9 * 3 + (j + 1) % 3);
            }
        }
    }
    g
}

/// The numbers in the order of [`SYMMETRY_PROPERTIES`], with 1 for true.
fn values<B: Bits>(g: &Graph<B>) -> [f64; 9] {
    let mut out = [0.0; 9];
    for (x, name) in out.iter_mut().zip(SYMMETRY_PROPERTIES) {
        let flag = eval_symmetry_bool(g, name).map(|b| f64::from(u8::from(b)));
        *x = eval_symmetry_num(g, name).or(flag).unwrap();
    }
    out
}

fn permutations(n: usize) -> Vec<Vec<usize>> {
    let mut out = vec![vec![]];
    for i in 0..n {
        out = out
            .iter()
            .flat_map(|p| {
                (0..=i).map(move |at| {
                    let mut q: Vec<usize> = p.clone();
                    q.insert(at, i);
                    q
                })
            })
            .collect();
    }
    out
}

/// Every value from the definition, by trying all permutations.
fn by_definition(g: &Graph<u128>, perms: &[Vec<usize>]) -> [f64; 9] {
    let n = g.n();
    let edges = g.edge_list();
    let group: Vec<_> =
        perms.iter().filter(|p| edges.iter().all(|&(u, v)| g.has_edge(p[u], p[v]))).collect();
    let orbits = |pairs: Vec<(usize, usize)>, ordered: bool| {
        let name = |u: usize, v: usize| if ordered { (u, v) } else { (u.min(v), u.max(v)) };
        let least = |&(u, v): &(usize, usize)| group.iter().map(|p| name(p[u], p[v])).min();
        pairs.iter().filter(|&&(u, v)| least(&(u, v)) == Some(name(u, v))).count()
    };
    let vertex_orbits = orbits((0..n).map(|v| (v, v)).collect(), true);
    let edge_orbits = orbits(edges.clone(), false);
    let arcs = edges.iter().flat_map(|&(u, v)| [(u, v), (v, u)]).collect();
    let pairs = (0..n * n).map(|i| (i / n, i % n)).collect();
    let moved: Vec<u32> = group
        .iter()
        .map(|p| (0..n).filter(|&v| p[v] != v).fold(0, |set, v| set | 1 << v))
        .filter(|&set| set != 0)
        .collect();
    let fixing = (0u32..1 << n)
        .filter(|s| moved.iter().all(|m| m & s != 0))
        .map(u32::count_ones)
        .min()
        .unwrap();
    let flag = |b: bool| f64::from(u8::from(b));
    [
        group.len() as f64,
        vertex_orbits as f64,
        edge_orbits as f64,
        f64::from(fixing),
        flag(group.len() == 1),
        flag(vertex_orbits <= 1),
        flag(edge_orbits <= 1),
        flag(orbits(arcs, true) <= 1),
        flag(n == 0 || g.diameter().is_some_and(|d| orbits(pairs, true) == d + 1)),
    ]
}

#[test]
fn small_graphs_match_all_permutations() {
    for n in 0..=4 {
        let perms = permutations(n);
        let slots: Vec<_> = (0..n).flat_map(|v| (0..v).map(move |u| (u, v))).collect();
        for set in 0u32..1 << slots.len() {
            let mut g = Graph::empty(n);
            for (i, &(u, v)) in slots.iter().enumerate() {
                if set >> i & 1 == 1 {
                    g.add_edge(u, v);
                }
            }
            assert_eq!(values(&g), by_definition(&g, &perms), "{:?}", g.edge_list());
        }
    }
    let mut rng = Rng::new(5);
    for n in [5, 6, 6, 6, 6] {
        let perms = permutations(n);
        for p in [0.2, 0.35, 0.5, 0.65, 0.8].repeat(6) {
            let g = random(n, p, &mut rng);
            assert_eq!(values(&g), by_definition(&g, &perms), "{:?}", g.edge_list());
        }
    }
}

#[test]
fn known_graphs() {
    // Order, vertex orbits, edge orbits, fixing number, then asymmetric, vertex-, edge-, arc- and
    // distance-transitive.
    let known = [
        (petersen(), [120., 1., 1., 3., 0., 1., 1., 1., 1.]),
        // Signed permutations of the coordinates times the translations.
        (cube(4), [384., 1., 1., 3., 0., 1., 1., 1., 1.]),
        // Same distance numbers as the 4x4 rook's graph, but only that one is distance-transitive.
        (shrikhande(), [192., 1., 1., 3., 0., 1., 1., 1., 0.]),
        (rook(4), [1152., 1., 1., 4., 0., 1., 1., 1., 1.]),
        // Vertex- and edge- but not arc-transitive.
        (holt(), [54., 1., 1., 2., 0., 1., 1., 0., 0.]),
        // The Frucht graph: cubic without symmetry.
        (lcf(12, &[7, 10, 8, 2, 5, 10, 2, 5, 10, 7, 4, 2]), [1., 12., 18., 0., 1., 0., 0., 0., 0.]),
    ];
    for (g, expected) in &known {
        assert_eq!(values(g), *expected);
    }
    // The Folkman graph is regular and edge- but not vertex-transitive.
    let folkman = lcf(20, &[5, 13, 13, 5]);
    assert_eq!(values(&folkman)[..3], [3840., 2., 1.]);
    assert_eq!(values(&folkman)[4..], [0., 0., 1., 0., 0.]);
}

fn complete<B: Bits>(n: usize) -> Graph<B> {
    by(n, |_, _| true)
}

/// Both sides of the plane over the integers modulo the prime `q`, joined by incidence.
fn projective_plane(q: usize) -> Graph<u128> {
    let mut points = vec![[0, 0, 1]];
    points.extend((0..q).map(|c| [0, 1, c]));
    points.extend((0..q * q).map(|i| [1, i / q, i % q]));
    let k = points.len();
    by(2 * k, |u, v| {
        u < k && v >= k && (0..3).map(|i| points[u][i] * points[v - k][i]).sum::<usize>() % q == 0
    })
}

#[test]
fn large_orders_are_rounded_once() {
    let order = |n| group_order(&complete::<Wide<4>>(n));
    assert_eq!(order(24), 620_448_401_733_239_439_360_000u128 as f64);
    // The nearest doubles to 100! and 170!; 171! is past the largest double.
    assert_eq!(order(100), 9.332621544394415268169923885626670049e157);
    assert_eq!(order(170), 7.257415615307998967396728211129263114e306);
    assert_eq!(order(171), f64::INFINITY);
}

#[test]
fn copies_and_complements() {
    // k copies of a piece with group order a have a^k k! automorphisms.
    let expected = |a: usize, k: usize| rounded_product([a].repeat(k).into_iter().chain(2..=k));
    let ten = copies(&petersen::<u128>(), 10);
    assert_eq!(values(&ten), [expected(120, 10), 1., 1., 30., 0., 1., 1., 1., 0.]);
    let paths = copies(&by::<u128>(4, |u, v| v == u + 1), 30);
    assert_eq!(values(&paths), [expected(2, 30), 2., 2., 30., 0., 0., 0., 0., 0.]);
    let complement = by::<u128>(120, |u, v| !paths.has_edge(u, v));
    assert_eq!(values(&complement)[..2], [expected(2, 30), 2.]);
    assert_eq!(fixing::fixing_number(&collapse(&complement)), 30);
    // All copies but one of a rigid piece must be fixed.
    let rigid = by::<u128>(7, |u, v| v == u + 1 && v < 6 || (u, v) == (2, 6));
    assert_eq!(values(&copies(&rigid, 9))[..4], [expected(1, 9), 7., 6., 8.]);
    // Same degrees and common neighbors, yet not isomorphic.
    let two = join_side_by_side(&shrikhande(), &rook(4));
    assert_eq!(values(&two)[..4], [192. * 1152., 2., 2., 7.]);
}

#[test]
fn projective_planes() {
    // |PGL(3, q)| times 2 for duality. Four points in general position fix everything.
    for q in [2usize, 3, 5] {
        let g = projective_plane(q);
        let order = 2 * q.pow(3) * (q.pow(3) - 1) * (q * q - 1);
        assert_eq!(group_order(&g), order as f64);
        assert!(is_distance_transitive(&g));
    }
}

/// A browser gives WebAssembly about 1 MB of stack; stay well below.
fn with_small_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new().stack_size(512 << 10).spawn(f).unwrap().join().unwrap();
}

#[test]
fn large_sparse_graphs_need_little_stack() {
    with_small_stack(|| {
        const N: usize = 3000;
        type B = Wide<64>;
        let mut path = Graph::<B>::empty(N);
        (1..N).for_each(|v| {
            path.add_edge(v - 1, v);
        });
        assert_eq!(values(&path), [2., 1500., 1500., 1., 0., 0., 0., 0., 0.]);
        path.add_edge(0, N - 1);
        assert_eq!(values(&path), [6000., 1., 1., 2., 0., 1., 1., 1., 1.]);
        let inf = f64::INFINITY;
        let mut star = Graph::<B>::empty(N);
        assert_eq!(values(&star), [inf, 1., 0., 2999., 0., 1., 1., 1., 0.]);
        (1..N).for_each(|v| {
            star.add_edge(0, v);
        });
        assert_eq!(values(&star), [inf, 2., 1., 2998., 0., 0., 1., 0., 0.]);
        // 1000 legs of length two, then 1000 triangles hanging together at one vertex.
        let mut spider = Graph::<B>::empty(2001);
        (0..1000).for_each(|i| {
            spider.add_edge(0, 2 * i + 1);
            spider.add_edge(2 * i + 1, 2 * i + 2);
        });
        assert_eq!(values(&spider), [inf, 3., 2., 999., 0., 0., 0., 0., 0.]);
        (0..1000).for_each(|i| {
            spider.add_edge(0, 2 * i + 2);
        });
        assert_eq!(values(&spider), [inf, 2., 2., 1000., 0., 0., 0., 0., 0.]);
    });
}

#[test]
fn values_do_not_depend_on_width_or_names() {
    let mut rng = Rng::new(11);
    for i in 0..12 {
        let g = if i % 2 == 0 {
            random(9, 0.3, &mut rng)
        } else {
            copies(&random(4, 0.5, &mut rng), 3)
        };
        let n = g.n();
        let step = (1..n).find(|s| s * s % n == 1 && *s > 1).unwrap_or(n - 1);
        let wide: Graph<Wide<4>> = by(n, |u, v| g.has_edge(u * step % n, v * step % n));
        assert_eq!(values(&wide), values(&g), "{:?}", g.edge_list());
    }
}
