//! Compares the widths with textbook recurrences over all subsets, partitions or edge sets, which
//! share no code with the searches.

use super::super::functor::named_graph;
use super::*;
use crate::builders::Rng;
use std::collections::HashMap;

/// Neighbors as bit masks.
type Masks = [u32];

fn random(n: usize, p: f64, rng: &mut Rng) -> Structure {
    let pairs = (0..n).flat_map(|u| (u + 1..n).map(move |v| (u, v)));
    Structure::simple(n, pairs.filter(|_| rng.next_f64() < p).collect::<Vec<_>>())
}

fn random_tree(n: usize, rng: &mut Rng) -> Structure {
    Structure::simple(n, (1..n).map(|v| (rng.next_usize(v), v)).collect::<Vec<_>>())
}

fn grid(a: usize, b: usize) -> Structure {
    let across = (0..a * b).filter(|i| i % b + 1 < b).map(|i| (i, i + 1));
    Structure::simple(a * b, across.chain((0..(a - 1) * b).map(|i| (i, i + b))))
}

fn cube(d: usize) -> Structure {
    Structure::simple(
        1 << d,
        (0..1 << d).flat_map(|v| (0..d).map(move |i| (v, v ^ 1 << i))).filter(|e| e.0 < e.1),
    )
}

fn masks(s: &Structure) -> Vec<u32> {
    s.masks().unwrap().into_iter().map(|m| m as u32).collect()
}

fn members(set: u32) -> impl Iterator<Item = usize> {
    (0..32).filter(move |v| set >> v & 1 == 1)
}

fn cut_edges(g: &Masks, set: u32) -> u32 {
    members(set).map(|v| (g[v] & !set).count_ones()).sum()
}

/// Rank over GF(2) from its definition: 2^rank sums of rows are different.
fn cut_rank(g: &Masks, set: u32) -> u32 {
    let mut sums = vec![0u32];
    for v in members(set) {
        let row = g[v] & !set;
        if !sums.contains(&row) {
            sums.extend(sums.clone().into_iter().map(|x| x ^ row));
        }
    }
    sums.len().trailing_zeros()
}

/// Least largest cost over all orders, where placing `v` after `placed` costs `price(placed, v)`.
fn best_order(n: usize, price: impl Fn(u32, usize) -> u32) -> u32 {
    let mut best = vec![0; 1 << n];
    for set in 1..1u32 << n {
        let costs = members(set).map(|v| best[(set & !(1 << v)) as usize].max(price(set & !(1 << v), v)));
        best[set as usize] = costs.min().unwrap();
    }
    best[(1 << n) - 1]
}

/// Least largest price of a set over all binary trees with these leaves.
fn best_tree(n: usize, price: impl Fn(u32) -> u32) -> u32 {
    let mut best = vec![0; 1 << n];
    for set in 1..1u32 << n {
        let mut split = u32::MAX;
        let mut part = (set - 1) & set;
        while part != 0 {
            split = split.min(best[part as usize].max(best[(set & !part) as usize]));
            part = (part - 1) & set;
        }
        best[set as usize] = price(set).max(if split == u32::MAX { 0 } else { split });
    }
    best[(1 << n) - 1]
}

/// The bag of `v` after `placed`: `v` and all vertices that it reaches through `placed`.
fn bag(g: &Masks, placed: u32, v: usize) -> u32 {
    let mut reached = 1u32 << v;
    loop {
        let through = reached & (placed | 1 << v);
        let next = members(through).fold(reached, |acc, u| acc | g[u]);
        if next == reached {
            return reached & !placed;
        }
        reached = next;
    }
}

fn independence(g: &Masks, set: u32) -> u32 {
    let Some(v) = members(set).next() else { return 0 };
    independence(g, set & !(1 << v)).max(1 + independence(g, set & !(1 << v) & !g[v]))
}

fn distances(g: &Masks) -> Vec<Vec<u32>> {
    let n = g.len();
    let mut d: Vec<Vec<u32>> = (0..n)
        .map(|u| {
            (0..n)
                .map(|v| {
                    if u == v {
                        0
                    } else if g[u] >> v & 1 == 1 {
                        1
                    } else {
                        0
                    }
                })
                .collect()
        })
        .collect();
    // Zero stands for "not reached", as the vertices of a bag are always connected.
    for w in 0..n {
        for u in 0..n {
            for v in 0..n {
                if u != v && d[u][w] > 0 && d[w][v] > 0 && (d[u][v] == 0 || d[u][w] + d[w][v] < d[u][v]) {
                    d[u][v] = d[u][w] + d[w][v];
                }
            }
        }
    }
    d
}

fn naive_treedepth(g: &Masks, set: u32, known: &mut HashMap<u32, u32>) -> u32 {
    let Some(first) = members(set).next() else { return 0 };
    if let Some(&depth) = known.get(&set) {
        return depth;
    }
    let mut part = 1u32 << first;
    while members(part).any(|v| g[v] & set & !part != 0) {
        part = members(part).fold(part, |acc, v| acc | g[v] & set);
    }
    let depth = if part != set {
        naive_treedepth(g, part, known).max(naive_treedepth(g, set & !part, known))
    } else {
        1 + members(set).map(|v| naive_treedepth(g, set & !(1 << v), known)).min().unwrap()
    };
    known.insert(set, depth);
    depth
}

/// Whether the places after `order` can be filled so that no edge is longer than `limit`.
fn fits_bandwidth(g: &Masks, order: &mut Vec<usize>, limit: usize) -> bool {
    let at = order.len();
    let placed = order.iter().fold(0u32, |acc, &v| acc | 1 << v);
    if at > limit && g[order[at - limit - 1]] & !placed != 0 {
        return false;
    }
    at == g.len()
        || (0..g.len()).any(|v| {
            placed >> v & 1 == 0 && {
                order.push(v);
                let ok = fits_bandwidth(g, order, limit);
                order.pop();
                ok
            }
        })
}

/// Least largest red degree on the way from this partition to a single part.
fn naive_twin_width(g: &Masks, parts: &[u32], known: &mut HashMap<Vec<u32>, u32>) -> u32 {
    if let Some(&width) = known.get(parts) {
        return width;
    }
    let mixed = |a: u32, b: u32| {
        let edges: u32 = members(a).map(|v| (g[v] & b).count_ones()).sum();
        a != b && edges != 0 && edges != a.count_ones() * b.count_ones()
    };
    let red = parts.iter().map(|&a| parts.iter().filter(|&&b| mixed(a, b)).count() as u32).max().unwrap();
    let mut rest = u32::MAX;
    for i in 0..parts.len() {
        for j in 0..i {
            let mut next: Vec<u32> = parts.to_vec();
            next[j] |= next.remove(i);
            next.sort_unstable();
            rest = rest.min(naive_twin_width(g, &next, known));
        }
    }
    let width = red.max(if parts.len() == 1 { 0 } else { rest });
    known.insert(parts.to_vec(), width);
    width
}

fn naive_branchwidth(s: &Structure) -> u32 {
    let ends: Vec<u32> = s.cells.iter().map(|c| 1 << c.ends[0] | 1 << c.ends[1]).collect();
    if ends.len() < 2 {
        return 0;
    }
    let span = |set: u32| members(set).fold(0, |acc, e| acc | ends[e]);
    let all = !0 >> (32 - ends.len());
    best_tree(ends.len(), |set| (span(set) & span(all & !set)).count_ones())
}

fn width(name: &str, s: &Structure) -> u32 {
    let p = PARAMETERS.iter().find(|p| p.name == name).unwrap();
    match (p.eval)(s, &[]) {
        Value::Num(x) => x as u32,
        other => panic!("{name}: {other:?}"),
    }
}

fn check(name: &str, s: &Structure, want: u32) {
    assert_eq!(
        width(name, s),
        want,
        "{name} of n={} {:?}",
        s.n,
        s.cells.iter().map(|c| &c.ends).collect::<Vec<_>>()
    );
}

/// Unoptimized builds check fewer and smaller graphs.
fn sizes(debug: (usize, usize), release: (usize, usize)) -> impl Iterator<Item = (usize, f64)> {
    let (count, n) = if cfg!(debug_assertions) { debug } else { release };
    (0..count).map(move |i| (8 + i % (n - 7), [0.2, 0.35, 0.5, 0.65, 0.8][i % 5]))
}

#[test]
fn linear_layouts_match_all_orders() {
    let mut rng = Rng::new(41);
    for (n, p) in sizes((15, 9), (300, 11)) {
        let s = random(n, p, &mut rng);
        let g = &masks(&s)[..];
        let border = |set: u32| members(set).filter(|&v| g[v] & !set != 0).count() as u32;
        check("pathwidth", &s, best_order(n, |set, v| border(set | 1 << v)));
        check("cutwidth", &s, best_order(n, |set, v| cut_edges(g, set | 1 << v)));
        check("linear_rank_width", &s, best_order(n, |set, v| cut_rank(g, set | 1 << v)));
    }
}

#[test]
fn decompositions_match_all_elimination_orders() {
    let mut rng = Rng::new(42);
    for (n, p) in sizes((15, 9), (300, 11)) {
        let s = random(n, p, &mut rng);
        let g = &masks(&s)[..];
        let far = distances(g);
        let diameter = |set: u32| {
            members(set).flat_map(|u| members(set).map(move |v| (u, v))).map(|(u, v)| far[u][v]).max()
        };
        check("treewidth", &s, best_order(n, |set, v| bag(g, set, v).count_ones() - 1));
        check("tree_length", &s, best_order(n, |set, v| diameter(bag(g, set, v)).unwrap()));
        check("tree_independence_number", &s, best_order(n, |set, v| independence(g, bag(g, set, v))));
        check("treedepth", &s, naive_treedepth(g, (1 << n) - 1, &mut HashMap::new()));
    }
}

#[test]
fn tree_layouts_match_all_trees() {
    let mut rng = Rng::new(43);
    for (n, p) in sizes((10, 8), (100, 11)) {
        let s = random(n, p, &mut rng);
        let g = &masks(&s)[..];
        check("carving_width", &s, best_tree(n, |set| cut_edges(g, set)));
        check("rank_width", &s, best_tree(n, |set| cut_rank(g, set)));
    }
}

#[test]
fn branchwidth_matches_all_trees_of_edges() {
    let mut rng = Rng::new(44);
    let (count, most) = if cfg!(debug_assertions) { (5, 10) } else { (60, 14) };
    let mut done = 0;
    while done < count {
        // Dense graphs without many edges are small, so mix sizes.
        let n = 5 + done % 6;
        let s = random(n, 14.0 / (n * (n - 1) / 2) as f64, &mut rng);
        if s.cells.len() <= most {
            check("branchwidth", &s, naive_branchwidth(&s));
            done += 1;
        }
    }
}

#[test]
fn bandwidth_and_twin_width_match_all_ways() {
    let mut rng = Rng::new(45);
    for (n, p) in sizes((4, 8), (60, 9)) {
        let s = random(n, p, &mut rng);
        let g = &masks(&s)[..];
        // The largest over the components, as for the other widths.
        let bandwidth = |part: &Vec<usize>| {
            let inner = masks(&s.induced(part));
            (0..).find(|&k| fits_bandwidth(&inner, &mut Vec::new(), k)).unwrap() as u32
        };
        check("bandwidth", &s, s.components().iter().map(bandwidth).max().unwrap());
        let singles: Vec<u32> = (0..n).map(|v| 1 << v).collect();
        check("twin_width", &s, naive_twin_width(g, &singles, &mut HashMap::new()));
    }
}

#[test]
fn known_values() {
    let names = [
        "treewidth",
        "pathwidth",
        "treedepth",
        "branchwidth",
        "carving_width",
        "cutwidth",
        "bandwidth",
        "rank_width",
        "linear_rank_width",
        "twin_width",
        "tree_length",
        "tree_independence_number",
    ];
    let named = |name: &str| named_graph(name).unwrap();
    let paley = |q: usize| {
        let square = |d: usize| (1..q).any(|x| x * x % q == d);
        Structure::simple(
            q,
            (0..q)
                .flat_map(|u| (u + 1..q).map(move |v| (u, v)))
                .filter(|e| square(e.1 - e.0))
                .collect::<Vec<_>>(),
        )
    };
    for (s, want) in [
        (named("K1"), [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]),
        (named("K8"), [7, 7, 8, 6, 15, 16, 7, 1, 1, 0, 1, 1]),
        (named("K4_5"), [4, 4, 5, 4, 10, 10, 6, 1, 1, 0, 2, 4]),
        (named("P10"), [1, 1, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]),
        (named("C12"), [2, 2, 5, 2, 2, 2, 2, 2, 2, 2, 4, 2]),
        (named("Petersen"), [4, 5, 6, 4, 5, 6, 5, 3, 4, 4, 2, 3]),
        (cube(3), [3, 4, 5, 4, 4, 5, 4, 2, 3, 2, 2, 3]),
        (grid(3, 3), [3, 3, 5, 3, 4, 4, 3, 2, 3, 2, 2, 2]),
    ] {
        for (name, want) in names.iter().zip(want) {
            check(name, &s, want);
        }
    }
    check("twin_width", &paley(13), 6);
    check("twin_width", &paley(17), 8);
    check("treewidth", &cube(4), 6);
    check("pathwidth", &cube(4), 7);
    check("rank_width", &grid(4, 4), 3);
    check("branchwidth", &grid(5, 5), 5);
}

#[test]
fn trees_match_the_search_for_all_graphs() {
    let mut rng = Rng::new(46);
    for i in 0..if cfg!(debug_assertions) { 40 } else { 400 } {
        let s = random_tree(4 + i % 14, &mut rng);
        let nbrs = s.neighbors();
        let rows = rows_of::<1>(&nbrs);
        let (width, order) = forest::pathwidth(&nbrs, i % s.n);
        assert_eq!(width, linear_width(&rows, &mut Border::new(&rows), 0).unwrap().0, "{nbrs:?}");
        assert_eq!(layout_width(&s, &order), width);
        assert_eq!(width, linear_width(&rows, &mut CutRank::new(&rows), 0).unwrap().0, "{nbrs:?}");
        assert_eq!(forest::treedepth(&nbrs, i % s.n), shrink::treedepth(&rows, 1).unwrap(), "{nbrs:?}");
    }
}

/// Most vertices before a gap that have a neighbor after it.
fn layout_width(s: &Structure, order: &[usize]) -> u32 {
    let nbrs = s.neighbors();
    let mut place = vec![usize::MAX; s.n];
    order.iter().enumerate().for_each(|(i, &v)| place[v] = i);
    assert!(order.len() == s.n && !place.contains(&usize::MAX));
    let last: Vec<usize> =
        order.iter().map(|&v| nbrs[v].iter().map(|&u| place[u]).max().unwrap_or(0)).collect();
    (0..s.n).map(|gap| (0..=gap).filter(|&i| last[i] > gap).count() as u32).max().unwrap_or(0)
}

/// Most neighbors that a vertex has when it is eliminated, on plain sets.
fn elimination_width(s: &Structure, order: &[usize]) -> u32 {
    let mut nbrs: Vec<std::collections::BTreeSet<usize>> =
        s.neighbors().into_iter().map(|r| r.into_iter().collect()).collect();
    let mut left: std::collections::BTreeSet<usize> = (0..s.n).collect();
    let mut width = 0;
    for &v in order {
        assert!(left.remove(&v));
        let bag = std::mem::take(&mut nbrs[v]);
        width = width.max(bag.len() as u32);
        for &u in &bag {
            nbrs[u].extend(bag.iter().filter(|&&w| w != u));
            nbrs[u].remove(&v);
        }
    }
    assert!(left.is_empty());
    width
}

#[test]
fn orders_have_the_width_they_claim() {
    let mut rng = Rng::new(47);
    let mut graphs: Vec<Structure> =
        (0..30).map(|i| random(6 + i % 12, 0.15 + 0.1 * (i % 7) as f64, &mut rng)).collect();
    graphs.extend([grid(5, 5), grid(4, 50), cube(4), Structure::empty(Kind::Simple, 3)]);
    // Two triangles and a square in a row that share single vertices.
    graphs.push(Structure::simple(
        8,
        [(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (2, 4), (4, 5), (5, 6), (6, 7), (4, 7)],
    ));
    for s in &graphs {
        let (width, order) = treewidth_order(s).unwrap();
        assert_eq!(elimination_width(s, &order), width, "{s:?}");
        let (width, order) = pathwidth_order(s).unwrap();
        assert_eq!(layout_width(s, &order), width, "{s:?}");
    }
}

#[test]
fn large_sparse_graphs() {
    let mut rng = Rng::new(48);
    let n = if cfg!(debug_assertions) { 400 } else { 2000 };
    let path = Structure::simple(n, (1..n).map(|v| (v - 1, v)));
    let tree = random_tree(n, &mut rng);
    for name in ["treewidth", "pathwidth", "tree_independence_number"] {
        check(name, &path, 1);
    }
    check("treedepth", &path, usize::BITS - n.leading_zeros());
    check("treewidth", &tree, 1);
    let (width, order) = pathwidth_order(&tree).unwrap();
    assert_eq!(layout_width(&tree, &order), width);
    check("treewidth", &grid(4, 50), 4);
    check("pathwidth", &grid(4, 50), 4);
}

#[test]
fn cheapest_order_minimizes_the_sum() {
    let mut rng = Rng::new(49);
    for n in 0..8 {
        // Arcs v -> u with weights. A vertex pays for its arcs into the set before it.
        let arcs: Vec<Vec<u64>> =
            (0..n).map(|v| (0..n).map(|u| if u == v { 0 } else { rng.next_u64() % 3 }).collect()).collect();
        let price =
            |placed: u64, v: usize| (0..n).filter(|u| placed >> u & 1 == 1).map(|u| arcs[v][u]).sum::<u64>();
        // Of every two vertices one comes first.
        let ahead = |rest: u64| {
            let rest = || (0..n).filter(move |v| rest >> v & 1 == 1);
            rest()
                .flat_map(|v| rest().filter(move |&u| u < v).map(move |u| (u, v)))
                .map(|(u, v)| arcs[u][v].min(arcs[v][u]))
                .sum()
        };
        let mut best = vec![0; 1 << n];
        for set in 1..1u64 << n {
            let costs = (0..n)
                .filter(|v| set >> v & 1 == 1)
                .map(|v| best[(set ^ 1 << v) as usize] + price(set ^ 1 << v, v));
            best[set as usize] = costs.min().unwrap();
        }
        for (cost, order) in
            [cheapest_order(n, price, |_| 0).unwrap(), cheapest_order(n, price, ahead).unwrap()]
        {
            assert_eq!(cost, best[(1 << n) - 1]);
            let mut placed = 0;
            let total: u64 = order.iter().map(|&v| (price(placed, v), placed |= 1 << v).0).sum();
            assert_eq!((total, placed), (cost, (1 << n) - 1));
        }
    }
}
