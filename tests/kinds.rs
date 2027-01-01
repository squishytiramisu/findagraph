//! Parameters and searches for the kinds of graphs other than simple ones, checked against direct
//! brute force that follows the definitions.

use findagraph::graph::builders::Rng;
use findagraph::cat::kind_search::{find_structure, KindQuery};
use findagraph::cat::parameter::{Applied, Value};
use findagraph::cat::structure::{Cell, Kind, Structure};
use findagraph::cat::{evaluate, parameters};
use findagraph::query::formula::{eval_formula, parse_formula_for};
use std::process::Command;

fn value(s: &Structure, name: &str) -> Value {
    evaluate(s, &Applied::parse(name).unwrap()).unwrap_or_else(|| panic!("no {name}"))
}

fn check(s: &Structure, name: &str, want: Option<i64>) {
    let want = want.map_or(Value::Undefined, |x| Value::Num(x as f64));
    assert_eq!(value(s, name), want, "{name} of '{s}'");
}

fn check_flag(s: &Structure, name: &str, want: bool) {
    assert_eq!(value(s, name), Value::Flag(want), "{name} of '{s}'");
}

/// Random structures with 0 to `max_n` vertices, some sparse and some dense.
fn samples(kind: Kind, max_n: usize, count: usize, label: impl Fn(&mut Rng) -> i64) -> Vec<Structure> {
    let mut rng = Rng::new(kind as u64 + 11);
    (0..count)
        .map(|round| {
            let n = if round < 2 * max_n { round / 2 } else { max_n - round % 2 };
            let p = [0.25, 0.45, 0.7, 1.0][round % 4];
            let mut s = Structure::empty(kind, n);
            for u in 0..n as u32 {
                for v in 0..n as u32 {
                    let wanted = if kind == Kind::Directed { u != v } else { u < v };
                    if wanted && rng.next_f64() < if kind == Kind::Directed { p * 0.6 } else { p } {
                        s.cells.push(Cell { ends: vec![u, v], label: label(&mut rng) });
                    }
                }
            }
            s.canonical().unwrap()
        })
        .collect()
}

fn ends(c: &Cell) -> (usize, usize) {
    (c.ends[0] as usize, c.ends[1] as usize)
}

fn permutations(n: usize) -> Vec<Vec<usize>> {
    let mut out = vec![vec![]];
    for k in 0..n {
        out = out
            .into_iter()
            .flat_map(|p| {
                (0..=k).map(move |i| {
                    let mut q = p.clone();
                    q.insert(i, k);
                    q
                })
            })
            .collect();
    }
    out
}

/// Fewest colors for which some coloring passes `ok`.
fn fewest_colors(n: usize, ok: impl Fn(&[usize]) -> bool) -> i64 {
    (0..=n)
        .find(|&k| {
            (0..k.pow(n as u32)).any(|mut code| {
                let coloring: Vec<usize> = (0..n)
                    .map(|_| {
                        let c = code % k;
                        code /= k;
                        c
                    })
                    .collect();
                ok(&coloring)
            })
        })
        .unwrap() as i64
}

/// Largest value of `f` over the sets of pairwise compatible cells.
fn best_set(s: &Structure, compatible: impl Fn(&Cell, &Cell) -> bool, f: impl Fn(&[&Cell]) -> i64) -> i64 {
    let mut sets: Vec<Vec<&Cell>> = vec![vec![]];
    for c in &s.cells {
        let more: Vec<Vec<&Cell>> = sets
            .iter()
            .filter(|set| set.iter().all(|d| compatible(c, d)))
            .map(|set| set.iter().copied().chain([c]).collect())
            .collect();
        sets.extend(more);
    }
    sets.iter().map(|set| f(set)).max().unwrap()
}

fn disjoint(a: &Cell, b: &Cell) -> bool {
    a.ends.iter().all(|v| !b.ends.contains(v))
}

/// Every cycle of an undirected graph, as the total of its labels.
fn cycle_totals(s: &Structure) -> Vec<i64> {
    fn go(s: &Structure, path: &mut Vec<usize>, sum: i64, out: &mut Vec<i64>) {
        let last = path[path.len() - 1];
        for c in &s.cells {
            let (u, v) = ends(c);
            let next = if u == last { v } else if v == last { u } else { continue };
            if next == path[0] && path.len() > 2 {
                out.push(sum + c.label);
            } else if next > path[0] && !path.contains(&next) {
                path.push(next);
                go(s, path, sum + c.label, out);
                path.pop();
            }
        }
    }
    let mut out = Vec::new();
    (0..s.n).for_each(|v| go(s, &mut vec![v], 0, &mut out));
    out
}

#[test]
fn directed_parameters_match_brute_force() {
    let orders: Vec<_> = (0..=6).map(permutations).collect();
    for s in samples(Kind::Directed, 6, 80, |_| 1) {
        let n = s.n;
        let mut reach = vec![vec![false; n]; n];
        let (mut outs, mut ins) = (vec![0; n], vec![0; n]);
        for c in &s.cells {
            let (u, v) = ends(c);
            reach[u][v] = true;
            outs[u] += 1;
            ins[v] += 1;
        }
        let arc = reach.clone();
        for (name, list) in [("out", &outs), ("in", &ins)] {
            check(&s, &format!("min_{name}_degree"), Some(list.iter().copied().min().unwrap_or(0)));
            check(&s, &format!("max_{name}_degree"), Some(list.iter().copied().max().unwrap_or(0)));
        }
        for k in 0..n {
            for u in 0..n {
                for v in 0..n {
                    reach[u][v] |= reach[u][k] && reach[k][v];
                }
            }
        }
        let same = |u: usize, v: usize| u == v || (reach[u][v] && reach[v][u]);
        let strong = (0..n).filter(|&v| (0..v).all(|u| !same(u, v))).count();
        check(&s, "num_strong_components", Some(strong as i64));
        check_flag(&s, "is_strongly_connected", strong <= 1);
        check_flag(&s, "is_acyclic", (0..n).all(|v| !reach[v][v]));
        check_flag(&s, "is_tournament", (0..n).all(|u| (0..u).all(|v| arc[u][v] != arc[v][u])));
        let backwards = |at: &Vec<usize>, ok: &dyn Fn(usize, usize) -> bool| {
            s.cells.iter().map(ends).filter(|&(u, v)| ok(u, v) && at[u] > at[v]).count() as i64
        };
        let fewest = orders[n].iter().map(|at| backwards(at, &|_, _| true)).min().unwrap();
        check(&s, "feedback_arc_number", Some(fewest));
        // A color class has no cycle if some order puts all its arcs forwards.
        let colors = fewest_colors(n, |c| {
            orders[n].iter().any(|at| backwards(at, &|u, v| c[u] == c[v]) == 0)
        });
        check(&s, "dichromatic_number", Some(colors));
    }
}

#[test]
fn weighted_parameters_match_brute_force() {
    let orders: Vec<_> = (0..=7).map(permutations).collect();
    let mut all = samples(Kind::Weighted, 7, 60, |rng| rng.next_usize(10) as i64);
    all.extend(samples(Kind::Weighted, 6, 100, |rng| rng.next_usize(13) as i64 - 4));
    all.extend(samples(Kind::Weighted, 6, 40, |rng| rng.next_usize(21) as i64 - 15));
    let mut negative_cycles = [0; 2];
    for s in all {
        let n = s.n;
        let mut w = vec![vec![None; n]; n];
        for c in &s.cells {
            let (u, v) = ends(c);
            w[u][v] = Some(c.label);
            w[v][u] = Some(c.label);
        }
        let tours = orders[n].iter().filter(|p| n > 2 && p[0] == 0).filter_map(|p| {
            (0..n).map(|i| w[p[i]][p[(i + 1) % n]]).sum::<Option<i64>>()
        });
        check(&s, "shortest_hamiltonian_cycle", tours.min());
        let matched = best_set(&s, disjoint, |set| set.iter().map(|c| c.label).sum());
        check(&s, "max_weight_matching", Some(matched));
        let negative = cycle_totals(&s).iter().any(|&x| x < 0);
        negative_cycles[usize::from(negative)] += 1;
        check_flag(&s, "has_negative_cycle", negative);

        // Prim's order gives every spanning tree weight; Floyd's method gives the distances.
        let mut inside = vec![false; n];
        let mut tree = Some(0);
        for i in 0..n {
            let edge = |v: usize| (0..n).filter(|&u| inside[u]).filter_map(|u| w[u][v]).min();
            let next = (0..n).filter(|&v| !inside[v]).filter_map(|v| Some((edge(v)?, v))).min();
            let next = if i == 0 { Some((0, 0)) } else { next };
            tree = tree.zip(next).map(|(sum, (x, _))| sum + x);
            if let Some((_, v)) = next {
                inside[v] = true;
            }
        }
        check(&s, "min_spanning_tree_weight", tree);
        let mut d = w.clone();
        for k in 0..n {
            for u in 0..n {
                for v in 0..n {
                    if let (Some(a), Some(b)) = (d[u][k], d[k][v]) {
                        d[u][v] = Some(d[u][v].map_or(a + b, |x| x.min(a + b)));
                    }
                }
            }
        }
        let nonnegative = s.cells.iter().all(|c| c.label >= 0);
        let far = (0..n).flat_map(|u| (0..u).map(move |v| (u, v))).map(|(u, v)| d[u][v]);
        let far = far.collect::<Option<Vec<i64>>>().map(|x| x.into_iter().max().unwrap_or(0));
        check(&s, "weighted_diameter", far.filter(|_| nonnegative));
        let cuts = (1..(1usize << n) - 1).map(|side| {
            let across = s.cells.iter().filter(|c| (side >> c.ends[0] ^ side >> c.ends[1]) & 1 == 1);
            across.map(|c| c.label).sum::<i64>()
        });
        check(&s, "global_min_cut", if nonnegative { cuts.min() } else { None });
    }
    assert!(negative_cycles.iter().all(|&k| k > 20), "{negative_cycles:?}");
}

#[test]
fn signed_parameters_match_brute_force() {
    for s in samples(Kind::Signed, 8, 100, |rng| 1 - 2 * rng.next_usize(2) as i64) {
        let n = s.n;
        // Violated edges among the vertices in `kept`, for the best split.
        let least = |kept: usize| {
            (0..1usize << n)
                .map(|side| {
                    let violated = s.cells.iter().filter(|c| {
                        let (u, v) = ends(c);
                        let inside = kept >> u & kept >> v & 1 == 1;
                        inside && ((side >> u ^ side >> v) & 1 == 0) != (c.label == 1)
                    });
                    violated.count() as i64
                })
                .min()
                .unwrap()
        };
        let index = least(!0);
        check(&s, "frustration_index", Some(index));
        check_flag(&s, "is_balanced", index == 0);
        let number = (0..1usize << n).filter(|&gone| least(!gone) == 0).map(|gone| gone.count_ones()).min();
        check(&s, "frustration_number", number.map(i64::from));
        let sign = |u: usize, v: usize| s.cells.iter().find(|c| ends(c) == (u, v)).map_or(0, |c| c.label);
        let triples = (0..n).flat_map(|w| (0..w).flat_map(move |v| (0..v).map(move |u| (u, v, w))));
        let odd = triples.filter(|&(u, v, w)| sign(u, v) * sign(v, w) * sign(u, w) == -1).count();
        check(&s, "num_unbalanced_triangles", Some(odd as i64));
    }
}

#[test]
fn colored_parameters_match_brute_force() {
    fn rainbow(s: &Structure, path: &mut Vec<usize>, colors: &mut Vec<i64>, to: usize) -> bool {
        let last = path[path.len() - 1];
        last == to
            || s.cells.iter().any(|c| {
                let (u, v) = ends(c);
                let next = if u == last { v } else { u };
                if (u != last && v != last) || path.contains(&next) || colors.contains(&c.label) {
                    return false;
                }
                path.push(next);
                colors.push(c.label);
                let found = rainbow(s, path, colors, to);
                path.pop();
                colors.pop();
                found
            })
    }
    let mut seen = [0; 2];
    for s in samples(Kind::Colored, 7, 160, |rng| rng.next_usize(4) as i64) {
        let all = (0..s.n).all(|u| (0..u).all(|v| rainbow(&s, &mut vec![u], &mut vec![], v)));
        seen[usize::from(all)] += 1;
        check_flag(&s, "is_rainbow_connected", all);
        let used = (0..4).filter(|&c| s.cells.iter().any(|e| e.label == c)).count();
        check(&s, "num_colors_used", Some(used as i64));
        let color = |u: usize, v: usize| s.cells.iter().find(|c| ends(c) == (u, v)).map(|c| c.label);
        let triples = (0..s.n).flat_map(|w| (0..w).flat_map(move |v| (0..v).map(move |u| (u, v, w))));
        let same = triples.filter(|&(u, v, w)| {
            color(u, v).is_some() && color(u, v) == color(v, w) && color(u, v) == color(u, w)
        });
        check(&s, "num_monochromatic_triangles", Some(same.count() as i64));
    }
    assert!(seen.iter().all(|&k| k > 20), "{seen:?}");
}

#[test]
fn hypergraph_parameters_match_brute_force() {
    let mut rng = Rng::new(17);
    for round in 0..120 {
        let n = if round < 12 { round / 2 } else { 6 };
        let mut sets: Vec<Vec<u32>> = (0..if n == 0 { 0 } else { round % 13 })
            .map(|_| {
                let mask = 1 + rng.next_usize((1 << n) - 1);
                let mask = if round % 3 == 0 { mask } else { mask & rng.next_usize(1 << n) };
                (0..n as u32).filter(|v| mask >> v & 1 == 1).collect()
            })
            .collect();
        sets.sort();
        sets.dedup();
        sets.retain(|e| !e.is_empty());
        let mut s = Structure::empty(Kind::Hyper, n);
        s.cells = sets.into_iter().map(|ends| Cell { ends, label: 1 }).collect();
        let s = s.canonical().unwrap();
        let meets = |set: usize, c: &Cell| c.ends.iter().any(|v| set >> v & 1 == 1);
        let least = (0..1usize << n).filter(|&t| s.cells.iter().all(|c| meets(t, c))).map(|t| t.count_ones()).min();
        check(&s, "transversal_number", least.map(i64::from));
        check(&s, "matching_number", Some(best_set(&s, disjoint, |set| set.len() as i64)));
        let one_color = |c: &Cell, k: &[usize]| c.ends.iter().all(|&v| k[v as usize] == k[c.ends[0] as usize]);
        let colors = fewest_colors(n, |k| s.cells.iter().all(|c| c.ends.len() == 1 || !one_color(c, k)));
        check(&s, "weak_chromatic_number", Some(colors));
        let sizes = || s.cells.iter().map(|c| c.ends.len() as i64);
        check(&s, "rank", Some(sizes().max().unwrap_or(0)));
        check(&s, "corank", Some(sizes().min().unwrap_or(0)));
        let degree = (0..n as u32).map(|v| s.cells.iter().filter(|c| c.ends.contains(&v)).count()).max();
        check(&s, "max_degree", Some(degree.unwrap_or(0) as i64));
        check(&s, "size", Some(s.cells.len() as i64));
    }
}

#[test]
fn temporal_parameters_match_brute_force() {
    /// Earliest arrival over all journeys that continue from `at` at time `now`.
    fn arrive(s: &Structure, at: usize, now: i64, to: usize) -> Option<i64> {
        if at == to {
            return Some(now);
        }
        let later = s.cells.iter().filter(|c| c.label > now);
        later
            .filter_map(|c| {
                let (u, v) = ends(c);
                let next = if u == at { v } else if v == at { u } else { return None };
                arrive(s, next, c.label, to)
            })
            .min()
    }
    let mut defined = 0;
    for mut s in samples(Kind::Temporal, 6, 120, |rng| 1 + rng.next_usize(5) as i64) {
        // Let some edges exist at a second time.
        let again: Vec<Cell> =
            s.cells.iter().step_by(4).map(|c| Cell { ends: c.ends.clone(), label: c.label + 2 }).collect();
        s.cells.extend(again);
        let s = s.canonical().unwrap();
        let pairs = (0..s.n).flat_map(|u| (0..s.n).map(move |v| (u, v)));
        let arrivals: Option<Vec<i64>> = pairs.map(|(u, v)| arrive(&s, u, 0, v)).collect();
        let diameter = arrivals.map(|x| x.into_iter().max().unwrap_or(0));
        defined += usize::from(diameter.is_some() && s.n > 2);
        check(&s, "temporal_diameter", diameter);
        let apart = |a: &Cell, b: &Cell| disjoint(a, b) && a.label != b.label;
        check(&s, "temporal_matching_number", Some(best_set(&s, apart, |set| set.len() as i64)));
        let times = || s.cells.iter().map(|c| c.label);
        check(&s, "lifetime", Some(times().max().map_or(0, |last| last - times().min().unwrap() + 1)));
        check(&s, "size", Some(s.cells.len() as i64));
    }
    assert!(defined > 20, "{defined}");
}

#[test]
fn known_values() {
    let of = |text: &str, name: &str, want: i64| check(&Structure::parse(text).unwrap(), name, Some(want));
    // The Paley tournament on 7 vertices is the smallest one that needs 3 colors.
    let mut paley = Structure::empty(Kind::Directed, 7);
    for u in 0..7 {
        paley.cells.extend([1, 2, 4].map(|d| Cell { ends: vec![u, (u + d) % 7], label: 1 }));
    }
    check(&paley, "dichromatic_number", Some(3));
    check_flag(&paley, "is_tournament", true);

    let fano = "hypergraph 7: 0-1-2 0-3-4 0-5-6 1-3-5 1-4-6 2-3-6 2-4-5";
    of(fano, "transversal_number", 3);
    of(fano, "matching_number", 1);
    of(fano, "weak_chromatic_number", 3);
    // Bretto's definition ignores hyperedges on one vertex.
    of("hypergraph 2: 0 1", "weak_chromatic_number", 1);

    // All-negative complete graphs have the largest frustration index, floor((n - 1)^2 / 4).
    let complete = |n: u32| {
        let mut s = Structure::empty(Kind::Signed, n as usize);
        s.cells = (0..n).flat_map(|v| (0..v).map(move |u| Cell { ends: vec![u, v], label: -1 })).collect();
        s
    };
    for n in [3, 4, 5, 6, 7, 12, 15] {
        check(&complete(n), "frustration_index", Some(i64::from((n - 1) * (n - 1) / 4)));
        check(&complete(n), "frustration_number", Some(i64::from(n - 2)));
    }
    let petersen = "signed 10: 0-1:-1 1-2:-1 2-3:-1 3-4:-1 0-4:-1 0-5:-1 1-6:-1 2-7:-1 3-8:-1 4-9:-1 \
                    5-7:-1 7-9:-1 6-9:-1 6-8:-1 5-8:-1";
    of(petersen, "frustration_index", 3);
    of(petersen, "frustration_number", 3);

    let path = Structure::parse("temporal 3: 0-1:1 1-2:2").unwrap();
    check(&path, "temporal_diameter", None);
    check(&path, "lifetime", Some(2));
    check(&path, "temporal_matching_number", Some(1));
    // A single negative edge is not a cycle, and a triangle of weight 3 is not a negative one.
    for text in ["weighted 2: 0-1:-1", "weighted 3: 0-1:2 1-2:-1 0-2:2"] {
        check_flag(&Structure::parse(text).unwrap(), "has_negative_cycle", false);
    }
    let multi = "multigraph 3: 0-1 0-1 0-1 1-1 2-2 2-2";
    of(multi, "size", 6);
    of(multi, "max_multiplicity", 3);
    of(multi, "num_loops", 3);
    of("multigraph 1: 0-0 0-0", "max_multiplicity", 0);
}

/// Values must not depend on how the vertices are numbered.
#[test]
fn values_are_invariant() {
    let mut rng = Rng::new(23);
    for p in parameters().filter(|p| p.kind != Kind::Simple) {
        let label = |rng: &mut Rng| match p.kind {
            Kind::Signed => 1 - 2 * rng.next_usize(2) as i64,
            kind if kind.labeled() => 1 + rng.next_usize(4) as i64,
            _ => 1,
        };
        for s in samples(p.kind, 7, 24, label) {
            let mut order: Vec<usize> = (0..s.n).collect();
            (1..s.n).for_each(|i| order.swap(i, rng.next_usize(i + 1)));
            assert_eq!(value(&s, p.name), value(&s.induced(&order), p.name), "{} of '{s}'", p.name);
        }
    }
}

struct Search {
    kind: Kind,
    n: usize,
    formula: &'static str,
    labels: Option<(i64, i64)>,
    cells: Option<usize>,
}

fn query(q: &Search) -> KindQuery {
    let mut query = KindQuery::new(q.kind, q.n, parse_formula_for(q.kind, q.formula).unwrap());
    query.cells = q.cells;
    query.labels = q.labels.unwrap_or(query.labels);
    query
}

#[test]
fn searches_find_every_kind() {
    let plain = |kind, n, formula| Search { kind, n, formula, labels: None, cells: None };
    let searches = [
        plain(Kind::Simple, 6, "is_connected && num_triangles == 3 && size == 8"),
        plain(Kind::Directed, 7, "is_strongly_connected && dichromatic_number == 3"),
        plain(Kind::Directed, 6, "is_tournament && feedback_arc_number == 3"),
        plain(Kind::Directed, 8, "is_acyclic && size == 20 && max_out_degree <= 4"),
        plain(Kind::Signed, 8, "frustration_index == 3 && size == 9"),
        plain(Kind::Signed, 7, "is_balanced && is_connected && size == 14 && num_triangles >= 6"),
        Search {
            labels: Some((1, 9)),
            ..plain(Kind::Weighted, 7, "shortest_hamiltonian_cycle == 24 && min_spanning_tree_weight == 11")
        },
        Search {
            labels: Some((-5, 5)),
            cells: Some(8),
            ..plain(Kind::Weighted, 6, "!has_negative_cycle && min_spanning_tree_weight == -7")
        },
        Search {
            labels: Some((0, 1)),
            cells: Some(10),
            ..plain(Kind::Colored, 5, "num_monochromatic_triangles == 0")
        },
        plain(Kind::Colored, 7, "is_rainbow_connected && num_colors_used == 3 && size <= 10"),
        plain(Kind::Multi, 5, "max_multiplicity == 4 && num_loops == 2 && size == 11"),
        plain(Kind::Multi, 6, "is_connected && num_loops == size - 5"),
        plain(Kind::Hyper, 7, "rank == 3 && corank == 3 && weak_chromatic_number == 3"),
        plain(Kind::Hyper, 8, "transversal_number == matching_number + 2 && corank >= 2 && size <= 12"),
        plain(Kind::Temporal, 8, "temporal_diameter == 5 && size <= 16"),
        plain(Kind::Temporal, 7, "temporal_matching_number == 2 && lifetime == 5 && size == 9"),
    ];
    for q in &searches {
        let result = find_structure(&query(q));
        assert!(result.found, "{} {}: {}", q.kind.name(), q.formula, result.structure);
        assert!(result.penalties.iter().all(|&p| p == 0.0) && result.certificates.iter().all(|c| c.satisfied));
        // The text says everything, so what is read back is judged from nothing else.
        let again = Structure::parse(&result.structure.to_string()).unwrap();
        assert_eq!(again, result.structure);
        assert_eq!((again.kind, again.n), (q.kind, q.n));
        assert_eq!(eval_formula(&again, &parse_formula_for(q.kind, q.formula).unwrap()), Ok(true));
        assert!(q.cells.is_none_or(|m| m == again.cells.len()));
        if let Some((lo, hi)) = q.labels {
            assert!(again.cells.iter().all(|c| lo <= c.label && c.label <= hi));
        }
        assert_eq!(find_structure(&query(q)).structure, result.structure, "not deterministic");
    }
}

#[test]
fn searches_never_claim_what_is_false() {
    // R(3,3) = 6, so this has no solution; the search must say that it found none.
    let ramsey = Search {
        kind: Kind::Colored,
        n: 6,
        formula: "num_monochromatic_triangles == 0",
        labels: Some((0, 1)),
        cells: Some(15),
    };
    let mut q = query(&ramsey);
    q.max_iters = 3000;
    let result = find_structure(&q);
    assert!(!result.found && result.refusal.is_none() && result.iterations > 0);
    assert_eq!(result.structure.cells.len(), 15);
    for (kind, n, cells, formula, part) in [
        (Kind::Directed, 3, Some(7), "is_acyclic", "at most 6 are possible"),
        (Kind::Hyper, 4, None, "corank == 3 && rank == 3 && size >= 5", "at most 4 are possible"),
        (Kind::Signed, 4, None, "size < 0", "never holds"),
        (Kind::Multi, 4, Some(10_000_000), "num_loops == 0", "too many"),
        (Kind::Simple, 0, None, "size == 1", "at most 0 are possible"),
    ] {
        let refusal = find_structure(&query(&Search { kind, n, formula, labels: None, cells })).refusal;
        assert!(refusal.as_ref().is_some_and(|r| r.contains(part)), "{formula}: {refusal:?}");
    }
    // Graphs without vertices, or full ones, leave no moves.
    for kind in Kind::ALL {
        for n in 0..3 {
            let mut q = query(&Search { kind, n, formula: "size == 0 || size > 3", labels: None, cells: None });
            q.max_iters = 200;
            assert!(find_structure(&q).found, "{} {n}", kind.name());
            q.formulas = vec![parse_formula_for(kind, "order == 9").unwrap()];
            assert!(!find_structure(&q).found);
        }
    }
}

fn run(args: &[&str]) -> (bool, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_findagraph")).args(args).output().unwrap();
    let text = |bytes: Vec<u8>| String::from_utf8(bytes).unwrap();
    (out.status.success(), text(out.stdout), text(out.stderr))
}

#[test]
fn command_line_evaluates_and_searches() {
    let (ok, out, _) = run(&["--structure", "directed 4: 0>1 1>2 2>0 2>3", "size, feedback_arc_number,is_acyclic,num_triangles"]);
    assert!(ok);
    assert_eq!(out, "size = 4\nfeedback_arc_number = 1\nis_acyclic = false\nnum_triangles = 1\n");
    let (ok, out, _) = run(&["--structure", "weighted 3: 0-1:4", "min_spanning_tree_weight"]);
    assert!(ok);
    assert_eq!(out, "min_spanning_tree_weight = undefined\n");
    let (ok, _, err) = run(&["--structure", "signed 3: 0-1", "is_balanced"]);
    assert!(!ok && err.contains("needs a label"), "{err}");
    let (ok, _, err) = run(&["--structure", "signed 3: 0-1:1", "is_acyclic"]);
    assert!(!ok && err.contains("unknown property 'is_acyclic' for signed graphs"), "{err}");

    let (ok, out, _) =
        run(&["--find-kind", "edge-colored", "5", "num_monochromatic_triangles == 0", "labels=0..1", "cells=10"]);
    assert!(ok && out.starts_with("Status: Found\n"), "{out}");
    let text = out.lines().find_map(|l| l.strip_prefix("Structure: ")).unwrap();
    assert_eq!(value(&Structure::parse(text).unwrap(), "num_monochromatic_triangles"), Value::Num(0.0));
    let (ok, _, err) = run(&["--find-kind", "directed", "5", "is_balanced"]);
    assert!(!ok && err.contains("unknown property 'is_balanced'"), "{err}");
    let (ok, out, _) = run(&["--list-props"]);
    assert!(ok && out.contains("[hypergraph] (7)\n") && out.contains("  frustration_index\n"), "{out}");
}

#[test]
fn command_line_splits_properties_with_arguments() {
    let out = Command::new(env!("CARGO_BIN_EXE_findagraph"))
        .args(["--eval", "Dhc", "tutte(1,1),num_colorings(line(G),3),assortativity"])
        .output()
        .unwrap();
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(text, "tutte(1,1) = 5\nnum_colorings(line(G),3) = 30\nassortativity = undefined\n");
}

#[test]
fn search_approaches_large_weights() {
    let formula = parse_formula_for(Kind::Weighted, "min_spanning_tree_weight == 300000000").unwrap();
    let mut query = KindQuery::new(Kind::Weighted, 6, formula);
    query.labels = (1, 100_000_000);
    assert!(find_structure(&query).found);
}
