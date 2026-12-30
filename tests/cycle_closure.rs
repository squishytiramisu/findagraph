//! Compares the closure of pieces by path lengths with a brute-force search over all small graphs,
//! and checks the command line. The brute force shares no code with the engine.

use findagraph::cat::cycle_closure::{decide, Decision, Limits, Question};
use std::process::Command;

const GRAPHS: &str = include_str!("data/graphs_up_to_7.g6");

/// Rows of the adjacency matrix, as bits.
type Rows = Vec<u32>;

fn read_graph6(text: &str) -> Rows {
    let bytes = text.as_bytes();
    let n = usize::from(bytes[0] - 63);
    let mut rows = vec![0; n];
    let pairs = (0..n).flat_map(|v| (0..v).map(move |u| (u, v)));
    for (i, (u, v)) in pairs.enumerate() {
        if (bytes[1 + i / 6] - 63) >> (5 - i % 6) & 1 == 1 {
            rows[u] |= 1 << v;
            rows[v] |= 1 << u;
        }
    }
    rows
}

fn from_edges(n: usize, edges: &[(usize, usize)]) -> Rows {
    let mut rows = vec![0; n];
    for &(u, v) in edges {
        assert!(u != v && rows[u] >> v & 1 == 0, "a loop or a parallel edge in {edges:?}");
        rows[u] |= 1 << v;
        rows[v] |= 1 << u;
    }
    rows
}

/// Lengths of all cycles, as bits.
fn cycle_lengths(rows: &Rows) -> u64 {
    fn walk(rows: &Rows, first: usize, at: usize, used: u32, length: usize, out: &mut u64) {
        if length > 2 && rows[at] >> first & 1 == 1 {
            *out |= 1 << length;
        }
        for next in first + 1..rows.len() {
            if rows[at] & !used & 1 << next != 0 {
                walk(rows, first, next, used | 1 << next, length + 1, out);
            }
        }
    }
    let mut out = 0;
    (0..rows.len()).for_each(|v| walk(rows, v, v, 1 << v, 1, &mut out));
    out
}

/// Carving width of a graph with at least two vertices, from all ways to split all vertex sets.
fn carving_width(rows: &Rows) -> usize {
    let n = rows.len();
    let cut = |set: usize| -> usize {
        (0..n).filter(|&v| set >> v & 1 == 1).map(|v| (rows[v] as usize & !set).count_ones() as usize).sum()
    };
    let mut width = vec![0; 1 << n];
    for set in 1usize..1 << n {
        let mut best = usize::MAX;
        let mut part = (set - 1) & set;
        while part != 0 {
            best = best.min(width[part].max(width[set & !part]));
            part = (part - 1) & set;
        }
        width[set] = if set.is_power_of_two() { cut(set) } else { best.max(cut(set)) };
    }
    width[(1 << n) - 1]
}

/// Least and largest degree, lengths of cycles, and carving width.
fn facts(rows: &Rows) -> (usize, usize, u64, usize) {
    let degrees = || rows.iter().map(|r| r.count_ones() as usize);
    (degrees().min().unwrap(), degrees().max().unwrap(), cycle_lengths(rows), carving_width(rows))
}

#[test]
fn answers_match_a_search_over_all_graphs_with_up_to_7_vertices() {
    const LARGEST: usize = 7;
    let graphs: Vec<Rows> = GRAPHS.lines().map(read_graph6).filter(|g| g.len() >= 2).collect();
    let known: Vec<_> = graphs.iter().map(|g| (g.len(), facts(g))).collect();
    let lengths: [&[usize]; 10] =
        [&[3], &[4], &[5], &[6], &[3, 4], &[3, 5], &[4, 5], &[4, 6], &[3, 6, 7], &[4, 5, 6, 7]];
    let degrees = [(1, None), (2, None), (2, Some(2)), (2, Some(3)), (3, None), (3, Some(3)), (3, Some(4)), (4, Some(4))];
    let (mut found, mut none) = (0, 0);
    for width in 1..=5 {
        for (min_degree, max_degree) in degrees {
            for lengths in lengths {
                let question = Question { lengths: lengths.to_vec(), min_degree, max_degree, width };
                let forbidden = lengths.iter().fold(0u64, |bits, k| bits | 1 << k);
                let fits = |&&(_, (least, most, cycles, carving)): &&(usize, (usize, usize, u64, usize))| {
                    least >= min_degree && max_degree.is_none_or(|d| most <= d) && cycles & forbidden == 0 && carving <= width
                };
                let smallest = known.iter().filter(fits).map(|g| g.0).min();
                let limits = Limits { joins: 5_000, ..Limits::default() };
                match (decide(&question, limits).unwrap().decision, smallest) {
                    (Decision::Smallest { n, edges }, _) => {
                        assert!(smallest == Some(n) || (smallest.is_none() && n > LARGEST), "{question:?}: {n}, {smallest:?}");
                        if n <= 10 {
                            assert!(fits(&&(n, facts(&from_edges(n, &edges)))), "{question:?}: {edges:?}");
                        }
                        found += 1;
                    }
                    (Decision::None { .. }, None) => none += 1,
                    (Decision::Undecided { none_up_to, .. }, None) => assert!(none_up_to >= 4, "{question:?}"),
                    (decision, _) => panic!("{question:?}: {decision:?}, but there is one with {smallest:?} vertices"),
                }
            }
        }
    }
    assert!(found > 100 && none > 30, "{found} graphs, {none} proofs");
}

fn closure(args: &[&str]) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_findagraph")).arg("--closure").args(args).output().expect("findagraph runs");
    let text = if out.status.success() { &out.stdout } else { &out.stderr };
    (out.status.success(), String::from_utf8_lossy(text).into_owned())
}

#[test]
fn the_command_line_gives_a_checked_graph_a_proof_or_a_bound() {
    let (ok, text) = closure(&["no_cycles=4+8", "5", "cubic"]);
    assert!(ok && text.contains("Status: Found") && text.contains("Graph: n=24, m=36"), "{text}");
    assert!(text.contains("[PASS] !has_cycle_length(8)") && !text.contains("FAIL"), "{text}");
    assert!(text.contains("graph6: W") && text.contains("has at least 24 vertices"), "{text}");

    let (ok, text) = closure(&["no_cycles=4+8+16+32", "4", "min_degree=3"]);
    assert!(ok && text.contains("Status: None, of any size"), "{text}");
    assert!(text.contains("minimum degree at least 3 has a cycle of length 4, 8, 16 or 32."), "{text}");

    let (ok, text) = closure(&["no_cycles=4+8+16", "5", "min_degree=3", "max_degree=4", "memory=1"]);
    assert!(ok && text.contains("Status: Undecided, stopped by the limit on memory"), "{text}");

    let (ok, text) = closure(&["three_edge_colouring", "4"]);
    assert!(ok && text.contains("Every bridgeless cubic graph"), "{text}");
}

#[test]
fn incomplete_or_wrong_questions_are_refused() {
    for (args, expected) in [
        (vec!["no_cycles=4", "5"], "requires regular=<d> or min_degree=<d>"),
        (vec!["no_cycles=4", "cubic"], "requires <width>"),
        (vec!["no_cycles=4", "5", "cubic", "max_degree=4"], "already gives all degrees"),
        (vec!["no_cycles=4", "5", "cubic", "planar"], "does not know 'planar'"),
        (vec!["no_cycles=4", "8", "cubic"], "the width must be between 1 and 7"),
        (vec!["no_cycles=99", "5", "cubic"], "between 3 and 62"),
    ] {
        let (ok, text) = closure(&args);
        assert!(!ok && text.contains(expected), "{args:?}: {text}");
    }
}
