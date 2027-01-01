//! Properties and searches on graphs with more than 128 vertices.

use findagraph::graph::bits::{Bits, Wide};
use findagraph::graph::builders::Rng;
use findagraph::query::text::{format_result, parse_spec};
use findagraph::graph::{BitGraph, Graph};
use findagraph::graph::graph6::{decode_graph6, encode_graph6, graph6_vertex_count};
use findagraph::props::registry::{all_properties, eval_bool, eval_num};
use findagraph::search::solve;

fn from_edges<B: Bits>(n: usize, edges: impl IntoIterator<Item = (usize, usize)>) -> Graph<B> {
    let mut g = Graph::empty(n);
    for (u, v) in edges {
        g.add_edge(u, v);
    }
    g
}

fn random_graph(n: usize, p: f64, rng: &mut Rng) -> BitGraph {
    let mut g = BitGraph::empty(n);
    for u in 0..n {
        for v in (u + 1)..n {
            if rng.next_f64() < p {
                g.add_edge(u, v);
            }
        }
    }
    g
}

/// Same graph, same answer, whatever the row width.
#[test]
fn every_property_agrees_across_row_widths() {
    let mut rng = Rng::new(9);
    for i in 0..40 {
        let small = random_graph(4 + i % 9, [0.2, 0.35, 0.5, 0.8][i % 4], &mut rng);
        let wide: Graph<Wide<4>> = from_edges(small.n(), small.edge_list());
        let wider: Graph<Wide<64>> = from_edges(small.n(), small.edge_list());
        for name in all_properties() {
            let expected = (eval_num(&small, name), eval_bool(&small, name));
            let g6 = encode_graph6(&small);
            assert_eq!((eval_num(&wide, name), eval_bool(&wide, name)), expected, "{name} of {g6}");
            assert_eq!((eval_num(&wider, name), eval_bool(&wider, name)), expected, "{name} of {g6}");
        }
    }
}

#[test]
fn search_takes_the_same_path_at_every_row_width() {
    for query in [
        "n=14 cubic connected girth>=5",
        "n=12 diameter=2 max_degree=4 triangle-free connected",
        "n=16 bipartite connected m=30",
        "n=13 omega<=2 alpha<=4",
        "n=10 cubic bridgeless chi'=4",
    ] {
        let spec = parse_spec(query).unwrap();
        let expected = format_result(&solve::<u128>(&spec, 2_000, 7));
        assert_eq!(format_result(&solve::<Wide<4>>(&spec, 2_000, 7)), expected, "{query}");
        assert_eq!(format_result(&solve::<Wide<16>>(&spec, 2_000, 7)), expected, "{query}");
    }
}

fn assert_values<B: Bits>(g: &Graph<B>, nums: &[(&str, f64)], bools: &[(&str, bool)]) {
    for &(name, want) in nums {
        let got = eval_num(g, name).unwrap();
        assert!((got - want).abs() < 1e-6, "{name} = {got}, expected {want}");
    }
    for &(name, want) in bools {
        assert_eq!(eval_bool(g, name), Some(want), "{name}");
    }
}

#[test]
fn known_values_on_large_cycles_paths_and_complete_graphs() {
    let cycle: Graph<Wide<4>> = from_edges(200, (0..200).map(|i| (i, (i + 1) % 200)));
    assert_values(
        &cycle,
        &[
            ("diameter", 100.0),
            ("girth", 200.0),
            ("wiener_index", 1_000_000.0),
            ("chromatic_number", 2.0),
            ("max_matching_size", 100.0),
            ("domination_number", 67.0),
            ("feedback_vertex_set_size", 1.0),
            ("vertex_connectivity", 2.0),
            ("edge_connectivity", 2.0),
            ("algebraic_connectivity", 2.0 - 2.0 * (std::f64::consts::TAU / 200.0).cos()),
        ],
        &[("is_planar", true), ("is_outerplanar", true), ("is_hamiltonian", true), ("is_chordal", false)],
    );

    let path: Graph<Wide<16>> = from_edges(1000, (1..1000).map(|i| (i - 1, i)));
    assert_values(
        &path,
        &[
            ("diameter", 999.0),
            ("wiener_index", 166_666_500.0),
            ("num_bridges", 999.0),
            ("num_articulation_points", 998.0),
            ("num_c4", 0.0),
        ],
        &[("is_tree", true), ("is_bridgeless", false), ("is_series_parallel", true)],
    );

    let complete: Graph<Wide<4>> = from_edges(150, (0..150).flat_map(|u| (0..u).map(move |v| (u, v))));
    let choose4 = (150 * 149 * 148 * 147 / 24) as f64;
    assert_values(
        &complete,
        &[
            ("clique_number", 150.0),
            ("independence_number", 1.0),
            ("chromatic_number", 150.0),
            ("min_vertex_cover_size", 149.0),
            ("num_triangles", (150 * 149 * 148 / 6) as f64),
            ("num_c4", 3.0 * choose4),
            ("num_k4", choose4),
        ],
        &[("is_planar", false), ("is_chordal", true), ("is_split", true)],
    );
}

/// An apex vertex pushes this check from 128 to 129 vertices, past the graph's own row type.
#[test]
fn outerplanarity_is_answered_at_the_edge_of_a_row_type() {
    let cycle: BitGraph = from_edges(128, (0..128).map(|i| (i, (i + 1) % 128)));
    assert_eq!(eval_bool(&cycle, "is_outerplanar"), Some(true));
}

#[test]
fn four_cycle_count_matches_the_pairwise_definition() {
    let mut rng = Rng::new(4);
    // From sparse to dense, to cover both counting strategies.
    for p in [0.02, 0.05, 0.1, 0.5] {
        let g = random_graph(60, p, &mut rng);
        let mut pairs = 0;
        for u in 0..60 {
            for v in (u + 1)..60 {
                let c = g.common_neighbors(u, v);
                pairs += c * c.saturating_sub(1) / 2;
            }
        }
        assert_eq!(g.total_c4(), (pairs / 2) as u64, "p={p}");
    }
}

#[test]
fn graph6_round_trips_large_graphs() {
    let g: Graph<Wide<8>> = from_edges(500, (0..500).map(|i| (i, (i * 7 + 1) % 500)));
    let encoded = encode_graph6(&g);
    assert_eq!(graph6_vertex_count(&encoded), Ok(500));
    assert_eq!(decode_graph6(&encoded), Ok(g));
    assert!(decode_graph6::<u128>(&encoded).unwrap_err().contains("n=500 exceeds"));
}

/// Browsers give WebAssembly about 1 MB of call stack.
#[test]
fn long_searches_fit_a_small_call_stack() {
    let run = || {
        let n = 3000;
        let path: Graph<Wide<64>> = from_edges(n, (1..n).map(|v| (v - 1, v)));
        assert_eq!(eval_num(&path, "num_bridges"), Some(n as f64 - 1.0));
        assert_eq!(eval_num(&path, "num_articulation_points"), Some(n as f64 - 2.0));
        assert_eq!(eval_num(&path, "chromatic_index"), Some(2.0));

        let cycle: Graph<Wide<64>> = from_edges(n, (0..n).map(|v| (v, (v + 1) % n)));
        assert_eq!(eval_bool(&cycle, "is_biconnected"), Some(true));
        assert_eq!(eval_bool(&cycle, "is_planar"), Some(true));
        assert_eq!(eval_num(&cycle, "chromatic_number"), Some(2.0));
    };
    let thread = std::thread::Builder::new().stack_size(512 << 10);
    thread.spawn(run).unwrap().join().unwrap();
}
