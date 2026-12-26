use std::hint::black_box;
use std::time::Instant;

use findagraph::adaptive::{
    solve_adaptive, BridgelessConstraint, Constraint, ExactDiameterConstraint,
    MaxDegreeConstraint, MaxDominationConstraint, MinGirthConstraint, TriangleFreeConstraint,
};
use findagraph::builders::{havel_hakimi, regular_bipartite, regular_circulant, seed_for_spec, Rng};
use findagraph::cospectral::{are_isomorphic, smallest_cospectral_connected_pair};
use findagraph::graph::BitGraph;
use findagraph::invariants::{
    degeneracy, domination_number, feedback_vertex_set_size, max_matching_size,
    min_vertex_cover_size,
};
use findagraph::planar_moves::{
    bipartite_two_switch, planar_edge_swap_preserving, seed_planar_bipartite,
    seed_planar_triangulation, PlanarTriangulation,
};
use findagraph::propagator::check_feasibility;
use findagraph::props_hard::{eval_hard_bool, eval_hard_num};
use findagraph::props_spectral_chem::{eval_spectral_chem_bool, eval_spectral_chem_num};
use findagraph::props_structural::{eval_structural_bool, eval_structural_num};
use findagraph::schema::Spec;
use findagraph::search::solve;
use findagraph::snark::{chromatic_index, find_snark, is_bridgeless, is_k_edge_colorable};
use findagraph::spectral::{
    adjacency_spectrum, algebraic_connectivity, graph_energy, laplacian_spectrum,
    optimize_spectral_gap_regular, spectral_gap,
};
use findagraph::topology::{is_hamiltonian, is_k_vertex_connected, is_planar, tutte_graph};

fn bench_ns<F: FnMut() -> R, R>(name: &str, warmup: usize, iters: usize, mut f: F) {
    for _ in 0..warmup {
        black_box(f());
    }
    let start = Instant::now();
    for _ in 0..iters {
        black_box(f());
    }
    let elapsed = start.elapsed();
    let total_ms = elapsed.as_secs_f64() * 1e3;
    let ns_per_iter = elapsed.as_secs_f64() * 1e9 / iters as f64;
    if ns_per_iter >= 1_000_000.0 {
        println!(
            "{:<48} {:>10.3} ms/iter  ({:>6} iters, {:>8.2} ms total)",
            name,
            ns_per_iter / 1e6,
            iters,
            total_ms
        );
    } else if ns_per_iter >= 1_000.0 {
        println!(
            "{:<48} {:>10.2} us/iter  ({:>6} iters, {:>8.2} ms total)",
            name,
            ns_per_iter / 1e3,
            iters,
            total_ms
        );
    } else {
        println!(
            "{:<48} {:>10.1} ns/iter  ({:>6} iters, {:>8.2} ms total)",
            name, ns_per_iter, iters, total_ms
        );
    }
}

fn petersen() -> BitGraph {
    let mut g = BitGraph::empty(10);
    for i in 0..5 {
        g.add_edge(i, (i + 1) % 5);
        g.add_edge(i, i + 5);
        g.add_edge(i + 5, ((i + 2) % 5) + 5);
    }
    g
}

fn main() {
    println!("=== findagraph release benchmark suite ===");
    let pet = petersen();
    let c14_3 = regular_circulant(14, 3).unwrap();
    let c16_4 = regular_circulant::<u128>(16, 4).unwrap();
    let c20_3 = regular_circulant::<u128>(20, 3).unwrap();
    let bip12 = regular_bipartite::<u128>(12, 3).unwrap();
    let tutte = tutte_graph();
    let mut rng_setup = Rng::new(42);
    let planar_tri_20 = seed_planar_triangulation(20, &mut rng_setup).unwrap();
    let planar_bip_16 = seed_planar_bipartite(16, &mut rng_setup).unwrap();
    let side_a_16 = {
        let mut color = vec![u8::MAX; 16];
        let mut queue = vec![0usize];
        color[0] = 0;
        let mut head = 0;
        while head < queue.len() {
            let u = queue[head];
            head += 1;
            let mut row = planar_bip_16.row(u);
            while row != 0 {
                let v = row.trailing_zeros() as usize;
                row &= row - 1;
                if color[v] == u8::MAX {
                    color[v] = 1 - color[u];
                    queue.push(v);
                }
            }
        }
        let mut mask = 0u128;
        for (i, &c) in color.iter().enumerate() {
            if c == 0 {
                mask |= 1u128 << i;
            }
        }
        mask
    };

    println!("\n--- [search / adaptive / propagator] ---");

    let spec_unsat = Spec {
        n: 10,
        m: Some(17),
        planar: true,
        bipartite: true,
        ..Default::default()
    };
    bench_ns("propagator/check_feasibility_b2_unsat", 10, 10_000, || {
        check_feasibility(&spec_unsat)
    });

    let spec_b1 = Spec {
        n: 12,
        regular: Some(3),
        connected: true,
        bipartite: true,
        ..Default::default()
    };
    bench_ns("search/solve_b1_direct_n12_3reg_bip", 2, 200, || {
        solve::<u128>(&spec_b1, 1_000, 12345)
    });

    let spec_b3 = Spec {
        n: 14,
        regular: Some(3),
        connected: true,
        triangle_free: true,
        min_girth: Some(5),
        ..Default::default()
    };
    bench_ns("search/solve_b3_n14_3reg_girth5", 1, 20, || {
        solve::<u128>(&spec_b3, 10_000, 12345)
    });

    let spec_b4 = Spec {
        n: 10,
        connected: true,
        triangle_free: true,
        exact_diameter: Some(2),
        max_degree: Some(4),
        ..Default::default()
    };
    bench_ns("search/solve_b4_n10_diam2_tf_d4", 1, 10, || {
        solve::<u128>(&spec_b4, 15_000, 99)
    });

    let spec_b6 = Spec {
        n: 12,
        regular: Some(3),
        connected: true,
        min_spectral_gap: Some(1.0),
        ..Default::default()
    };
    bench_ns("search/solve_b6_n12_3reg_gap1", 1, 20, || {
        solve::<u128>(&spec_b6, 5_000, 77)
    });

    let c_girth: Vec<Box<dyn Constraint>> = vec![
        Box::new(TriangleFreeConstraint),
        Box::new(MinGirthConstraint(5)),
        Box::new(BridgelessConstraint),
    ];
    bench_ns("adaptive/n14_3reg_tf_girth5_bridgeless", 1, 20, || {
        solve_adaptive(c14_3.clone(), &c_girth, true, 5_000, 123)
    });

    let c_dom: Vec<Box<dyn Constraint>> = vec![
        Box::new(BridgelessConstraint),
        Box::new(MaxDominationConstraint(3)),
    ];
    bench_ns("adaptive/n10_3reg_bridgeless_dom3", 1, 50, || {
        solve_adaptive(pet.clone(), &c_dom, true, 2_000, 456)
    });

    let c_diam: Vec<Box<dyn Constraint>> = vec![
        Box::new(TriangleFreeConstraint),
        Box::new(ExactDiameterConstraint(2)),
        Box::new(MaxDegreeConstraint(4)),
    ];
    bench_ns("adaptive/n10_tf_diam2_maxdeg4", 1, 10, || {
        let mut r = Rng::new(789);
        let init = regular_circulant(10, 3).unwrap();
        let _ = &mut r;
        solve_adaptive(init, &c_diam, false, 5_000, 789)
    });

    println!("\n--- [builders / planar_moves / snark / cospectral] ---");

    let degs_20 = vec![3usize; 20];
    bench_ns("builders/havel_hakimi_n20_3reg", 10, 10_000, || {
        havel_hakimi::<u128>(&degs_20)
    });
    bench_ns("builders/regular_circulant_n40_k6", 10, 10_000, || {
        regular_circulant::<u128>(40, 6)
    });
    bench_ns("builders/regular_bipartite_n30_k5", 10, 10_000, || {
        regular_bipartite::<u128>(30, 5)
    });
    bench_ns("builders/seed_for_spec_b3_n14_3reg", 10, 5_000, || {
        let mut r = Rng::new(42);
        seed_for_spec::<u128>(&spec_b3, &mut r)
    });

    bench_ns("planar_moves/seed_triangulation_n30", 5, 500, || {
        let mut r = Rng::new(42);
        seed_planar_triangulation(30, &mut r)
    });
    bench_ns("planar_moves/seed_planar_bipartite_n24", 5, 500, || {
        let mut r = Rng::new(42);
        seed_planar_bipartite(24, &mut r)
    });
    bench_ns("planar_moves/triangulation_walk_200_n25", 2, 100, || {
        let mut r = Rng::new(7);
        let mut pt = PlanarTriangulation::new(25, &mut r).unwrap();
        pt.random_walk(200, &mut r)
    });
    bench_ns("planar_moves/edge_swap_preserving_n20_x10", 2, 50, || {
        let mut g = planar_tri_20.clone();
        let mut r = Rng::new(99);
        let mut ok = 0;
        for _ in 0..10 {
            if planar_edge_swap_preserving(&mut g, &mut r) {
                ok += 1;
            }
        }
        ok
    });
    bench_ns("planar_moves/bipartite_two_switch_n16_x100", 5, 500, || {
        let mut g = planar_bip_16.clone();
        let mut r = Rng::new(11);
        let mut ok = 0;
        for _ in 0..100 {
            if bipartite_two_switch(&mut g, side_a_16, &mut r) {
                ok += 1;
            }
        }
        ok
    });

    bench_ns("snark/is_bridgeless_n20_3reg", 10, 5_000, || {
        is_bridgeless(&c20_3)
    });
    bench_ns("snark/is_3_edge_colorable_petersen", 5, 500, || {
        is_k_edge_colorable(&pet, 3)
    });
    bench_ns("snark/chromatic_index_petersen", 5, 200, || {
        chromatic_index(&pet)
    });
    bench_ns("snark/find_snark_n10", 1, 5, || find_snark::<u128>(10, 20_000, 42));

    let mut pet_relabel = BitGraph::empty(10);
    let perm = [3, 7, 1, 9, 4, 0, 8, 2, 6, 5];
    for (u, v) in pet.edge_list() {
        pet_relabel.add_edge(perm[u], perm[v]);
    }
    bench_ns("cospectral/are_isomorphic_petersen_relabeled", 10, 2_000, || {
        are_isomorphic(&pet, &pet_relabel)
    });
    bench_ns("cospectral/smallest_cospectral_pair", 1, 3, || {
        smallest_cospectral_connected_pair(5, 500, 42)
    });

    println!("\n--- [invariants / props_* / spectral / topology] ---");

    bench_ns("invariants/degeneracy_n20_3reg", 10, 5_000, || {
        degeneracy(&c20_3)
    });
    bench_ns("invariants/max_matching_size_n20_3reg", 10, 1_000, || {
        max_matching_size(&c20_3)
    });
    bench_ns("invariants/min_vertex_cover_n16_4reg", 2, 200, || {
        min_vertex_cover_size(&c16_4)
    });
    bench_ns("invariants/domination_number_n14_3reg", 2, 100, || {
        domination_number(&c14_3)
    });
    bench_ns("invariants/feedback_vertex_set_n14_3reg", 2, 100, || {
        feedback_vertex_set_size(&c14_3)
    });

    let hard_nums = [
        "clique_number",
        "independence_number",
        "chromatic_number",
        "chromatic_index",
        "max_matching_size",
        "min_vertex_cover_size",
        "domination_number",
        "feedback_vertex_set_size",
        "vertex_connectivity",
        "edge_connectivity",
    ];
    let hard_bools = [
        "has_perfect_matching",
        "is_series_parallel",
        "is_k5_subgraph_free",
        "is_k33_subgraph_free",
        "is_diamond_free",
        "is_c5_free",
        "is_p4_free",
    ];
    bench_ns("props_hard/10_num_petersen", 2, 200, || {
        let mut s = 0.0;
        for name in &hard_nums {
            s += eval_hard_num(&pet, name).unwrap_or(0.0);
        }
        s
    });
    bench_ns("props_hard/7_bool_petersen", 2, 200, || {
        let mut c = 0usize;
        for name in &hard_bools {
            if eval_hard_bool(&pet, name).unwrap_or(false) {
                c += 1;
            }
        }
        c
    });

    let spec_nums = [
        "spectral_gap",
        "graph_energy",
        "algebraic_connectivity",
        "laplacian_trace",
    ];
    let spec_bools = [
        "is_strongly_regular",
        "is_distance_regular",
        "is_ramanujan_like",
        "is_walk_regular_small",
    ];
    bench_ns("props_spectral_chem/4_num_c16_4", 2, 200, || {
        let mut s = 0.0;
        for name in &spec_nums {
            s += eval_spectral_chem_num(&c16_4, name).unwrap_or(0.0);
        }
        s
    });
    bench_ns("props_spectral_chem/4_bool_c16_4", 2, 200, || {
        let mut c = 0usize;
        for name in &spec_bools {
            if eval_spectral_chem_bool(&c16_4, name).unwrap_or(false) {
                c += 1;
            }
        }
        c
    });

    let struct_nums = [
        "order",
        "size",
        "min_degree",
        "max_degree",
        "degree_sum",
        "num_leaves",
        "num_isolated",
    ];
    bench_ns("props_structural/7_num_c20_3", 10, 5_000, || {
        let mut s = 0.0;
        for name in &struct_nums {
            s += eval_structural_num(&c20_3, name).unwrap_or(0.0);
        }
        s
    });
    bench_ns("props_structural/eval_bool_connected_c20_3", 10, 5_000, || {
        eval_structural_bool(&c20_3, "is_connected")
    });

    bench_ns("spectral/adjacency_spectrum_n20_3reg", 5, 500, || {
        adjacency_spectrum(&c20_3)
    });
    bench_ns("spectral/laplacian_spectrum_n20_3reg", 5, 500, || {
        laplacian_spectrum(&c20_3)
    });
    bench_ns("spectral/spectral_gap_n20_3reg", 5, 500, || {
        spectral_gap(&c20_3)
    });
    bench_ns("spectral/algebraic_connectivity_n20_3reg", 5, 500, || {
        algebraic_connectivity(&c20_3)
    });
    bench_ns("spectral/graph_energy_n20_3reg", 5, 500, || {
        graph_energy(&c20_3)
    });
    bench_ns("spectral/optimize_gap_n12_3reg_500iters", 1, 10, || {
        optimize_spectral_gap_regular::<u128>(12, 3, 500, 42)
    });

    bench_ns("topology/is_k_vertex_connected_3_c16_4", 5, 500, || {
        is_k_vertex_connected(&c16_4, 3)
    });
    bench_ns("topology/is_planar_tutte_n46", 2, 200, || is_planar(&tutte));
    bench_ns("topology/is_planar_petersen_nonplanar", 5, 500, || {
        is_planar(&pet)
    });
    bench_ns("topology/is_hamiltonian_bip12", 2, 200, || {
        is_hamiltonian(&bip12)
    });
    bench_ns("topology/is_hamiltonian_c14_3", 2, 100, || {
        is_hamiltonian(&c14_3)
    });
}
