//! Times whole requests, from the text of the query to the graph, the way the web page makes them.
//!
//! `cargo run --release --example speed`

use findagraph::property_info::FORMULA_PRESETS;
use findagraph::wasm::{wasm_result_len, wasm_result_ptr, wasm_synthesize};
use std::time::Instant;

/// Requests beside the presets, with their number of vertices.
const REQUESTS: &[(&str, usize, &str)] = &[
    ("cubic, girth 5", 14, "regular=3\nconnected=1\ngirth_min=5"),
    ("cubic, girth 6 (Heawood)", 14, "regular=3\nconnected=1\ngirth_min=6"),
    ("cubic, girth 7 (McGee)", 24, "regular=3\nconnected=1\ngirth_min=7"),
    ("4-regular, girth 5", 19, "regular=4\ngirth_min=5"),
    ("triangle-free, diameter 2", 12, "connected=1\ntriangle_free=1\ndiameter_eq=2\nmax_deg=4"),
    ("5-regular, diameter 2", 24, "regular=5\ndiameter_eq=2"),
    ("connected cubic", 1000, "regular=3\nconnected=1\nbridgeless=1"),
    ("cubic, girth 5", 200, "regular=3\ngirth_min=5"),
    ("cubic, girth 6", 100, "regular=3\ngirth_min=6"),
    ("sparse triangle-free", 500, "triangle_free=1\nm=1500"),
    ("R(4,4) > 17", 17, "formula=clique_number <= 3 && independence_number <= 3"),
    ("8 constraints", 20, "formula=size == 40 && num_triangles == 3 && diameter == 3 && is_connected && min_degree >= 2 && clique_number == 3 && chromatic_number == 3 && num_bridges == 0"),
    ("energy and matching", 16, "formula=graph_energy > 22 && max_matching_size == 7 && is_planar"),
    ("impossible: planar, dense", 20, "m=60\nformula=is_planar"),
    ("impossible: by theorems", 12, "formula=is_bipartite && is_hamiltonian && independence_number == 7"),
];

const SEEDS: u64 = 10;

fn main() {
    let mut requests: Vec<(String, usize, String)> =
        REQUESTS.iter().map(|&(label, n, lines)| (label.to_string(), n, lines.to_string())).collect();
    for p in FORMULA_PRESETS {
        requests.push((p.label.to_string(), 10, format!("formula={}", p.formula)));
        requests.push((p.label.to_string(), 24, format!("formula={}", p.formula)));
    }
    println!("{:<40} {:>5} {:>12} {:>12} {:>9} {:>10}", "request", "n", "median", "slowest", "answered", "ns/step");
    let mut total = 0.0;
    for (label, n, lines) in requests {
        let mut times = Vec::new();
        let (mut answered, mut steps) = (0, 0.0);
        for seed in 0..SEEDS {
            let request = format!("n={n}\nseed={seed}\n{lines}");
            let start = Instant::now();
            let answer = synthesize(&request);
            times.push(start.elapsed().as_secs_f64());
            answered += u32::from(answer.contains("\"found\":true") || answer.contains("\"unsat\":true"));
            let count = answer.split("\"iterations\":").nth(1).and_then(|s| s.split(',').next());
            steps += count.map_or(0.0, |s| s.parse().unwrap_or(0.0));
        }
        let sum: f64 = times.iter().sum();
        total += sum;
        times.sort_by(f64::total_cmp);
        println!(
            "{label:<40} {n:>5} {:>9.3} ms {:>9.3} ms {answered:>6}/{SEEDS} {:>10.0}",
            times[times.len() / 2] * 1e3,
            times[times.len() - 1] * 1e3,
            if steps > 0.0 { sum * 1e9 / steps } else { 0.0 },
        );
    }
    println!("total {:.1} ms", total * 1e3);
}

fn synthesize(request: &str) -> String {
    // SAFETY: the pointer and length describe `request`, and the result lives until the next call.
    unsafe {
        wasm_synthesize(request.as_ptr(), request.len());
        String::from_utf8_lossy(std::slice::from_raw_parts(wasm_result_ptr(), wasm_result_len())).into_owned()
    }
}
