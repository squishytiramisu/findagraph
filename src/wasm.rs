//! Zero-dependency WebAssembly (`wasm32-unknown-unknown`) C-ABI bridge for `findagraph`.
//!
//! Exposes the real, optimized Rust graph synthesis engine (`adaptive::solve_adaptive`),
//! declarative formula engine (`formula::FormulaConstraint`), `graph6` codec, and all 121
//! registered properties (`registry`) to the browser with zero external crates.

use std::cell::RefCell;
use std::slice;

use crate::adaptive::{
    solve_adaptive, BipartiteConstraint, BridgelessConstraint, ConnectedConstraint, Constraint,
    ExactDiameterConstraint, MaxDegreeConstraint, MinGirthConstraint, TriangleFreeConstraint,
};
use crate::builders::{regular_circulant, Rng};
use crate::formula::FormulaConstraint;
use crate::graph::BitGraph;
use crate::graph6::{decode_graph6, encode_graph6};
use crate::propagator::check_feasibility;
use crate::registry::{all_properties, eval_bool, eval_num};
use crate::schema::{Certificate, SearchResult, Spec};
use crate::spectral::adjacency_spectrum;

/// Largest vertex count the web app accepts. Matches `MAX_N` in `web/engine.js`.
const MAX_WEB_VERTICES: usize = 64;

thread_local! {
    static RESULT_BUF: RefCell<Vec<u8>> = RefCell::new(Vec::new());
}

fn set_result(bytes: Vec<u8>) {
    RESULT_BUF.with(|buf| {
        *buf.borrow_mut() = bytes;
    });
}

#[no_mangle]
pub extern "C" fn wasm_alloc(len: usize) -> *mut u8 {
    let mut v = Vec::<u8>::with_capacity(len.max(1));
    let ptr = v.as_mut_ptr();
    std::mem::forget(v);
    ptr
}

#[no_mangle]
pub unsafe extern "C" fn wasm_dealloc(ptr: *mut u8, len: usize) {
    if !ptr.is_null() && len > 0 {
        let _ = Vec::from_raw_parts(ptr, 0, len);
    }
}

#[no_mangle]
pub extern "C" fn wasm_result_ptr() -> *const u8 {
    RESULT_BUF.with(|buf| buf.borrow().as_ptr())
}

#[no_mangle]
pub extern "C" fn wasm_result_len() -> usize {
    RESULT_BUF.with(|buf| buf.borrow().len())
}

fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn write_props_json(out: &mut String, g: &BitGraph) {
    out.push('{');
    let mut first = true;
    for name in all_properties() {
        if !first {
            out.push(',');
        }
        first = false;
        push_json_str(out, name);
        out.push(':');
        if let Some(b) = eval_bool(g, name) {
            out.push_str(if b { "true" } else { "false" });
        } else if let Some(x) = eval_num(g, name) {
            if x.is_finite() {
                use std::fmt::Write;
                let _ = write!(out, "{x:.6}");
            } else {
                out.push_str("null");
            }
        } else {
            out.push_str("null");
        }
    }
    out.push('}');
}

fn write_error_json(msg: &str) {
    let mut out = String::with_capacity(msg.len() + 24);
    out.push_str("{\"ok\":false,\"error\":");
    push_json_str(&mut out, msg);
    out.push('}');
    set_result(out.into_bytes());
}

struct MinDegreeConstraint(usize);

impl Constraint for MinDegreeConstraint {
    fn name(&self) -> &str {
        "min_degree"
    }

    fn penalty(&self, g: &BitGraph) -> f64 {
        let mut pen = 0.0;
        for d in g.degrees() {
            if d < self.0 {
                pen += (self.0 - d) as f64;
            }
        }
        pen
    }

    fn verify(&self, g: &BitGraph) -> Certificate {
        let min_d = g.degrees().into_iter().min().unwrap_or(0);
        Certificate {
            property: "min_degree".to_string(),
            satisfied: min_d >= self.0,
            evidence: format!("min_degree={min_d} (target >= {})", self.0),
        }
    }
}

struct MaxDiameterConstraint(usize);

impl Constraint for MaxDiameterConstraint {
    fn name(&self) -> &str {
        "max_diameter"
    }

    fn penalty(&self, g: &BitGraph) -> f64 {
        match g.diameter() {
            Some(d) if d <= self.0 => 0.0,
            Some(d) => (d - self.0) as f64,
            None => (g.n() as f64) + 5.0,
        }
    }

    fn verify(&self, g: &BitGraph) -> Certificate {
        let d = g.diameter();
        Certificate {
            property: "max_diameter".to_string(),
            satisfied: d.map_or(false, |v| v <= self.0),
            evidence: match d {
                Some(v) => format!("diameter={v} (target <= {})", self.0),
                None => "disconnected".to_string(),
            },
        }
    }
}

fn random_graph_with_edges(n: usize, m: usize, rng: &mut Rng) -> BitGraph {
    let max_m = n.saturating_mul(n.saturating_sub(1)) / 2;
    let target = m.min(max_m);
    let mut g = BitGraph::empty(n);
    if target == 0 || n < 2 {
        return g;
    }
    let mut edges = Vec::with_capacity(max_m);
    for u in 0..n {
        for v in (u + 1)..n {
            edges.push((u, v));
        }
    }
    // Partial Fisher-Yates shuffle
    for i in 0..target {
        let j = i + rng.next_usize(edges.len() - i);
        edges.swap(i, j);
        let (u, v) = edges[i];
        g.add_edge(u, v);
    }
    g
}

fn random_regular_start(n: usize, k: usize, rng: &mut Rng) -> Option<BitGraph> {
    let mut g = regular_circulant(n, k)?;
    if n < 4 || k == 0 || k >= n - 1 {
        return Some(g);
    }
    // Perturb with random edge 2-switches so each restart explores a new basin.
    let mut edges = Vec::with_capacity(g.m());
    for u in 0..n {
        for v in (u + 1)..n {
            if g.has_edge(u, v) {
                edges.push((u, v));
            }
        }
    }
    let num_e = edges.len();
    if num_e < 2 {
        return Some(g);
    }
    for _ in 0..(num_e * 2) {
        let i = rng.next_usize(num_e);
        let j = rng.next_usize(num_e);
        if i == j {
            continue;
        }
        let (u, v) = edges[i];
        let (x, y) = edges[j];
        if u == x || u == y || v == x || v == y {
            continue;
        }
        if !g.has_edge(u, x) && !g.has_edge(v, y) && g.two_switch(u, v, x, y) {
            edges[i] = (u.min(x), u.max(x));
            edges[j] = (v.min(y), v.max(y));
        }
    }
    Some(g)
}

/// Evaluate all 121 registered properties and adjacency eigenvalues for a `graph6` string.
#[no_mangle]
pub unsafe extern "C" fn wasm_eval_all(ptr: *const u8, len: usize) -> i32 {
    if ptr.is_null() {
        write_error_json("null pointer");
        return 0;
    }
    let bytes = slice::from_raw_parts(ptr, len);
    let s = match std::str::from_utf8(bytes) {
        Ok(v) => v,
        Err(e) => {
            write_error_json(&format!("invalid utf-8: {e}"));
            return 0;
        }
    };
    let g = match decode_graph6(s) {
        Ok(graph) => graph,
        Err(e) => {
            write_error_json(&e);
            return 0;
        }
    };

    let mut out = String::with_capacity(4096);
    out.push_str("{\"ok\":true,\"graph6\":");
    push_json_str(&mut out, &encode_graph6(&g));
    out.push_str(",\"n\":");
    use std::fmt::Write;
    let _ = write!(out, "{}", g.n());
    out.push_str(",\"m\":");
    let _ = write!(out, "{}", g.m());
    out.push_str(",\"eigenvalues\":[");
    let eigs = adjacency_spectrum(&g);
    for (i, ev) in eigs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        if ev.is_finite() {
            let _ = write!(out, "{ev:.6}");
        } else {
            out.push('0');
        }
    }
    out.push_str("],\"props\":");
    write_props_json(&mut out, &g);
    out.push('}');
    set_result(out.into_bytes());
    1
}

struct ParsedRequest {
    n: usize,
    regular: Option<usize>,
    target_m: Option<usize>,
    connected: bool,
    bridgeless: bool,
    triangle_free: bool,
    bipartite: bool,
    girth_min: Option<usize>,
    diam_max: Option<usize>,
    diam_eq: Option<usize>,
    min_deg: Option<usize>,
    max_deg: Option<usize>,
    max_iters: usize,
    restarts: usize,
    seed: u64,
    formulas: Vec<String>,
}

fn parse_request(req: &str) -> Result<ParsedRequest, String> {
    let mut pr = ParsedRequest {
        n: 10,
        regular: None,
        target_m: None,
        connected: false,
        bridgeless: false,
        triangle_free: false,
        bipartite: false,
        girth_min: None,
        diam_max: None,
        diam_eq: None,
        min_deg: None,
        max_deg: None,
        max_iters: 6000,
        restarts: 3,
        seed: 42,
        formulas: Vec::new(),
    };
    for raw_line in req.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        let Some((k, v)) = line.split_once('=') else {
            continue;
        };
        let k = k.trim();
        let v = v.trim();
        if v.is_empty() {
            continue;
        }
        match k {
            "n" => {
                // Parse as `u64`: `usize` is only 32 bits on wasm.
                let n: u64 = v
                    .parse()
                    .map_err(|_| format!("invalid vertex count n={v}"))?;
                if n > MAX_WEB_VERTICES as u64 {
                    return Err(format!(
                        "n={n} is too large: the web app is limited to {MAX_WEB_VERTICES} vertices"
                    ));
                }
                pr.n = n as usize;
            }
            "regular" => pr.regular = v.parse::<usize>().ok(),
            "m" => pr.target_m = v.parse::<usize>().ok(),
            "connected" => pr.connected = v == "1" || v == "true",
            "bridgeless" => pr.bridgeless = v == "1" || v == "true",
            "triangle_free" => pr.triangle_free = v == "1" || v == "true",
            "bipartite" => pr.bipartite = v == "1" || v == "true",
            "girth_min" => pr.girth_min = v.parse::<usize>().ok(),
            "diameter_max" => pr.diam_max = v.parse::<usize>().ok(),
            "diameter_eq" => pr.diam_eq = v.parse::<usize>().ok(),
            "min_deg" => pr.min_deg = v.parse::<usize>().ok(),
            "max_deg" => pr.max_deg = v.parse::<usize>().ok(),
            "max_iters" => {
                if let Ok(x) = v.parse::<usize>() {
                    pr.max_iters = x.clamp(100, 200_000);
                }
            }
            "restarts" => {
                if let Ok(x) = v.parse::<usize>() {
                    pr.restarts = x.clamp(1, 50);
                }
            }
            "seed" => {
                if let Ok(x) = v.parse::<u64>() {
                    pr.seed = x;
                }
            }
            "formula" => pr.formulas.push(v.to_string()),
            _ => {}
        }
    }
    Ok(pr)
}

/// Extract simple positive top-level conjuncts from formula strings so the
/// exact Rust mathematical propagator (`check_feasibility`) catches them too.
fn apply_formula_atom_to_spec(spec: &mut Spec, atom: &str) {
    let t = atom.trim();
    if t.is_empty() || t.contains("||") || t.contains(" or ") || t.contains('(') || t.contains(')') {
        return;
    }
    match t {
        "is_planar" | "planar" | "is_planar == true" | "planar == true" => spec.planar = true,
        "is_bipartite" | "bipartite" | "is_bipartite == true" | "bipartite == true" => spec.bipartite = true,
        "is_triangle_free" | "triangle_free" | "is_triangle_free == true" => spec.triangle_free = true,
        "is_connected" | "connected" | "is_connected == true" => spec.connected = true,
        "is_bridgeless" | "bridgeless" | "is_bridgeless == true" => spec.bridgeless = true,
        "is_hamiltonian" | "hamiltonian" | "is_hamiltonian == true" => spec.hamiltonian = Some(true),
        "is_cubic" | "cubic" | "is_cubic == true" => spec.regular = spec.regular.or(Some(3)),
        _ => {
            for (op, is_eq, is_ge, is_le) in [
                ("==", true, false, false),
                (">=", false, true, false),
                ("<=", false, false, true),
            ] {
                if let Some((lhs, rhs)) = t.split_once(op) {
                    let l = lhs.trim();
                    let r = rhs.trim();
                    let val_u = r.parse::<usize>().ok();
                    let val_f = r.parse::<f64>().ok();
                    match l {
                        "girth" | "g" if (is_ge || is_eq) => {
                            if let Some(v) = val_u {
                                spec.min_girth = Some(spec.min_girth.map_or(v, |cur| cur.max(v)));
                            }
                        }
                        "diameter" | "diam" | "d" => {
                            if let Some(v) = val_u {
                                if is_eq {
                                    spec.exact_diameter = Some(v);
                                } else if is_le {
                                    spec.max_diameter = Some(v);
                                }
                            }
                        }
                        "vertex_connectivity" | "k" if (is_ge || is_eq) => {
                            if let Some(v) = val_u {
                                spec.min_vertex_conn = Some(v);
                            }
                        }
                        "max_degree" | "Delta" if (is_le || is_eq) => {
                            if let Some(v) = val_u {
                                spec.max_degree = Some(v);
                            }
                        }
                        "clique_number" | "omega" => {
                            if let Some(v) = val_u {
                                if is_eq {
                                    spec.exact_clique = Some(v);
                                } else if is_le {
                                    spec.max_clique = Some(v);
                                }
                            }
                        }
                        "independence_number" | "alpha" => {
                            if let Some(v) = val_u {
                                if is_eq {
                                    spec.exact_indep = Some(v);
                                } else if is_le {
                                    spec.max_indep = Some(v);
                                }
                            }
                        }
                        "chromatic_number" | "chi" => {
                            if let Some(v) = val_u {
                                if is_eq {
                                    spec.exact_chromatic = Some(v);
                                } else if is_le {
                                    spec.max_chromatic = Some(v);
                                }
                            }
                        }
                        "chromatic_index" if is_eq => {
                            if let Some(v) = val_u {
                                spec.exact_chromatic_index = Some(v);
                            }
                        }
                        "spectral_gap" if (is_ge || is_eq) => {
                            if let Some(v) = val_f {
                                spec.min_spectral_gap = Some(v);
                            }
                        }
                        "num_triangles" | "triangles" if is_eq && val_u == Some(0) => {
                            spec.triangle_free = true;
                        }
                        "num_bridges" | "bridges" if is_eq && val_u == Some(0) => {
                            spec.bridgeless = true;
                        }
                        _ => {}
                    }
                    break;
                }
            }
        }
    }
}

fn build_spec(pr: &ParsedRequest) -> Spec {
    let mut spec = Spec {
        n: pr.n,
        m: pr.target_m,
        regular: pr.regular,
        connected: pr.connected,
        bridgeless: pr.bridgeless,
        bipartite: pr.bipartite,
        triangle_free: pr.triangle_free,
        min_girth: pr.girth_min,
        max_diameter: pr.diam_max,
        exact_diameter: pr.diam_eq,
        max_degree: pr.max_deg,
        ..Spec::default()
    };
    for fsrc in &pr.formulas {
        for part in fsrc.split("&&") {
            for sub in part.split(" and ") {
                apply_formula_atom_to_spec(&mut spec, sub);
            }
        }
    }
    spec
}

fn write_unsat_json(reason: &str, conflicting: &[String], derivation: &[String]) {
    let mut out = String::with_capacity(512);
    out.push_str("{\"ok\":true,\"unsat\":true,\"found\":false,\"reason\":");
    push_json_str(&mut out, reason);
    out.push_str(",\"conflicting\":[");
    for (i, c) in conflicting.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(&mut out, c);
    }
    out.push_str("],\"derivation\":[");
    for (i, d) in derivation.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(&mut out, d);
    }
    out.push_str("]}");
    set_result(out.into_bytes());
}

/// Fast mathematical feasibility check using `propagator::check_feasibility`.
/// Returns JSON `{ ok: true, unsat: true, reason, conflicting, derivation }` when
/// a contradiction is mathematically proven, or `{ ok: true, unsat: false }`.
#[no_mangle]
pub unsafe extern "C" fn wasm_check_feasibility(ptr: *const u8, len: usize) -> i32 {
    if ptr.is_null() {
        write_error_json("null pointer");
        return 0;
    }
    let bytes = slice::from_raw_parts(ptr, len);
    let req = match std::str::from_utf8(bytes) {
        Ok(v) => v,
        Err(e) => {
            write_error_json(&format!("invalid utf-8: {e}"));
            return 0;
        }
    };
    let pr = match parse_request(req) {
        Ok(pr) => pr,
        Err(e) => {
            write_error_json(&e);
            return 0;
        }
    };
    let spec = build_spec(&pr);
    if let Some(SearchResult::Unsat {
        reason,
        conflicting,
        derivation,
    }) = check_feasibility(&spec)
    {
        write_unsat_json(&reason, &conflicting, &derivation);
        return 1;
    }
    set_result(b"{\"ok\":true,\"unsat\":false}".to_vec());
    1
}

/// Synthesize a graph using the real optimized Rust `adaptive::solve_adaptive` engine.
///
/// Input format: newline-delimited `key=value` lines.
#[no_mangle]
pub unsafe extern "C" fn wasm_synthesize(ptr: *const u8, len: usize) -> i32 {
    if ptr.is_null() {
        write_error_json("null pointer");
        return 0;
    }
    let bytes = slice::from_raw_parts(ptr, len);
    let req = match std::str::from_utf8(bytes) {
        Ok(v) => v,
        Err(e) => {
            write_error_json(&format!("invalid utf-8: {e}"));
            return 0;
        }
    };

    let pr = match parse_request(req) {
        Ok(pr) => pr,
        Err(e) => {
            write_error_json(&e);
            return 0;
        }
    };
    let n = pr.n;
    let regular = pr.regular;
    let target_m = pr.target_m;
    let connected = pr.connected;
    let bridgeless = pr.bridgeless;
    let triangle_free = pr.triangle_free;
    let bipartite = pr.bipartite;
    let girth_min = pr.girth_min;
    let diam_max = pr.diam_max;
    let diam_eq = pr.diam_eq;
    let min_deg = pr.min_deg;
    let max_deg = pr.max_deg;
    let max_iters = pr.max_iters;
    let restarts = pr.restarts;
    let seed = pr.seed;
    let formulas = pr.formulas;

    // 1. Run exact mathematical impossibility propagator BEFORE spending any SA steps.
    let spec = build_spec(&ParsedRequest {
        n,
        regular,
        target_m,
        connected,
        bridgeless,
        triangle_free,
        bipartite,
        girth_min,
        diam_max,
        diam_eq,
        min_deg,
        max_deg,
        max_iters,
        restarts,
        seed,
        formulas: formulas.clone(),
    });
    if let Some(SearchResult::Unsat {
        reason,
        conflicting,
        derivation,
    }) = check_feasibility(&spec)
    {
        write_unsat_json(&reason, &conflicting, &derivation);
        return 1;
    }

    let mut constraints: Vec<Box<dyn Constraint>> = Vec::new();
    if connected {
        constraints.push(Box::new(ConnectedConstraint));
    }
    if bridgeless {
        constraints.push(Box::new(BridgelessConstraint));
    }
    if triangle_free {
        constraints.push(Box::new(TriangleFreeConstraint));
    }
    if bipartite {
        constraints.push(Box::new(BipartiteConstraint));
    }
    if let Some(g) = girth_min {
        constraints.push(Box::new(MinGirthConstraint(g)));
    }
    if let Some(d) = diam_max {
        constraints.push(Box::new(MaxDiameterConstraint(d)));
    }
    if let Some(d) = diam_eq {
        constraints.push(Box::new(ExactDiameterConstraint(d)));
    }
    if let Some(d) = min_deg {
        constraints.push(Box::new(MinDegreeConstraint(d)));
    }
    if let Some(d) = max_deg {
        constraints.push(Box::new(MaxDegreeConstraint(d)));
    }

    for fsrc in &formulas {
        match FormulaConstraint::split_conjuncts(fsrc) {
            Ok(parts) => {
                for fc in parts {
                    constraints.push(Box::new(fc));
                }
            }
            Err(err) => {
                write_error_json(&format!("Formula error in '{fsrc}': {err}"));
                return 0;
            }
        }
    }

    if constraints.is_empty() {
        write_error_json("Add at least one constraint before synthesizing.");
        return 0;
    }

    let preserve_degrees = regular.is_some();
    let default_m = regular
        .map(|k| (n * k) / 2)
        .or(target_m)
        .unwrap_or_else(|| (n * 3 / 2).max(n.saturating_sub(1)));

    let mut best_res = None;
    let mut best_pen = f64::INFINITY;
    let mut total_iters = 0usize;
    let mut restarts_used = 0usize;

    for r in 0..restarts {
        restarts_used += 1;
        let run_seed = seed.wrapping_add((r as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut rng = Rng::new(run_seed);
        let init = if let Some(k) = regular {
            if r == 0 {
                match regular_circulant(n, k) {
                    Some(g) => g,
                    None => {
                        write_error_json(&format!("Could not initialize {k}-regular graph on n={n}"));
                        return 0;
                    }
                }
            } else {
                match random_regular_start(n, k, &mut rng) {
                    Some(g) => g,
                    None => {
                        write_error_json(&format!("Could not initialize {k}-regular graph on n={n}"));
                        return 0;
                    }
                }
            }
        } else {
            random_graph_with_edges(n, default_m, &mut rng)
        };

        let res = solve_adaptive(init, &constraints, preserve_degrees, max_iters, run_seed);
        total_iters += res.iterations;
        let pen: f64 = constraints.iter().map(|c| c.penalty(&res.graph)).sum();
        if res.found {
            best_pen = 0.0;
            best_res = Some(res);
            break;
        }
        if pen < best_pen {
            best_pen = pen;
            best_res = Some(res);
        }
    }

    let Some(res) = best_res else {
        write_error_json("Solver did not produce a result.");
        return 0;
    };

    let sat_count = res.certificates.iter().filter(|c| c.satisfied).count();
    let total_certs = res.certificates.len();

    let mut out = String::with_capacity(4096);
    use std::fmt::Write;
    out.push_str("{\"ok\":true,\"found\":");
    out.push_str(if res.found { "true" } else { "false" });
    out.push_str(",\"graph6\":");
    push_json_str(&mut out, &encode_graph6(&res.graph));
    let _ = write!(
        out,
        ",\"iterations\":{total_iters},\"restartsUsed\":{restarts_used},\"energy\":{best_pen:.6},\"satisfied\":{sat_count},\"total\":{total_certs},\"props\":"
    );
    write_props_json(&mut out, &res.graph);
    out.push('}');
    set_result(out.into_bytes());
    1
}

#[cfg(test)]
mod tests {
    use super::*;

    fn call(f: unsafe extern "C" fn(*const u8, usize) -> i32, req: &str) -> (i32, String) {
        let status = unsafe { f(req.as_ptr(), req.len()) };
        let json = RESULT_BUF.with(|buf| String::from_utf8(buf.borrow().clone()).unwrap());
        (status, json)
    }

    #[test]
    fn oversized_n_is_an_error_not_a_smaller_graph() {
        for n in ["65", "130", "5000000000"] {
            let req = format!("n={n}\nregular=2\nconnected=1");
            for f in [wasm_synthesize, wasm_check_feasibility] {
                let (status, json) = call(f, &req);
                assert_eq!(status, 0, "{json}");
                assert!(json.contains("\"ok\":false"), "{json}");
                assert!(json.contains(&format!("n={n} is too large")), "{json}");
                assert!(json.contains("limited to 64 vertices"), "{json}");
            }
        }
    }

    #[test]
    fn unparsable_n_is_an_error_not_the_default() {
        let (status, json) = call(wasm_synthesize, "n=-3\nconnected=1");
        assert_eq!(status, 0);
        assert!(json.contains("invalid vertex count n=-3"), "{json}");
    }

    #[test]
    fn largest_web_n_is_accepted() {
        // Feasibility only: synthesis also evaluates every property, which is slow at this size.
        let (status, json) = call(wasm_check_feasibility, "n=64\nregular=2\nconnected=1");
        assert_eq!(status, 1, "{json}");
        assert!(json.contains("\"unsat\":false"), "{json}");
    }
}
