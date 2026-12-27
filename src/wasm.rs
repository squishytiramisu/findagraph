//! Zero-dependency WebAssembly (`wasm32-unknown-unknown`) C-ABI bridge for `findagraph`.
//!
//! Exposes the real, optimized Rust graph synthesis engine (`adaptive::solve_adaptive`),
//! declarative formula engine (`formula::FormulaConstraint`), `graph6` codec, and all
//! registered properties (`registry`) to the browser with zero external crates.

use std::cell::RefCell;
use std::slice;

use crate::adaptive::{
    solve_adaptive, BipartiteConstraint, BridgelessConstraint, ConnectedConstraint, Constraint,
    ExactDiameterConstraint, MaxDegreeConstraint, MinGirthConstraint, TriangleFreeConstraint,
};
use crate::builders::{regular_circulant, Rng};
use crate::cat::{evaluate_graph, parameter::Value};
use crate::formula::{BoolExpr, CmpOp, FormulaConstraint, NumExpr};
use crate::bits::Bits;
use crate::graph::{check_vertex_count, Graph};
use crate::graph6::{decode_graph6, encode_graph6, graph6_vertex_count};
use crate::propagator::check_feasibility_with;
use crate::property_info::property_info;
use crate::registry::{
    eval_bool, eval_num, list_by_category, property_kind, resolve, PropertyKind,
};
use crate::schema::{Certificate, SearchResult, Spec};
use crate::spectral::{adjacency_spectrum, laplacian_spectrum};
use crate::theory::{compare_property, requirement, Requirement};
use crate::with_row_type;

thread_local! {
    static RESULT_BUF: RefCell<Vec<u8>> = RefCell::new(Vec::new());
    static LOADED: RefCell<Option<Box<dyn LoadedGraph>>> = RefCell::new(None);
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

/// The graph that `wasm_eval_property` and `wasm_spectrum` answer questions about, whatever its
/// row width.
trait LoadedGraph {
    /// JSON value of a registered property: `null` when it is undefined for this graph, and the
    /// string `infinity` when it is infinite.
    fn property_json(&self, name: &str) -> String;
    fn spectrum(&self, laplacian: bool) -> Vec<f64>;
}

impl<B: Bits> LoadedGraph for Graph<B> {
    fn property_json(&self, name: &str) -> String {
        if let Some(b) = eval_bool(self, name) {
            return b.to_string();
        }
        if evaluate_graph(self, name) == Some(Value::TooLarge) {
            return "\"too large\"".to_string();
        }
        match eval_num(self, name) {
            Some(x) if x.is_finite() => x.to_string(),
            Some(x) if x == f64::INFINITY => "\"infinity\"".to_string(),
            _ => "null".to_string(),
        }
    }

    fn spectrum(&self, laplacian: bool) -> Vec<f64> {
        if laplacian {
            laplacian_spectrum(self)
        } else {
            adjacency_spectrum(self)
        }
    }
}

fn write_error_json(msg: &str) {
    let mut out = String::with_capacity(msg.len() + 24);
    out.push_str("{\"ok\":false,\"error\":");
    push_json_str(&mut out, msg);
    out.push('}');
    set_result(out.into_bytes());
}

struct MinDegreeConstraint(usize);

impl<B: Bits> Constraint<B> for MinDegreeConstraint {
    fn name(&self) -> &str {
        "min_degree"
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
        let mut pen = 0.0;
        for d in g.degrees() {
            if d < self.0 {
                pen += (self.0 - d) as f64;
            }
        }
        pen
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
        let min_d = g.degrees().into_iter().min().unwrap_or(0);
        Certificate {
            property: "min_degree".to_string(),
            satisfied: min_d >= self.0,
            evidence: format!("min_degree={min_d} (target >= {})", self.0),
        }
    }
}

struct MaxDiameterConstraint(usize);

impl<B: Bits> Constraint<B> for MaxDiameterConstraint {
    fn name(&self) -> &str {
        "max_diameter"
    }

    fn penalty(&self, g: &Graph<B>) -> f64 {
        match g.diameter() {
            Some(d) if d <= self.0 => 0.0,
            Some(d) => (d - self.0) as f64,
            None => (g.n() as f64) + 5.0,
        }
    }

    fn verify(&self, g: &Graph<B>) -> Certificate {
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

fn random_graph_with_edges<B: Bits>(n: usize, m: usize, rng: &mut Rng) -> Graph<B> {
    let max_m = n.saturating_mul(n.saturating_sub(1)) / 2;
    let target = m.min(max_m);
    let mut g = Graph::empty(n);
    if target == 0 || n < 2 {
        return g;
    }
    if n > 128 && target <= max_m / 2 {
        // Listing every pair would take a gigabyte at the largest sizes.
        let mut added = 0;
        while added < target {
            let (u, v) = (rng.next_usize(n), rng.next_usize(n));
            if u != v && !g.has_edge(u, v) {
                g.add_edge(u, v);
                added += 1;
            }
        }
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

fn random_regular_start<B: Bits>(n: usize, k: usize, rng: &mut Rng) -> Option<Graph<B>> {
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

/// Read the UTF-8 argument of an exported function, reporting a bad one as an error result.
unsafe fn read_input<'a>(ptr: *const u8, len: usize) -> Option<&'a str> {
    if ptr.is_null() {
        write_error_json("null pointer");
        return None;
    }
    match std::str::from_utf8(slice::from_raw_parts(ptr, len)) {
        Ok(s) => Some(s),
        Err(e) => {
            write_error_json(&format!("invalid utf-8: {e}"));
            None
        }
    }
}

/// Store the result of an exported function and return its status code.
fn finish(result: Result<String, String>) -> i32 {
    match result {
        Ok(json) => {
            set_result(json.into_bytes());
            1
        }
        Err(e) => {
            write_error_json(&e);
            0
        }
    }
}

fn load_graph(g6: &str) -> Result<Box<dyn LoadedGraph>, String> {
    let n = graph6_vertex_count(g6)?;
    check_vertex_count(n)?;
    with_row_type!(n, B => Ok(Box::new(decode_graph6::<B>(g6)?)))
}

/// Decode a `graph6` string for later `wasm_eval_property` and `wasm_spectrum` calls.
#[no_mangle]
pub unsafe extern "C" fn wasm_load_graph(ptr: *const u8, len: usize) -> i32 {
    let Some(g6) = read_input(ptr, len) else {
        return 0;
    };
    finish(load_graph(g6).map(|g| {
        LOADED.with(|loaded| *loaded.borrow_mut() = Some(g));
        "{\"ok\":true}".to_string()
    }))
}

fn with_loaded(f: impl FnOnce(&dyn LoadedGraph) -> Result<String, String>) -> i32 {
    finish(LOADED.with(|loaded| match loaded.borrow().as_deref() {
        Some(g) => f(g),
        None => Err("no graph loaded".to_string()),
    }))
}

/// List every registered property as JSON `{ ok, value: [{ id, label, category, kind, group, desc }] }`,
/// in display order. `kind` is `num` or `bool`.
#[no_mangle]
pub extern "C" fn wasm_list_properties() -> i32 {
    let mut out = String::from("{\"ok\":true,\"value\":[");
    for (category, names) in list_by_category() {
        for info in property_info().filter(|info| names.contains(&info.name)) {
            if !out.ends_with('[') {
                out.push(',');
            }
            let kind = match property_kind(info.name) {
                Some(PropertyKind::Boolean) => "bool",
                _ => "num",
            };
            for (i, (key, text)) in [
                ("id", info.name),
                ("label", info.label),
                ("category", category),
                ("kind", kind),
                ("group", info.group),
                ("desc", info.description),
            ]
            .into_iter()
            .enumerate()
            {
                out.push_str(if i == 0 { "{" } else { "," });
                push_json_str(&mut out, key);
                out.push(':');
                push_json_str(&mut out, text);
            }
            out.push('}');
        }
    }
    out.push_str("]}");
    finish(Ok(out))
}

/// Evaluate one registered property, named by the input, of the loaded graph.
#[no_mangle]
pub unsafe extern "C" fn wasm_eval_property(ptr: *const u8, len: usize) -> i32 {
    let Some(name) = read_input(ptr, len) else {
        return 0;
    };
    with_loaded(|g| {
        let (name, _) = resolve(name)?;
        Ok(format!("{{\"ok\":true,\"value\":{}}}", g.property_json(&name)))
    })
}

/// Eigenvalues of the loaded graph's `adjacency` or `laplacian` matrix, as named by the input.
#[no_mangle]
pub unsafe extern "C" fn wasm_spectrum(ptr: *const u8, len: usize) -> i32 {
    let Some(kind) = read_input(ptr, len) else {
        return 0;
    };
    with_loaded(|g| {
        let values: Vec<String> = g
            .spectrum(kind == "laplacian")
            .iter()
            .map(f64::to_string)
            .collect();
        Ok(format!("{{\"ok\":true,\"value\":[{}]}}", values.join(",")))
    })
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
                check_vertex_count(usize::try_from(n).unwrap_or(usize::MAX))?;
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

/// Parse every formula into its top-level conjuncts.
fn parse_formulas(sources: &[String]) -> Result<Vec<FormulaConstraint>, String> {
    let mut parts = Vec::new();
    for src in sources {
        let conjuncts = FormulaConstraint::split_conjuncts(src)
            .map_err(|err| format!("Formula error in '{src}': {err}"))?;
        parts.extend(conjuncts);
    }
    Ok(parts)
}

/// Copy a conjunct that every solution must satisfy into `spec`, when `spec` can express it, so
/// the exact mathematical propagator (`check_feasibility`) takes it into account.
fn apply_conjunct_to_spec(spec: &mut Spec, conjunct: &BoolExpr) {
    let (name, op, value) = match conjunct {
        BoolExpr::BoolProp(name) => {
            match name.as_str() {
                "is_planar" => spec.planar = true,
                "is_bipartite" => spec.bipartite = true,
                "is_triangle_free" => spec.triangle_free = true,
                "is_connected" => spec.connected = true,
                "is_bridgeless" => spec.bridgeless = true,
                "is_hamiltonian" => spec.hamiltonian = Some(true),
                "is_cubic" => spec.regular = spec.regular.or(Some(3)),
                _ => {}
            }
            return;
        }
        BoolExpr::Cmp {
            op: op @ (CmpOp::Eq | CmpOp::Ge | CmpOp::Le),
            lhs: NumExpr::Prop(name),
            rhs: NumExpr::Lit(value),
        } => (name.as_str(), *op, *value),
        _ => return,
    };
    if name == "spectral_gap" && op != CmpOp::Le {
        spec.min_spectral_gap = Some(value);
        return;
    }
    if value < 0.0 || value.fract() != 0.0 || value > 1e6 {
        return;
    }
    let v = value as usize;
    match (name, op) {
        ("girth", CmpOp::Ge | CmpOp::Eq) => {
            spec.min_girth = Some(spec.min_girth.map_or(v, |cur| cur.max(v)));
        }
        ("diameter", CmpOp::Eq) => spec.exact_diameter = Some(v),
        ("diameter", CmpOp::Le) => spec.max_diameter = Some(v),
        ("vertex_connectivity", CmpOp::Ge | CmpOp::Eq) => spec.min_vertex_conn = Some(v),
        ("max_degree", CmpOp::Le | CmpOp::Eq) => spec.max_degree = Some(v),
        ("clique_number", CmpOp::Eq) => spec.exact_clique = Some(v),
        ("clique_number", CmpOp::Le) => spec.max_clique = Some(v),
        ("independence_number", CmpOp::Eq) => spec.exact_indep = Some(v),
        ("independence_number", CmpOp::Le) => spec.max_indep = Some(v),
        ("chromatic_number", CmpOp::Eq) => spec.exact_chromatic = Some(v),
        ("chromatic_number", CmpOp::Le) => spec.max_chromatic = Some(v),
        ("chromatic_index", CmpOp::Eq) => spec.exact_chromatic_index = Some(v),
        ("num_triangles", CmpOp::Eq) if v == 0 => spec.triangle_free = true,
        ("num_bridges", CmpOp::Eq) if v == 0 => spec.bridgeless = true,
        _ => {}
    }
}

fn build_spec(pr: &ParsedRequest, conjuncts: &[FormulaConstraint]) -> Spec {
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
    for conjunct in conjuncts {
        apply_conjunct_to_spec(&mut spec, conjunct.expr());
    }
    spec
}

/// Prove that no graph matches the request, if the direct rules or the theorems show it.
fn check_request(pr: &ParsedRequest, conjuncts: &[FormulaConstraint]) -> Option<SearchResult> {
    let mut formulas: Vec<Requirement> = conjuncts.iter().map(|c| requirement(c.expr().clone())).collect();
    if let Some(d) = pr.min_deg {
        formulas.push(requirement(compare_property("min_degree", CmpOp::Ge, d as f64)));
    }
    check_feasibility_with(&build_spec(pr, conjuncts), &formulas)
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

/// Fast mathematical feasibility check using `propagator::check_feasibility_with`.
/// Returns JSON `{ ok: true, unsat: true, reason, conflicting, derivation }` when
/// a contradiction is mathematically proven, or `{ ok: true, unsat: false }`.
#[no_mangle]
pub unsafe extern "C" fn wasm_check_feasibility(ptr: *const u8, len: usize) -> i32 {
    let Some(req) = read_input(ptr, len) else {
        return 0;
    };
    let pr = match parse_request(req) {
        Ok(pr) => pr,
        Err(e) => {
            write_error_json(&e);
            return 0;
        }
    };
    let conjuncts = match parse_formulas(&pr.formulas) {
        Ok(conjuncts) => conjuncts,
        Err(e) => {
            write_error_json(&e);
            return 0;
        }
    };
    if let Some(SearchResult::Unsat {
        reason,
        conflicting,
        derivation,
    }) = check_request(&pr, &conjuncts)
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
    let Some(req) = read_input(ptr, len) else {
        return 0;
    };

    let pr = match parse_request(req) {
        Ok(pr) => pr,
        Err(e) => {
            write_error_json(&e);
            return 0;
        }
    };
    with_row_type!(pr.n, B => synthesize::<B>(pr))
}

fn synthesize<B: Bits>(pr: ParsedRequest) -> i32 {
    let conjuncts = match parse_formulas(&pr.formulas) {
        Ok(conjuncts) => conjuncts,
        Err(e) => {
            write_error_json(&e);
            return 0;
        }
    };

    // Run the exact mathematical impossibility propagator BEFORE spending any SA steps.
    if let Some(SearchResult::Unsat {
        reason,
        conflicting,
        derivation,
    }) = check_request(&pr, &conjuncts)
    {
        write_unsat_json(&reason, &conflicting, &derivation);
        return 1;
    }

    let ParsedRequest {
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
        formulas: _,
    } = pr;

    let mut constraints: Vec<Box<dyn Constraint<B>>> = Vec::new();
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

    for conjunct in conjuncts {
        constraints.push(Box::new(conjunct));
    }
    // A requested edge count is a requirement, not only the size of the starting graph. A requested
    // degree already fixes it.
    if let (Some(m), None) = (target_m, regular) {
        let size = FormulaConstraint::parse(&format!("size == {m}")).expect("size is a property");
        constraints.push(Box::new(size));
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
        ",\"iterations\":{total_iters},\"restartsUsed\":{restarts_used},\"energy\":{best_pen:.6},\"satisfied\":{sat_count},\"total\":{total_certs}}}"
    );
    set_result(out.into_bytes());
    1
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::registry::all_properties;

    fn call(f: unsafe extern "C" fn(*const u8, usize) -> i32, req: &str) -> (i32, String) {
        let status = unsafe { f(req.as_ptr(), req.len()) };
        let json = RESULT_BUF.with(|buf| String::from_utf8(buf.borrow().clone()).unwrap());
        (status, json)
    }

    #[test]
    fn oversized_n_is_an_error_not_a_smaller_graph() {
        for n in ["16001", "5000000000"] {
            let req = format!("n={n}\nregular=2\nconnected=1");
            for f in [wasm_synthesize, wasm_check_feasibility] {
                let (status, json) = call(f, &req);
                assert_eq!(status, 0, "{json}");
                assert!(json.contains("\"ok\":false"), "{json}");
                assert!(json.contains("limited to 16000 vertices"), "{json}");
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
    fn formulas_are_checked_against_the_theorems() {
        for f in [wasm_synthesize, wasm_check_feasibility] {
            let (status, json) = call(f, "n=12\nconnected=1\nformula=is_planar and chromatic_number == 5");
            assert_eq!(status, 1, "{json}");
            assert!(json.contains("\"unsat\":true"), "{json}");
            assert!(json.contains("No graph has: Planar with χ ≥ 5 (result 118). "), "{json}");
        }
        let (_, json) = call(wasm_check_feasibility, "n=10\nmin_deg=6\nformula=is_planar");
        assert!(json.contains("min_degree >= 6"), "{json}");
    }

    #[test]
    fn synthesizes_past_128_vertices() {
        for req in [
            "n=300\nregular=3\nconnected=1\ngirth_min=5",
            "n=300\nm=450\nbipartite=1\nmax_iters=50000",
        ] {
            let (status, json) = call(wasm_synthesize, req);
            assert_eq!(status, 1, "{json}");
            assert!(json.contains("\"found\":true"), "{json}");
        }
    }

    #[test]
    fn invalid_formulas_are_errors() {
        for f in [wasm_synthesize, wasm_check_feasibility] {
            let (status, json) = call(f, "n=8\nregular=3\nformula=girht >= 3");
            assert_eq!(status, 0, "{json}");
            assert!(json.contains("unknown property 'girht'"), "{json}");
        }
    }

    #[test]
    fn formulas_can_use_aliases_booleans_and_functions() {
        for formula in [
            "chi >= 3",
            "is_hamiltonian == true",
            "is_bipartite == false && floor(sqrt(n)) == 2",
        ] {
            let (status, json) = call(wasm_synthesize, &format!("n=8\nregular=3\nformula={formula}"));
            assert_eq!(status, 1, "{json}");
            assert!(json.contains("\"found\":true"), "{formula}: {json}");
        }
    }

    #[test]
    fn only_required_conjuncts_reach_the_impossibility_check() {
        // K6 (m = 15) is not planar.
        let unsat = |formula: &str| {
            let (_, json) = call(wasm_check_feasibility, &format!("n=6\nm=15\nformula={formula}"));
            json.contains("\"unsat\":true")
        };
        assert!(unsat("is_planar"));
        assert!(unsat("order == 6 && (planar == true and girth >= 3)"));
        assert!(!unsat("is_complete || is_connected && is_planar"));
        assert!(!unsat("!(is_cubic && is_planar && is_tree)"));
    }

    #[test]
    fn infinite_property_values_give_valid_json() {
        let (_, json) = call(wasm_synthesize, "n=5\nmax_iters=200\nformula=is_tree && girth <= 4");
        assert!(json.contains("\"found\":false"), "{json}");
        assert!(!json.contains("inf"), "{json}");
    }

    #[test]
    fn lists_every_property_with_its_text() {
        assert_eq!(wasm_list_properties(), 1);
        let json = RESULT_BUF.with(|b| String::from_utf8(b.borrow().clone()).unwrap());
        assert_eq!(json.matches("{\"id\":").count(), all_properties().len());
        assert!(json.starts_with("{\"ok\":true,\"value\":[{\"id\":\"order\",\"label\":\"Order\""), "{json}");
        assert!(json.contains("\"id\":\"is_interval\",\"label\":\"Interval Graph\",\"category\":\"classes\",\"kind\":\"bool\""));
    }

    #[test]
    fn evaluates_properties_of_a_loaded_graph() {
        assert!(call(wasm_eval_property, "girth").1.contains("no graph loaded"));
        for n in [10, 200, 1000] {
            let g = regular_circulant::<crate::bits::Wide<16>>(n, 2).unwrap();
            assert_eq!(call(wasm_load_graph, &encode_graph6(&g)).0, 1);
            let value = |name: &str| call(wasm_eval_property, name).1;
            assert_eq!(value("girth"), format!("{{\"ok\":true,\"value\":{n}}}"));
            assert_eq!(value("is_bipartite"), "{\"ok\":true,\"value\":true}");
            assert!(value("girht").contains("unknown property"));
        }
        assert_eq!(call(wasm_load_graph, &encode_graph6(&regular_circulant::<u128>(4, 2).unwrap())).0, 1);
        let json = call(wasm_spectrum, "laplacian").1;
        let values: Vec<f64> = json[json.find('[').unwrap() + 1..json.find(']').unwrap()]
            .split(',')
            .map(|x| x.parse().unwrap())
            .collect();
        for (got, want) in values.iter().zip([0.0, 2.0, 2.0, 4.0]) {
            assert!((got - want).abs() < 1e-9, "{json}");
        }
    }

    #[test]
    fn a_requested_edge_count_holds_beside_other_constraints() {
        let (_, json) = call(wasm_synthesize, "n=12\nm=20\ntriangle_free=true\nseed=1");
        assert!(json.contains("\"found\":true"), "{json}");
        // Triangle freeness and the edge count.
        assert!(json.contains("\"satisfied\":2,\"total\":2"), "{json}");
    }
}
