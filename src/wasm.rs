//! The functions that the web page calls in the WebAssembly build.
//!
//! Each takes UTF-8 text and leaves JSON that [`wasm_result_ptr`] and [`wasm_result_len`] locate.
//! It returns 1, or 0 if the JSON is `{ ok: false, error }`.

pub mod joint;
pub mod kinds;

use std::cell::RefCell;
use std::slice;

use crate::search::constraints::Constraint;
use crate::cat::functor::{complement, square, Functor, FUNCTORS};
use crate::cat::parameter::{Accepts, Applied, Cost, Parameter, Value};
use crate::cat::structure::{Kind, Structure};
use crate::cat::{evaluate_graph, find, listed_name, parameters};
use crate::query::formula::{
    eval_formula, eval_number, parse_expression, penalty_formula, BoolExpr, CmpOp, Expr, FormulaConstraint, Func,
    NumExpr, Subject, ALIASES,
};
use crate::graph::bits::Bits;
use crate::graph::{check_vertex_count, Graph};
use crate::graph::graph6::{decode_graph6, encode_graph6, graph6_vertex_count};
use crate::search::{self, portfolio::{self, Answer, Query}};
use crate::proof::propagator::check_feasibility_with;
use crate::props::info::{property_info, FORMULA_PRESETS};
use crate::props::hard::HARD_PROPERTIES;
use crate::query::{self, Other};
use crate::props::registry::{eval_bool, eval_num, property_kind, PropertyKind};
use crate::query::spec::{SearchResult, Spec};
use crate::props::spectral::{adjacency_spectrum, laplacian_spectrum};
use crate::proof::theory::{requirement, Requirement};
use crate::with_row_type;

thread_local! {
    static RESULT_BUF: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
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

/// # Safety
/// `ptr` must come from [`wasm_alloc`] with the same `len`, and not be used again.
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

pub(crate) fn push_json_str(out: &mut String, s: &str) {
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

/// Text as a JSON string.
pub(crate) fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    push_json_str(&mut out, s);
    out
}

/// The items as a JSON list.
pub(crate) fn json_list(items: impl Iterator<Item = String>) -> String {
    format!("[{}]", items.collect::<Vec<_>>().join(","))
}

/// JSON for the value of a numeric property: a number, or one of the strings `infinity`,
/// `overflow` and `-overflow`, which JSON numbers cannot express.
fn json_property_num(name: &str, x: f64) -> String {
    let base = name.split('(').next().unwrap_or(name);
    match x {
        _ if x.is_finite() => x.to_string(),
        _ if x.is_nan() => "null".to_string(),
        _ if crate::query::formula::CAN_BE_INFINITE.contains(&base) => "\"infinity\"".to_string(),
        _ if x > 0.0 => "\"overflow\"".to_string(),
        _ => "\"-overflow\"".to_string(),
    }
}

/// The graph that `wasm_eval_property` and `wasm_spectrum` answer questions about, whatever its
/// row width or kind.
trait LoadedGraph {
    fn kind(&self) -> Kind;
    /// JSON value of a property under its canonical name, as [`json_property_num`] writes it:
    /// `null` when it is undefined for this graph, and the string `too large` when it takes more
    /// memory than there is.
    fn property_json(&self, name: &str) -> String;
    fn spectrum(&self, laplacian: bool) -> Vec<f64>;
}

impl LoadedGraph for Structure {
    fn kind(&self) -> Kind {
        self.kind
    }

    fn property_json(&self, name: &str) -> String {
        match Applied::parse(name).ok().and_then(|applied| crate::cat::evaluate(self, &applied)) {
            Some(Value::Flag(b)) => b.to_string(),
            Some(Value::Num(x)) => json_property_num(name, x),
            Some(Value::TooLarge) => "\"too large\"".to_string(),
            Some(Value::Undefined) => "null".to_string(),
            None => with_row_type!(self.n, B => self.underlying().to_graph::<B>().property_json(name)),
        }
    }

    fn spectrum(&self, laplacian: bool) -> Vec<f64> {
        with_row_type!(self.n, B => self.underlying().to_graph::<B>().spectrum(laplacian))
    }
}

/// Whether the graph that a property is applied to, such as `line(G)`, is too large to build.
fn construction_is_too_large<B: Bits>(g: &Graph<B>, name: &str) -> bool {
    let Ok(applied) = Applied::parse(name) else { return false };
    !applied.functors.is_empty()
        && applied
            .transform(&Structure::from_graph(g))
            .is_none_or(|s| check_vertex_count(s.n).is_err())
}

impl<B: Bits> LoadedGraph for Graph<B> {
    fn kind(&self) -> Kind {
        Kind::Simple
    }

    fn property_json(&self, name: &str) -> String {
        if let Some(b) = eval_bool(self, name) {
            return b.to_string();
        }
        if let Some(x) = eval_num(self, name) {
            return json_property_num(name, x);
        }
        if evaluate_graph(self, name) == Some(Value::TooLarge) || construction_is_too_large(self, name) {
            return "\"too large\"".to_string();
        }
        "null".to_string()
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

/// Read the UTF-8 argument of an exported function, reporting a bad one as an error result.
pub(crate) unsafe fn read_input<'a>(ptr: *const u8, len: usize) -> Option<&'a str> {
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
pub(crate) fn finish(result: Result<String, String>) -> i32 {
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
///
/// # Safety
/// `ptr` must be null or point to `len` readable bytes.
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

/// Read the text form of a graph of any kind for later `wasm_eval_property` calls.
///
/// # Safety
/// `ptr` must be null or point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wasm_load_structure(ptr: *const u8, len: usize) -> i32 {
    let Some(text) = read_input(ptr, len) else {
        return 0;
    };
    finish(Structure::parse(text).map(|s| {
        LOADED.with(|loaded| *loaded.borrow_mut() = Some(Box::new(s)));
        "{\"ok\":true}".to_string()
    }))
}

fn with_loaded(f: impl FnOnce(&dyn LoadedGraph) -> Result<String, String>) -> i32 {
    finish(LOADED.with(|loaded| match loaded.borrow().as_deref() {
        Some(g) => f(g),
        None => Err("no graph loaded".to_string()),
    }))
}

/// What a property accepts in parentheses, as a JSON list of `{ name, type, min, max, value }`.
/// `type` is `whole`, `real` or `graph`, and only numbers have a range.
fn arguments_json(p: &Parameter) -> String {
    json_list(p.accepts.iter().zip(p.example.split(',')).map(|(accepts, value)| {
        let (name, kind, range) = match *accepts {
            Accepts::Whole { name, min, max } => (name, "whole", format!(",\"min\":{min},\"max\":{max}")),
            Accepts::Real { name, min, max } => (name, "real", format!(",\"min\":{min},\"max\":{max}")),
            Accepts::Pattern { name } => (name, "graph", String::new()),
        };
        format!("{{\"name\":{},\"type\":\"{kind}\"{range},\"value\":{}}}", json_str(name), json_str(value.trim()))
    }))
}

struct ListedProperty<'a> {
    id: &'a str,
    label: &'a str,
    group: &'a str,
    description: &'a str,
    boolean: bool,
    /// Whether it can take long, so that others should be computed first.
    slow: bool,
    /// Whether it is about the underlying simple graph.
    underlying: bool,
    parameter: Option<&'a Parameter>,
}

impl ListedProperty<'_> {
    fn json(&self) -> String {
        format!(
            "{{\"id\":{},\"base\":{},\"label\":{},\"kind\":\"{}\",\"group\":{},\"desc\":{},\"slow\":{},\"underlying\":{},\"args\":{}}}",
            json_str(self.id),
            json_str(self.id.split('(').next().unwrap_or(self.id)),
            json_str(self.label),
            if self.boolean { "bool" } else { "num" },
            json_str(self.group),
            json_str(self.description),
            self.slow,
            self.underlying,
            self.parameter.map_or("[]".to_string(), arguments_json),
        )
    }
}

/// List the properties of a kind of graph, such as `simple`, as JSON `{ ok, value: [{ id, base,
/// label, kind, group, desc, slow, underlying, args }] }` in display order. `id` is the name with
/// example arguments, `base` the name alone, and `kind` is `num` or `bool`. Properties of simple
/// graphs apply to the underlying graph of the other kinds.
///
/// # Safety
/// `ptr` must be null or point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wasm_list_properties(ptr: *const u8, len: usize) -> i32 {
    let Some(kind) = read_input(ptr, len) else {
        return 0;
    };
    finish(parse_kind(kind).map(|kind| {
        let own = parameters().filter(|p| p.kind == kind && kind != Kind::Simple).map(|p| {
            ListedProperty {
                id: &listed_name(p),
                label: p.label,
                group: p.group,
                description: p.description,
                boolean: p.boolean,
                slow: p.cost == Cost::High,
                underlying: false,
                parameter: Some(p),
            }
            .json()
        });
        let simple = property_info().filter(|info| kind == Kind::Simple || find(kind, info.name).is_none());
        let simple = simple.map(|info| {
            let parameter = find(Kind::Simple, info.name.split('(').next().unwrap_or(info.name));
            ListedProperty {
                id: info.name,
                label: info.label,
                group: info.group,
                description: info.description,
                boolean: property_kind(info.name) == Some(PropertyKind::Boolean),
                slow: HARD_PROPERTIES.contains(&info.name) || parameter.is_some_and(|p| p.cost == Cost::High),
                underlying: kind != Kind::Simple,
                parameter,
            }
            .json()
        });
        format!("{{\"ok\":true,\"value\":{}}}", json_list(own.chain(simple)))
    }))
}

pub(crate) fn parse_kind(name: &str) -> Result<Kind, String> {
    Kind::from_name(name).ok_or_else(|| format!("unknown kind of graph '{name}'"))
}

/// What formulas can contain besides properties, as JSON `{ ok, functions: [name], aliases:
/// [{ name, means }], constructions: [{ name, desc }], presets: [{ label, formula, desc }] }`.
#[no_mangle]
pub extern "C" fn wasm_list_vocabulary() -> i32 {
    let entry = |keys: [&str; 2], a: &str, b: &str| {
        format!("{{\"{}\":{},\"{}\":{}}}", keys[0], json_str(a), keys[1], json_str(b))
    };
    finish(Ok(format!(
        "{{\"ok\":true,\"functions\":{},\"aliases\":{},\"constructions\":{},\"presets\":{}}}",
        json_list(Func::TABLE.iter().map(|row| json_str(row.0))),
        json_list(ALIASES.iter().map(|(alias, target)| entry(["name", "means"], alias, target))),
        json_list(FUNCTORS.iter().map(|(name, _, text)| entry(["name", "desc"], name, text))),
        json_list(FORMULA_PRESETS.iter().map(|p| {
            format!(
                "{{\"label\":{},\"formula\":{},\"desc\":{}}}",
                json_str(p.label),
                json_str(p.formula),
                json_str(p.description)
            )
        })),
    )))
}

/// Read a query of the web page. Returns `{ ok, controls, constraints, formulas }`: `controls` has
/// the keys of a request for [`wasm_synthesize`] with their numbers, `constraints` are `{ name, op,
/// target, boolean }` for one property each, where `op` is `true` or `false` for a boolean one, and
/// `formulas` are `{ src, properties }` for the rest.
///
/// # Safety
/// `ptr` must be null or point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wasm_parse_query(ptr: *const u8, len: usize) -> i32 {
    let Some(input) = read_input(ptr, len) else {
        return 0;
    };
    finish(query::parse(input).and_then(|q| {
        let controls: Vec<String> = q.controls.iter().map(|(key, value)| format!("\"{key}\":{value}")).collect();
        let (mut constraints, mut formulas) = (Vec::new(), Vec::new());
        for other in &q.others {
            match other {
                Other::Number { name, op, value } => constraints.push(format!(
                    "{{\"name\":{},\"op\":\"{}\",\"target\":{value},\"boolean\":false}}",
                    json_str(name),
                    op.symbol()
                )),
                Other::Flag { name, value } => constraints.push(format!(
                    "{{\"name\":{},\"op\":\"{value}\",\"target\":null,\"boolean\":true}}",
                    json_str(name)
                )),
                Other::Formula(src) => {
                    let names = properties_of(&parse_expression(Kind::Simple, src)?);
                    formulas.push(format!(
                        "{{\"src\":{},\"properties\":{}}}",
                        json_str(src),
                        json_list(names.iter().map(|name| json_str(name)))
                    ));
                }
            }
        }
        Ok(format!(
            "{{\"ok\":true,\"controls\":{{{}}},\"constraints\":{},\"formulas\":{}}}",
            controls.join(","),
            json_list(constraints.into_iter()),
            json_list(formulas.into_iter()),
        ))
    }))
}

/// The query for a request in the form that [`wasm_synthesize`] takes, as `{ ok, value }`.
///
/// # Safety
/// `ptr` must be null or point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wasm_write_query(ptr: *const u8, len: usize) -> i32 {
    let Some(request) = read_input(ptr, len) else {
        return 0;
    };
    finish(Ok(format!("{{\"ok\":true,\"value\":{}}}", json_str(&query::write(request)))))
}

/// Split off the first line, which names the kind of graph that the rest is about.
fn split_kind(input: &str) -> Result<(Kind, &str), String> {
    let (kind, rest) = input.split_once('\n').ok_or("expected a kind of graph and a formula")?;
    Ok((parse_kind(kind)?, rest))
}

/// Check a formula without evaluating it. The input is the kind of graph on the first line and the
/// formula on the others. Returns `{ ok, type, properties, hint }`: `type` is `bool` or `num`,
/// `properties` are the canonical names of all properties used, and `hint` says why a bare number
/// is not a condition.
///
/// # Safety
/// `ptr` must be null or point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wasm_check_formula(ptr: *const u8, len: usize) -> i32 {
    let Some(input) = read_input(ptr, len) else {
        return 0;
    };
    finish(split_kind(input).and_then(|(kind, formula)| {
        let expr = parse_expression(kind, formula)?;
        let hint = expr.clone().into_bool().err();
        Ok(format!(
            "{{\"ok\":true,\"type\":\"{}\",\"properties\":{},\"hint\":{}}}",
            if hint.is_none() { "bool" } else { "num" },
            json_list(properties_of(&expr).iter().map(|name| json_str(name))),
            hint.map_or("null".to_string(), |h| json_str(&h)),
        ))
    }))
}

/// The properties that an expression uses, once each.
fn properties_of(expr: &Expr) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    expr.visit_properties(&mut |name| {
        if !names.iter().any(|n| n == name) {
            names.push(name.to_string());
        }
    });
    names
}

/// Property values that the page was given earlier, by canonical name, in the form of
/// [`LoadedGraph::property_json`] without quotes, or why there is none.
struct GivenValues<'a> {
    kind: Kind,
    values: Vec<(&'a str, &'a str)>,
}

impl GivenValues<'_> {
    fn text(&self, name: &str) -> &str {
        self.values.iter().find(|(n, _)| *n == name).map_or("pending", |(_, value)| value)
    }

    /// Whether the property has a value that is not known here.
    fn is_unknown(&self, name: &str) -> bool {
        self.missing(name).is_some()
    }
}

impl Subject for GivenValues<'_> {
    fn kind(&self) -> Kind {
        self.kind
    }

    fn num(&self, name: &str) -> Option<f64> {
        match self.text(name) {
            "infinity" | "overflow" => Some(f64::INFINITY),
            "-overflow" => Some(f64::NEG_INFINITY),
            text => text.parse().ok(),
        }
    }

    fn flag(&self, name: &str) -> Option<bool> {
        self.text(name).parse().ok()
    }

    fn missing(&self, name: &str) -> Option<String> {
        match self.text(name) {
            "pending" => Some("Waiting for property values".to_string()),
            "slow" => Some(format!("{name} takes longer than the time limit")),
            "failed" => Some(format!("{name} could not be computed")),
            "too large" => Some(format!("{name} is too large to compute")),
            _ => None,
        }
    }
}

/// Evaluate a formula from given property values. The input has the kind of graph on the first
/// line, the formula on the second, and `name=value` on the others, where a value is as in
/// `wasm_eval_property`, or `pending`, `slow` or `failed` if there is none.
///
/// Returns `{ ok: true, type: "bool", value, penalty }`, `{ ok: true, type: "num", value }`, or
/// `{ ok: false, unknown, error }`, where `unknown` says that the result depends on a property
/// whose value is not known.
///
/// # Safety
/// `ptr` must be null or point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wasm_eval_formula(ptr: *const u8, len: usize) -> i32 {
    let Some(input) = read_input(ptr, len) else {
        return 0;
    };
    finish(split_kind(input).and_then(|(kind, rest)| {
        let (formula, values) = rest.split_once('\n').unwrap_or((rest, ""));
        let values = values.lines().filter_map(|line| line.rsplit_once('=')).collect();
        let given = GivenValues { kind, values };
        let expr = parse_expression(kind, formula)?;
        let result = match &expr {
            Expr::Bool(e) => eval_formula(&given, e).map(|value| {
                format!("{{\"ok\":true,\"type\":\"bool\",\"value\":{value},\"penalty\":{}}}", penalty_formula(&given, e))
            }),
            Expr::Num(e) => eval_number(&given, e).map(|x| {
                let value = match x {
                    f64::INFINITY => "\"infinity\"".to_string(),
                    f64::NEG_INFINITY => "\"-infinity\"".to_string(),
                    x => x.to_string(),
                };
                format!("{{\"ok\":true,\"type\":\"num\",\"value\":{value}}}")
            }),
        };
        Ok(result.unwrap_or_else(|error| {
            let unknown = properties_of(&expr).iter().any(|name| given.is_unknown(name));
            format!("{{\"ok\":false,\"unknown\":{unknown},\"error\":{}}}", json_str(&error))
        }))
    }))
}

/// Apply a construction such as `line` to a graph. The input is its name on the first line and the
/// graph as `graph6` on the second. Returns `{ ok, graph6 }`.
///
/// # Safety
/// `ptr` must be null or point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wasm_apply_construction(ptr: *const u8, len: usize) -> i32 {
    let Some(input) = read_input(ptr, len) else {
        return 0;
    };
    finish(input.split_once('\n').ok_or("expected a construction and a graph".to_string()).and_then(|(name, g6)| {
        let functor = FUNCTORS.iter().find(|f| f.0 == name).ok_or_else(|| format!("unknown construction '{name}'"))?.1;
        let n = graph6_vertex_count(g6)?;
        check_vertex_count(n)?;
        // These two keep the vertices, and rows of bits hold any number of edges.
        let same_vertices = with_row_type!(n, B => match functor {
            Functor::Complement => Some(encode_graph6(&complement(&decode_graph6::<B>(g6)?))),
            Functor::Square => Some(encode_graph6(&square(&decode_graph6::<B>(g6)?))),
            _ => None,
        });
        if let Some(g6) = same_vertices {
            return Ok(format!("{{\"ok\":true,\"graph6\":{}}}", json_str(&g6)));
        }
        let g = with_row_type!(n, B => Structure::from_graph(&decode_graph6::<B>(g6)?));
        let h = functor.apply(&g).ok_or_else(|| format!("{name}(G) has too many edges to build"))?;
        check_vertex_count(h.n).map_err(|e| format!("{name}(G): {e}"))?;
        let g6 = with_row_type!(h.n, B => encode_graph6(&h.to_graph::<B>()));
        Ok(format!("{{\"ok\":true,\"graph6\":{}}}", json_str(&g6)))
    }))
}

/// Evaluate one property of the loaded graph. The input is its name, with any arguments and
/// construction. Returns `{ ok, value }` with the value as in [`LoadedGraph::property_json`].
///
/// # Safety
/// `ptr` must be null or point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wasm_eval_property(ptr: *const u8, len: usize) -> i32 {
    let Some(name) = read_input(ptr, len) else {
        return 0;
    };
    with_loaded(|g| {
        let (name, _) = crate::cat::resolve_for(g.kind(), name)?;
        Ok(format!("{{\"ok\":true,\"value\":{}}}", g.property_json(&name)))
    })
}

/// Eigenvalues of the loaded graph's `adjacency` or `laplacian` matrix, as named by the input.
///
/// # Safety
/// `ptr` must be null or point to `len` readable bytes.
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

/// A request of the web page.
struct Request {
    /// What the controls ask for.
    spec: Spec,
    formulas: Vec<String>,
    steps: usize,
    restarts: usize,
    seed: u64,
}

/// Read `key=value` lines. A line without a value asks for nothing.
fn parse_request(text: &str) -> Result<Request, String> {
    let mut request = Request {
        spec: Spec { n: 10, ..Spec::default() },
        formulas: Vec::new(),
        steps: query::DEFAULT_STEPS as usize,
        restarts: query::DEFAULT_RESTARTS as usize,
        seed: query::DEFAULT_SEED,
    };
    let spec = &mut request.spec;
    for (key, value) in text.lines().filter_map(|line| line.split_once('=')) {
        let value = value.trim();
        if value.is_empty() {
            continue;
        }
        let number = value.parse::<usize>().ok();
        let yes = value == "1" || value == "true";
        match key.trim() {
            "n" => {
                // `usize` has only 32 bits on wasm.
                let n: u64 = value.parse().map_err(|_| format!("invalid vertex count n={value}"))?;
                check_vertex_count(usize::try_from(n).unwrap_or(usize::MAX))?;
                spec.n = n as usize;
            }
            "regular" => spec.regular = number,
            "m" => spec.m = number,
            "connected" => spec.connected = yes,
            "bridgeless" => spec.bridgeless = yes,
            "triangle_free" => spec.triangle_free = yes,
            "bipartite" => spec.bipartite = yes,
            "girth_min" => spec.min_girth = number,
            "diameter_max" => spec.max_diameter = number,
            "diameter_eq" => spec.exact_diameter = number,
            "min_deg" => spec.min_degree = number,
            "max_deg" => spec.max_degree = number,
            "max_iters" => request.steps = number.map_or(request.steps, |x| x.clamp(100, 200_000)),
            "restarts" => request.restarts = number.map_or(request.restarts, |x| x.clamp(1, 50)),
            "seed" => request.seed = value.parse().unwrap_or(request.seed),
            "formula" => request.formulas.push(value.to_string()),
            _ => {}
        }
    }
    Ok(request)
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
/// the prover takes it into account.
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

/// The controls of a request together with what its formulas add to them, and the formulas.
fn for_the_prover(spec: &Spec, conjuncts: &[FormulaConstraint]) -> (Spec, Vec<Requirement>) {
    let mut spec = spec.clone();
    conjuncts.iter().for_each(|c| apply_conjunct_to_spec(&mut spec, c.expr()));
    (spec, conjuncts.iter().map(|c| requirement(c.expr().clone())).collect())
}

fn unsat_json(refusal: SearchResult) -> String {
    let SearchResult::Unsat { reason, conflicting, derivation } = refusal else {
        unreachable!("a refusal is unsatisfiable")
    };
    format!(
        "{{\"ok\":true,\"unsat\":true,\"found\":false,\"reason\":{},\"conflicting\":{},\"derivation\":{}}}",
        json_str(&reason),
        json_list(conflicting.iter().map(|c| json_str(c))),
        json_list(derivation.iter().map(|d| json_str(d))),
    )
}

/// Look for a proof that no graph matches a request, in the form that [`wasm_synthesize`] takes.
/// Returns `{ ok, unsat: true, reason, conflicting, derivation }`, or `{ ok, unsat: false }`.
///
/// # Safety
/// `ptr` must be null or point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wasm_check_feasibility(ptr: *const u8, len: usize) -> i32 {
    let Some(text) = read_input(ptr, len) else {
        return 0;
    };
    finish(parse_request(text).and_then(|request| {
        let (spec, formulas) = for_the_prover(&request.spec, &parse_formulas(&request.formulas)?);
        Ok(check_feasibility_with(&spec, &formulas).map_or("{\"ok\":true,\"unsat\":false}".to_string(), unsat_json))
    }))
}

/// Find a graph for a request, given as `key=value` lines. Returns `{ ok, found, graph6, iterations,
/// restartsUsed, energy, satisfied, total }`, or the answer of [`wasm_check_feasibility`] if there
/// is no such graph.
///
/// # Safety
/// `ptr` must be null or point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wasm_synthesize(ptr: *const u8, len: usize) -> i32 {
    let Some(text) = read_input(ptr, len) else {
        return 0;
    };
    finish(parse_request(text).and_then(|request| with_row_type!(request.spec.n, B => synthesize::<B>(&request))))
}

fn synthesize<B: Bits>(request: &Request) -> Result<String, String> {
    let conjuncts = parse_formulas(&request.formulas)?;
    let (spec, formulas) = for_the_prover(&request.spec, &conjuncts);
    let mut constraints = search::constraints::<B>(&request.spec);
    constraints.extend(conjuncts.into_iter().map(|c| Box::new(c) as Box<dyn Constraint<B>>));
    if constraints.is_empty() && spec.regular.is_none() {
        return Err("Add at least one constraint before synthesizing.".to_string());
    }
    let (found, graph, penalty, steps, runs) = match portfolio::find(&Query {
        constraints: &constraints,
        spec: &spec,
        formulas: &formulas,
        steps: request.steps * request.restarts,
        seed: request.seed,
        stop: None,
    }) {
        Answer::Found { graph, steps, runs, .. } => (true, graph, 0.0, steps, runs),
        Answer::NotFound { graph, penalty, steps, runs } => (false, graph, penalty, steps, runs),
        Answer::Impossible(refusal) => return Ok(unsat_json(refusal)),
    };
    Ok(format!(
        "{{\"ok\":true,\"found\":{found},\"graph6\":{},\"iterations\":{steps},\"restartsUsed\":{runs},\"energy\":{penalty:.6},\"satisfied\":{},\"total\":{}}}",
        json_str(&encode_graph6(&graph)),
        constraints.iter().filter(|c| c.verify(&graph).satisfied).count(),
        constraints.len(),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::builders::regular_circulant;
    use crate::props::registry::all_properties;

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
    fn a_query_is_read_and_written() {
        let (status, json) = call(wasm_parse_query, "n=10, girth>=5, chi >= 4, !planar, size > order || cubic");
        assert_eq!(status, 1, "{json}");
        assert_eq!(
            json,
            "{\"ok\":true,\"controls\":{\"n\":10,\"girth_min\":5},\"constraints\":[\
             {\"name\":\"chromatic_number\",\"op\":\">=\",\"target\":4,\"boolean\":false},\
             {\"name\":\"is_planar\",\"op\":\"false\",\"target\":null,\"boolean\":true}],\
             \"formulas\":[{\"src\":\"size > order || cubic\",\"properties\":[\"size\",\"order\",\"is_cubic\"]}]}"
        );
        assert_eq!(call(wasm_parse_query, "n=10, nope").0, 0);
        assert_eq!(call(wasm_write_query, "n=9\nconnected=1\nseed=42").1, "{\"ok\":true,\"value\":\"n=9, connected\"}");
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
        assert!(json.contains("min_degree>=6"), "{json}");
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
        let (_, json) = call(wasm_list_properties, "simple");
        assert_eq!(json.matches("{\"id\":").count(), all_properties().len());
        assert!(json.starts_with("{\"ok\":true,\"value\":[{\"id\":\"order\",\"base\":\"order\",\"label\":\"Order\""), "{json}");
        assert!(json.contains("\"label\":\"Interval Graph\",\"kind\":\"bool\",\"group\":\"Graph Classes\""));
        assert!(json.contains("\"args\":[{\"name\":\"k\",\"type\":\"whole\",\"min\":0,\"max\":1000000000,\"value\":\"3\"}]"));
        assert!(json.contains("\"args\":[{\"name\":\"H\",\"type\":\"graph\",\"value\":\"C5\"}]"));
        assert!(!json.contains("\"underlying\":true"));

        let (_, json) = call(wasm_list_properties, "hypergraph");
        assert!(json.starts_with("{\"ok\":true,\"value\":[{\"id\":\"size\",\"base\":\"size\",\"label\":\"Hyperedges\""), "{json}");
        // Its own size and maximum degree replace those of the underlying graph.
        assert_eq!(json.matches("\"id\":\"max_degree\"").count(), 1);
        assert!(json.contains("\"id\":\"order\""));
        assert_eq!(call(wasm_list_properties, "mixed").0, 0);
    }

    #[test]
    fn checks_formulas_without_a_graph() {
        let check = |kind: &str, formula: &str| call(wasm_check_formula, &format!("{kind}\n{formula}")).1;
        let json = check("simple", "chi > 2 and\n num_colorings( line(G), 4 ) > 0 && chi < 5");
        assert_eq!(
            json,
            "{\"ok\":true,\"type\":\"bool\",\"properties\":[\"chromatic_number\",\"num_colorings(line(G),4)\"],\"hint\":null}"
        );
        assert!(check("simple", "size / n").contains("\"type\":\"num\""));
        assert!(check("simple", "size / n").contains("compare it with something"));
        assert!(check("simple", "tutte(1) > 1").contains("needs 2 argument(s)"));
        assert!(check("signed", "is_balanced && treewidth == 3").contains("\"ok\":true"));
        assert!(check("directed", "is_balanced").contains("\"ok\":false"));
        assert!(check("mixed", "size > 1").contains("unknown kind"));
    }

    #[test]
    fn evaluates_formulas_from_given_values() {
        let eval = |input: &str| call(wasm_eval_formula, input).1;
        let yes = "{\"ok\":true,\"type\":\"bool\",\"value\":true,\"penalty\":0}";
        assert_eq!(eval("simple\nnum_colorings(4) > 10 && girth > 9\nnum_colorings(4)=12\ngirth=infinity"), yes);
        assert_eq!(eval("signed\nis_balanced\nis_balanced=true"), yes);
        assert!(eval("simple\nsize >= 9\nsize=7").ends_with("\"value\":false,\"penalty\":2}"));
        assert!(eval("simple\nsize / 2\nsize=7").contains("\"type\":\"num\",\"value\":3.5"));
        assert!(eval("simple\nnum_cycles(5) == size\nnum_cycles(5)=overflow\nsize=3").contains("too large to compare"));
        assert!(eval("simple\ndiameter < 3\ndiameter=null").contains("\"unknown\":false,\"error\":\"property 'diameter' is undefined"));
        for (value, text) in [("pending", "Waiting"), ("slow", "time limit"), ("too large", "too large to compute")] {
            let json = eval(&format!("simple\ntreewidth < 3\ntreewidth={value}"));
            assert!(json.contains("\"unknown\":true") && json.contains(text), "{json}");
        }
        // One false side decides, whatever the other is.
        assert!(eval("simple\ntreewidth < 3 && size > 9\nsize=7").contains("\"value\":false"));
    }

    #[test]
    fn constructions_give_graph6() {
        let c5 = encode_graph6(&regular_circulant::<u128>(5, 2).unwrap());
        let (_, json) = call(wasm_apply_construction, &format!("square\n{c5}"));
        assert_eq!(json, "{\"ok\":true,\"graph6\":\"D~{\"}"); // K5
        assert!(call(wasm_apply_construction, &format!("root\n{c5}")).1.contains("unknown construction"));
        let big = encode_graph6(&regular_circulant::<crate::graph::bits::Wide<256>>(9000, 2).unwrap());
        assert!(call(wasm_apply_construction, &format!("total\n{big}")).1.contains("total(G)"));
        // The complement of a large sparse graph has many edges, but it is only a matrix of bits.
        assert!(call(wasm_apply_construction, &format!("complement\n{big}")).1.starts_with("{\"ok\":true"));
    }

    #[test]
    fn values_that_are_too_large_are_not_undefined() {
        let g = regular_circulant::<crate::graph::bits::Wide<256>>(9000, 2).unwrap();
        assert_eq!(g.property_json("size(total(G))"), "\"too large\"");
        let g = regular_circulant::<u128>(60, 2).unwrap();
        assert_eq!(g.property_json("diameter(cone(G))"), "2");
        assert_eq!(crate::graph::BitGraph::empty(3).property_json("diameter(prism(G))"), "null");
        assert_eq!(crate::graph::BitGraph::empty(3).property_json("girth"), "\"infinity\"");
        assert_eq!(json_property_num("num_colorings(9)", f64::INFINITY), "\"overflow\"");
    }

    #[test]
    fn evaluates_properties_of_every_kind() {
        assert_eq!(call(wasm_load_structure, "directed 4: 0>1 1>2 2>0 2>3").0, 1);
        for (name, value) in [("feedback_arc_number", "1"), ("is_acyclic", "false"), ("size", "4"), ("num_triangles", "1")] {
            assert_eq!(call(wasm_eval_property, name).1, format!("{{\"ok\":true,\"value\":{value}}}"), "{name}");
        }
        assert!(call(wasm_eval_property, "is_balanced").1.contains("unknown property"));
        assert!(call(wasm_load_structure, "directed 4: 0-1").1.contains("join the ends"));
    }

    #[test]
    fn evaluates_properties_of_a_loaded_graph() {
        assert!(call(wasm_eval_property, "girth").1.contains("no graph loaded"));
        for n in [10, 200, 1000] {
            let g = regular_circulant::<crate::graph::bits::Wide<16>>(n, 2).unwrap();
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
