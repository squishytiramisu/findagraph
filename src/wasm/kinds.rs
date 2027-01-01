//! What the page needs for graphs that are not simple: the kinds with their searches, and a
//! structure read from its text with positions to draw it at.

use std::fmt::Write;

use crate::graph::builders::Rng;
use crate::cat::kind_search::{default_labels, find_structure, KindQuery};
use crate::cat::structure::{Kind, Structure};
use crate::query::formula::{parse_formula_for, BoolExpr};
use crate::wasm::{finish, json_list, json_str, parse_kind, read_input};

/// A search to start from.
struct Preset {
    label: &'static str,
    n: usize,
    cells: Option<usize>,
    labels: Option<(i64, i64)>,
    formula: &'static str,
}

const fn preset(label: &'static str, n: usize, formula: &'static str) -> Preset {
    Preset { label, n, cells: None, labels: None, formula }
}

/// Text for one kind of graph.
struct KindInfo {
    kind: Kind,
    label: &'static str,
    description: &'static str,
    /// What the label of a cell is called, if a search can choose its range.
    label_name: &'static str,
    /// Text form of a small graph.
    example: &'static str,
    presets: &'static [Preset],
}

const KINDS: &[KindInfo] = &[
    KindInfo {
        kind: Kind::Directed,
        label: "Directed",
        description: "Every arc has a direction. Two vertices can be joined both ways.",
        label_name: "",
        example: "directed 4: 0>1 1>2 2>0 2>3",
        presets: &[
            preset("Tournament, 3 arcs from acyclic", 6, "is_tournament && feedback_arc_number == 3"),
            preset("Dichromatic number 3", 7, "is_strongly_connected && dichromatic_number == 3"),
            preset("Acyclic with 20 arcs", 8, "is_acyclic && size == 20 && max_out_degree <= 4"),
        ],
    },
    KindInfo {
        kind: Kind::Signed,
        label: "Signed",
        description: "Every edge is positive or negative.",
        label_name: "",
        example: "signed 4: 0-1:1 1-2:-1 2-3:1 0-3:1",
        presets: &[
            preset("Frustration index 3", 8, "frustration_index == 3 && size == 9"),
            preset("Balanced with 14 edges", 7, "is_balanced && is_connected && size == 14 && num_triangles >= 6"),
        ],
    },
    KindInfo {
        kind: Kind::Weighted,
        label: "Weighted",
        description: "Every edge has a whole number as its weight, which can be negative.",
        label_name: "Weights",
        example: "weighted 4: 0-1:2 1-2:5 2-3:1 0-3:4",
        presets: &[
            Preset {
                labels: Some((1, 9)),
                ..preset("Shortest tour 24, tree 11", 7, "shortest_hamiltonian_cycle == 24 && min_spanning_tree_weight == 11")
            },
            Preset {
                cells: Some(8),
                labels: Some((-5, 5)),
                ..preset("Negative weights, no negative cycle", 6, "!has_negative_cycle && min_spanning_tree_weight == -7")
            },
        ],
    },
    KindInfo {
        kind: Kind::Colored,
        label: "Edge-colored",
        description: "Every edge has a color, numbered from 0. Edges that meet can have the same color.",
        label_name: "Colors",
        example: "edge-colored 4: 0-1:0 1-2:1 2-3:0 0-3:2",
        presets: &[
            Preset {
                cells: Some(10),
                labels: Some((0, 1)),
                ..preset("K₅ in 2 colors, no one-colored triangle", 5, "num_monochromatic_triangles == 0")
            },
            preset("Rainbow connected, at most 10 edges", 7, "is_rainbow_connected && num_colors_used == 3 && size <= 10"),
        ],
    },
    KindInfo {
        kind: Kind::Multi,
        label: "Multigraph",
        description: "Two vertices can be joined by several edges, and an edge can be a loop.",
        label_name: "",
        example: "multigraph 3: 0-1 0-1 1-2 2-2",
        presets: &[
            preset("4 parallel edges and 2 loops", 5, "max_multiplicity == 4 && num_loops == 2 && size == 11"),
            preset("Tree with 3 loops added", 6, "is_connected && num_loops == size - 5 && num_loops == 3"),
        ],
    },
    KindInfo {
        kind: Kind::Hyper,
        label: "Hypergraph",
        description: "A hyperedge joins any number of vertices.",
        label_name: "",
        example: "hypergraph 5: 0-1-2 2-3-4 0-4",
        presets: &[
            Preset {
                cells: Some(8),
                ..preset("8 triples that need 3 colors", 7, "rank == 3 && corank == 3 && weak_chromatic_number == 3")
            },
            preset(
                "Transversal 2 above matching",
                8,
                "transversal_number == matching_number + 2 && corank >= 2 && size <= 12",
            ),
        ],
    },
    KindInfo {
        kind: Kind::Temporal,
        label: "Temporal",
        description: "Every edge exists at one or more times, numbered from 1.",
        label_name: "Times",
        example: "temporal 4: 0-1:1 1-2:2 2-3:3 0-3:1",
        presets: &[
            preset("Everyone reached by time 5", 8, "temporal_diameter == 5 && size <= 16"),
            preset("Temporal matching number 2", 7, "temporal_matching_number == 2 && lifetime == 5 && size == 9"),
        ],
    },
];

fn json_pair((lo, hi): (i64, i64)) -> String {
    format!("[{lo},{hi}]")
}

fn preset_json(p: &Preset) -> String {
    format!(
        "{{\"label\":{},\"n\":{},\"cells\":{},\"labels\":{},\"formula\":{}}}",
        json_str(p.label),
        p.n,
        p.cells.map_or("null".to_string(), |m| m.to_string()),
        p.labels.map_or("null".to_string(), json_pair),
        json_str(p.formula),
    )
}

/// The kinds of graphs besides simple ones, as JSON `{ ok, value: [{ id, label, desc, cell, labels,
/// example, presets: [{ label, n, cells, labels, formula }] }] }`. `cell` is what an edge is
/// called, and `labels` what its label is called, or empty if there is nothing to choose.
#[no_mangle]
pub extern "C" fn wasm_list_kinds() -> i32 {
    let kinds = KINDS.iter().map(|k| {
        format!(
            "{{\"id\":{},\"label\":{},\"desc\":{},\"cell\":{},\"labels\":{},\"example\":{},\"presets\":{}}}",
            json_str(k.kind.name()),
            json_str(k.label),
            json_str(k.description),
            json_str(k.kind.cell_name()),
            json_str(k.label_name),
            json_str(k.example),
            json_list(k.presets.iter().map(preset_json)),
        )
    });
    finish(Ok(format!("{{\"ok\":true,\"value\":{}}}", json_list(kinds))))
}

fn parse_order(text: &str) -> Result<usize, String> {
    text.parse().map_err(|_| format!("'{text}' is not a number of vertices"))
}

/// The labels that a search uses if it is not told any. The input is the kind on the first line
/// and the number of vertices on the second. Returns `{ ok, value: [least, most] }`.
///
/// # Safety
/// `ptr` must be null or point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wasm_default_labels(ptr: *const u8, len: usize) -> i32 {
    let Some(input) = read_input(ptr, len) else {
        return 0;
    };
    finish(input.split_once('\n').ok_or("expected a kind and a number".to_string()).and_then(|(kind, n)| {
        let labels = default_labels(parse_kind(kind)?, parse_order(n)?);
        Ok(format!("{{\"ok\":true,\"value\":{}}}", json_pair(labels)))
    }))
}

fn parse_query(request: &str) -> Result<KindQuery, String> {
    let get = |key: &str| {
        let line = request.lines().find_map(|line| line.split_once('=').filter(|(k, _)| k.trim() == key));
        line.map(|(_, value)| value.trim()).filter(|value| !value.is_empty())
    };
    fn whole<T: std::str::FromStr>(what: &str, text: &str) -> Result<T, String> {
        text.parse().map_err(|_| format!("{what}: '{text}' is not a whole number that can be used"))
    }
    let kind = parse_kind(get("kind").ok_or("no kind of graph given")?)?;
    let n = parse_order(get("n").ok_or("enter a number of vertices")?)?;
    let formula = get("formula").map(|f| parse_formula_for(kind, f)).transpose()?;
    let any = formula.is_none();
    let mut q = KindQuery::new(kind, n, formula.unwrap_or(BoolExpr::Lit(true)));
    if any {
        q.formulas.clear();
    }
    q.cells = get("cells").map(|m| whole(&format!("{}s", kind.cell_name()), m)).transpose()?;
    if let Some(x) = get("least") {
        q.labels.0 = whole("least label", x)?;
    }
    if let Some(x) = get("most") {
        q.labels.1 = whole("largest label", x)?;
    }
    if q.labels.0 > q.labels.1 {
        return Err(format!("the least label {} is above the largest, {}", q.labels.0, q.labels.1));
    }
    if let Some(x) = get("max_iters") {
        q.max_iters = whole("steps", x)?;
    }
    if let Some(x) = get("restarts") {
        q.restarts = whole("restarts", x)?;
    }
    if let Some(x) = get("seed") {
        q.seed = whole("seed", x)?;
    }
    Ok(q)
}

/// Search for a graph of any kind. The input has `key=value` lines: `kind`, `n`, and optionally
/// `cells`, `least` and `most` (labels), `formula`, `max_iters`, `restarts` and `seed`.
///
/// Returns `{ ok, refusal }` if the query leaves nothing to search, else `{ ok, found, iterations,
/// parts: [{ formula, ok, evidence }], structure }` with the best structure, as in
/// `wasm_view_structure`.
///
/// # Safety
/// `ptr` must be null or point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wasm_find_structure(ptr: *const u8, len: usize) -> i32 {
    let Some(request) = read_input(ptr, len) else {
        return 0;
    };
    finish(parse_query(request).map(|q| {
        let result = find_structure(&q);
        if let Some(reason) = result.refusal {
            return format!("{{\"ok\":true,\"found\":false,\"refusal\":{}}}", json_str(&reason));
        }
        let parts = json_list(result.certificates.iter().map(|c| {
            format!(
                "{{\"formula\":{},\"ok\":{},\"evidence\":{}}}",
                json_str(&c.property),
                c.satisfied,
                json_str(&c.evidence)
            )
        }));
        format!(
            "{{\"ok\":true,\"found\":{},\"iterations\":{},\"parts\":{parts},\"structure\":{}}}",
            result.found,
            result.iterations,
            view(&result.structure),
        )
    }))
}

/// Read the text form of a graph that is not simple and lay it out. Returns `{ ok, structure:
/// { kind, n, text, cells: [{ ends, label }], points: [[x, y]], hubs } }`. The first `n` points are
/// the vertices. The others are hubs for the cells with more than two ends, whose indices are in
/// `hubs`.
///
/// # Safety
/// `ptr` must be null or point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn wasm_view_structure(ptr: *const u8, len: usize) -> i32 {
    let Some(text) = read_input(ptr, len) else {
        return 0;
    };
    finish(Structure::parse(text).and_then(|s| match s.kind {
        Kind::Simple => Err("a simple graph can be loaded as graph6 with the graph6 button above".to_string()),
        _ => Ok(format!("{{\"ok\":true,\"structure\":{}}}", view(&s))),
    }))
}

fn view(s: &Structure) -> String {
    let hubs: Vec<usize> = (0..s.cells.len()).filter(|&i| s.cells[i].ends.len() > 2).collect();
    let mut out = format!(
        "{{\"kind\":{},\"n\":{},\"text\":{},\"cells\":",
        json_str(s.kind.name()),
        s.n,
        json_str(&s.to_string())
    );
    out += &json_list(s.cells.iter().map(|c| format!("{{\"ends\":{:?},\"label\":{}}}", c.ends, c.label)));
    out += ",\"points\":";
    out += &json_list(layout(s, &hubs).iter().map(|p| format!("[{:.4},{:.4}]", p.0, p.1)));
    let _ = write!(out, ",\"hubs\":{hubs:?}}}");
    out
}

// Layout

type Point = (f64, f64);

/// Pairs of points handled in one layout, over all rounds of the simulation.
const LAYOUT_WORK: usize = 20_000_000;

/// Positions of the vertices, and then of the hubs, with joined points about distance 1 apart.
fn layout(s: &Structure, hubs: &[usize]) -> Vec<Point> {
    let mut lines = Vec::new();
    for c in s.cells.iter().filter(|c| c.ends.len() == 2 && c.ends[0] != c.ends[1]) {
        lines.push((c.ends[0].min(c.ends[1]) as usize, c.ends[0].max(c.ends[1]) as usize));
    }
    for (i, &h) in hubs.iter().enumerate() {
        lines.extend(s.cells[h].ends.iter().map(|&v| (v as usize, s.n + i)));
    }
    lines.sort_unstable();
    lines.dedup();

    let total = s.n + hubs.len();
    let circle = circle(s, hubs);
    // Most pairs are joined, so any drawing has many crossings and an even one reads best.
    let dense = hubs.is_empty() && lines.len() * 5 > s.n * s.n.saturating_sub(1);
    let rounds = (LAYOUT_WORK / (total * total).max(1)).min(300);
    if dense || rounds < 20 || lines.is_empty() {
        return circle;
    }
    // Points of different components, with each hub in that of its vertices.
    let mut part = vec![0; total];
    for (i, c) in s.components().iter().enumerate() {
        c.iter().for_each(|&v| part[v] = i);
    }
    for (i, &h) in hubs.iter().enumerate() {
        part[s.n + i] = part[s.cells[h].ends[0] as usize];
    }
    let mut candidates = vec![springs(circle.clone(), &lines, &part, rounds)];
    if total <= 40 && lines.len() <= 80 {
        let mut rng = Rng::new(1);
        for _ in 0..12 {
            let start = (0..total).map(|_| (rng.next_f64() * 4.0, rng.next_f64() * 4.0)).collect();
            candidates.push(springs(start, &lines, &part, rounds));
        }
        candidates.push(circle);
        let costs: Vec<f64> = candidates.iter().map(|p| clutter(p, &lines)).collect();
        let best = (0..costs.len()).min_by(|&a, &b| costs[a].total_cmp(&costs[b])).unwrap_or(0);
        return candidates.swap_remove(best);
    }
    candidates.swap_remove(0)
}

/// The vertices on a circle, from the top, and each hub in the middle of its vertices.
fn circle(s: &Structure, hubs: &[usize]) -> Vec<Point> {
    let step = std::f64::consts::TAU / s.n.max(1) as f64;
    let radius = if s.n < 2 { 0.0 } else { 0.5 / (step / 2.0).sin() };
    let mut points: Vec<Point> = (0..s.n)
        .map(|i| {
            let (sin, cos) = (i as f64 * step).sin_cos();
            (radius * sin, -radius * cos)
        })
        .collect();
    for (i, &h) in hubs.iter().enumerate() {
        let ends = &s.cells[h].ends;
        let k = ends.len() as f64;
        let sum = ends.iter().fold((0.0, 0.0), |a, &v| (a.0 + points[v as usize].0, a.1 + points[v as usize].1));
        // Hubs with the same middle must not coincide.
        let (sin, cos) = (i as f64 * 2.4).sin_cos();
        points.push((sum.0 / k + 0.05 * sin, sum.1 / k + 0.05 * cos));
    }
    points
}

/// Let all points push each other away and lines pull their ends together. Components, numbered in
/// `part`, push each other only when they are near, so that none drifts off.
fn springs(mut at: Vec<Point>, lines: &[(usize, usize)], part: &[usize], rounds: usize) -> Vec<Point> {
    let n = at.len();
    let mut push = vec![(0.0, 0.0); n];
    for round in 0..rounds {
        push.iter_mut().for_each(|p| *p = (0.0, 0.0));
        for i in 0..n {
            for j in i + 1..n {
                let (dx, dy) = (at[i].0 - at[j].0, at[i].1 - at[j].1);
                let square = dx * dx + dy * dy;
                if square > 2.0 && part[i] != part[j] {
                    continue;
                }
                let f = 1.0 / square.max(1e-4);
                push[i] = (push[i].0 + dx * f, push[i].1 + dy * f);
                push[j] = (push[j].0 - dx * f, push[j].1 - dy * f);
            }
            // Keeps components together.
            push[i] = (push[i].0 - 0.15 * at[i].0, push[i].1 - 0.15 * at[i].1);
        }
        for &(i, j) in lines {
            let (dx, dy) = (at[i].0 - at[j].0, at[i].1 - at[j].1);
            let f = (dx * dx + dy * dy).sqrt();
            push[i] = (push[i].0 - dx * f, push[i].1 - dy * f);
            push[j] = (push[j].0 + dx * f, push[j].1 + dy * f);
        }
        let limit = 0.5 * (1.0 - round as f64 / rounds as f64) + 0.01;
        let mut middle = (0.0, 0.0);
        for (p, d) in at.iter_mut().zip(&push) {
            let scale = limit / (d.0.hypot(d.1)).max(limit) * 0.5;
            *p = (p.0 + d.0 * scale, p.1 + d.1 * scale);
            middle = (middle.0 + p.0 / n as f64, middle.1 + p.1 / n as f64);
        }
        at.iter_mut().for_each(|p| *p = (p.0 - middle.0, p.1 - middle.1));
    }
    at
}

fn distance_to_line(p: Point, a: Point, b: Point) -> f64 {
    let (dx, dy) = (b.0 - a.0, b.1 - a.1);
    let t = ((p.0 - a.0) * dx + (p.1 - a.1) * dy) / (dx * dx + dy * dy).max(1e-12);
    let t = t.clamp(0.0, 1.0);
    (p.0 - a.0 - t * dx).hypot(p.1 - a.1 - t * dy)
}

/// How hard a small drawing is to read: crossings, and points close to a line or to each other.
fn clutter(at: &[Point], lines: &[(usize, usize)]) -> f64 {
    let side = |a: Point, b: Point, c: Point| (b.0 - a.0) * (c.1 - a.1) - (b.1 - a.1) * (c.0 - a.0) > 0.0;
    let mut cost = 0.0;
    for (i, &(a, b)) in lines.iter().enumerate() {
        for &(c, d) in &lines[i + 1..] {
            let apart = a != c && a != d && b != c && b != d;
            let (a, b, c, d) = (at[a], at[b], at[c], at[d]);
            cost += f64::from(apart && side(a, b, c) != side(a, b, d) && side(c, d, a) != side(c, d, b));
        }
        for v in (0..at.len()).filter(|&v| v != a && v != b) {
            cost += 10.0 * (0.3 - distance_to_line(at[v], at[a], at[b])).max(0.0);
        }
    }
    for (i, p) in at.iter().enumerate() {
        cost += at[i + 1..].iter().map(|q| 10.0 * (0.6 - (p.0 - q.0).hypot(p.1 - q.1)).max(0.0)).sum::<f64>();
    }
    cost
}

#[cfg(test)]
mod tests {
    use super::*;

    fn call(f: unsafe extern "C" fn(*const u8, usize) -> i32, input: &str) -> (i32, String) {
        let status = unsafe { f(input.as_ptr(), input.len()) };
        let bytes = unsafe {
            std::slice::from_raw_parts(crate::wasm::wasm_result_ptr(), crate::wasm::wasm_result_len())
        };
        (status, String::from_utf8(bytes.to_vec()).unwrap())
    }

    #[test]
    fn every_kind_is_offered_with_presets_that_work() {
        assert_eq!(KINDS.len(), Kind::ALL.len() - 1);
        for k in KINDS {
            assert_eq!(Structure::parse(k.example).unwrap().kind, k.kind);
            assert!(!k.presets.is_empty());
            for p in k.presets {
                let mut request = format!("kind={}\nn={}\nformula={}", k.kind.name(), p.n, p.formula);
                if let Some(m) = p.cells {
                    let _ = write!(request, "\ncells={m}");
                }
                if let Some((lo, hi)) = p.labels {
                    let _ = write!(request, "\nleast={lo}\nmost={hi}");
                }
                let (status, json) = call(wasm_find_structure, &request);
                assert_eq!(status, 1, "{json}");
                assert!(json.starts_with("{\"ok\":true,\"found\":true"), "{request}: {json}");
            }
        }
    }

    #[test]
    fn mistakes_and_impossible_queries_are_explained() {
        for (request, text) in [
            ("kind=directed\nn=3\ncells=7", "\"refusal\":\"at least 7 arcs are asked for, but at most 6 are possible\""),
            ("kind=directed\nn=3\nformula=is_balanced", "unknown property 'is_balanced'"),
            ("kind=directed\nn=", "enter a number of vertices"),
            ("kind=directed\nn=-2", "'-2' is not a number of vertices"),
            ("kind=weighted\nn=4\nleast=9\nmost=2", "the least label 9 is above the largest, 2"),
            ("kind=weighted\nn=4\ncells=x", "edges: 'x' is not a whole number"),
            ("kind=mixed\nn=4", "unknown kind of graph 'mixed'"),
        ] {
            let (_, json) = call(wasm_find_structure, request);
            assert!(json.contains(text), "{request}: {json}");
        }
        let (_, json) = call(wasm_find_structure, "kind=signed\nn=5\ncells=4");
        assert!(json.contains("\"found\":true") && json.contains("\"parts\":[]"), "{json}");
    }

    #[test]
    fn structures_are_read_and_laid_out() {
        let (_, json) = call(wasm_view_structure, "hypergraph 4: 2-1-0 3 2-3");
        assert!(json.contains("\"text\":\"hypergraph 4: 0-1-2 2-3 3\",\"cells\":[{\"ends\":[0, 1, 2],\"label\":1}"), "{json}");
        assert!(json.contains("\"hubs\":[0]"), "{json}");
        assert!(call(wasm_view_structure, "directed 3: 0-1").1.contains("join the ends"));
        assert!(call(wasm_view_structure, "simple 3: 0-1").1.contains("graph6"));
        assert_eq!(call(wasm_default_labels, "temporal\n8").1, "{\"ok\":true,\"value\":[1,8]}");
        for text in ["directed 0:", "directed 1:", "multigraph 1: 0-0", "weighted 2: 0-1:3", "signed 5:", "hypergraph 1: 0"] {
            let s = Structure::parse(text).unwrap();
            assert!(layout(&s, &[]).iter().all(|p| p.0.is_finite() && p.1.is_finite()), "{text}");
        }
    }

    #[test]
    fn layouts_keep_points_apart_and_paths_uncrossed() {
        let s = Structure::parse("weighted 9: 0-5:1 5-2:1 2-7:1 7-1:1 1-8:1 8-3:1 3-6:1 6-4:1").unwrap();
        let points = layout(&s, &[]);
        let lines: Vec<(usize, usize)> = s.cells.iter().map(|c| (c.ends[0] as usize, c.ends[1] as usize)).collect();
        assert!(clutter(&points, &lines) < 1.0);
        let big = Structure { kind: Kind::Multi, ..Structure::simple(3000, (1..3000).map(|v| (v - 1, v))) };
        assert_eq!(layout(&big, &[]).len(), 3000);
    }
}
