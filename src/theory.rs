//! Proves queries impossible from the theorems in [`crate::theory_data`].
//!
//! Every registered property starts with the range of values it could have. Each requirement of
//! the query, each theorem and each definition is a constraint between properties, and removes
//! values that it rules out. When a property has no value left, no graph matches the query. The
//! steps that led there, reduced to the ones that are needed, are the explanation.
//!
//! The method is sound but not complete: `None` means that no contradiction was found, not that
//! a graph exists.

use crate::bits::Bits;
use crate::formula::{format_bool_expr, parse_formula, BoolExpr, CmpOp, Func, NumExpr};
use crate::graph::Graph;
use crate::registry::{eval_bool, eval_num, module_properties, property_kind, PropertyKind};
use crate::theory_data::{RELATIONS, ROWS};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, VecDeque};
use std::rc::Rc;
use std::sync::OnceLock;

/// One requirement of a query, with the text that names it in an explanation.
#[derive(Clone, Debug)]
pub struct Requirement {
    pub label: String,
    pub expr: BoolExpr,
}

/// Why no graph satisfies a query.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refutation {
    pub reason: String,
    /// Labels of requirements that already contradict each other.
    pub conflicting: Vec<String>,
    /// The deduction, one step per line.
    pub derivation: Vec<String>,
    /// Rows of `docs/impossible-graphs.md` that the deduction uses.
    pub rows: Vec<u16>,
}

/// Real-valued properties. All others are whole numbers or conditions.
const REAL: &[&str] = &[
    "density", "degree_variance", "avg_distance", "spectral_radius", "second_eigenvalue",
    "smallest_eigenvalue", "spectral_gap", "graph_energy", "algebraic_connectivity",
    "laplacian_largest", "laplacian_energy", "estrada_index", "kirchhoff_index", "spectral_spread",
    "randic_index", "harmonic_index", "sombor_index", "abc_index", "ga_index", "avg_eccentricity",
    "independence_ratio", "average_degree", "sum_connectivity_index", "augmented_zagreb_index",
    "transitivity", "avg_clustering", "assortativity", "global_efficiency", "central_point_dominance",
    "degree_entropy", "binding_number", "fractional_chromatic_index",
];

/// Whole numbers that are computed from eigenvalues, so that 6 can come out as 5.999999999.
const COMPUTED_FROM_REALS: &[&str] = &["adjacency_sum_sq", "laplacian_trace"];

/// Sums and differences of eigenvalues, which cannot be fractions (row 8).
const ALGEBRAIC_INTEGERS: &[&str] = &[
    "spectral_radius", "second_eigenvalue", "smallest_eigenvalue", "spectral_gap", "spectral_spread",
    "algebraic_connectivity", "laplacian_largest",
];

/// Properties with no value on a disconnected graph.
const NEEDS_CONNECTED: &[&str] =
    &["radius", "diameter", "wiener_index", "avg_distance", "connected_domination_number"];
/// Properties that can be infinite: the girth of a forest, the odd girth of a bipartite graph, the
/// Kirchhoff index when disconnected, and counts too large for an `f64`.
const CAN_BE_INFINITE: &[&str] =
    &["girth", "odd_girth", "kirchhoff_index", "num_spanning_trees", "automorphism_group_order"];

/// Whole numbers from here on are rounded to an `f64`, and adding 1 may not change them.
const EXACT_LIMIT: f64 = 9_007_199_254_740_992.0;

const ROW_ALGEBRAIC: u16 = 8;
const ROW_ENERGY: u16 = 13;
const ROWS_STRONGLY_REGULAR: [u16; 6] = [169, 170, 171, 172, 173, 174];

/// Constraints between these properties alone are tried first, for explanations in familiar terms.
const FAMILIAR: &[&str] = &[
    "order", "size", "degree_sum", "max_degree", "min_degree", "is_regular", "is_cubic", "is_quartic",
    "is_connected", "num_components", "is_forest", "is_tree", "is_complete", "is_empty", "is_bipartite",
    "is_planar", "is_triangle_free", "girth", "diameter", "radius", "clique_number", "independence_number",
    "chromatic_number", "chromatic_index", "vertex_connectivity", "edge_connectivity", "is_bridgeless",
    "is_hamiltonian", "is_eulerian", "has_perfect_matching", "max_matching_size", "is_self_complementary",
    "is_strongly_regular",
];

const ALGEBRAIC_STATEMENT: &str = "A non-integer rational eigenvalue, or difference of two eigenvalues";
const STRONGLY_REGULAR_BECAUSE: &str = "No numbers of common neighbors pass the counting, integrality, \
     conference, Krein and absolute-bound conditions";

/// Rows about a given degree sequence, which `propagator::check_feasibility` decides by itself.
pub const DIRECT_ROWS: [u16; 2] = [2, 3];

/// Rows used by code in this module instead of a formula in [`ROWS`].
pub const ROWS_IN_CODE: [u16; 7] = [ROW_ALGEBRAIC, 169, 170, 171, 172, 173, 174];

const STRONGLY_REGULAR_INPUTS: [&str; 6] =
    ["is_strongly_regular", "order", "max_degree", "is_connected", "is_triangle_free", "is_c4_free"];

/// Limit on constraint evaluations for one query, so that a check stays interactive.
const WORK_LIMIT: usize = 20_000;
/// Limit on the number of cases a query with `or` is split into.
const MAX_CASES: usize = 32;

// ---------------------------------------------------------------------------------------------
// Intervals. Bounds are rounded outward whenever an operation is not exact.

#[derive(Clone, Copy, Debug, PartialEq)]
struct Range {
    lo: f64,
    hi: f64,
}

impl Range {
    const ALL: Range = Range { lo: f64::NEG_INFINITY, hi: f64::INFINITY };

    fn point(x: f64) -> Self {
        Range { lo: x, hi: x }
    }

    fn is_point(self) -> bool {
        self.lo == self.hi
    }

    fn has_zero(self) -> bool {
        self.lo <= 0.0 && self.hi >= 0.0
    }
}

fn down(x: f64, exact: bool) -> f64 {
    if exact || !x.is_finite() { x } else { x - x.abs() * 1e-13 - 1e-300 }
}

fn up(x: f64, exact: bool) -> f64 {
    -down(-x, exact)
}

fn add_exact(a: f64, b: f64) -> (f64, bool) {
    let r = a + b;
    (r, !r.is_finite() || (r - a == b && r - b == a))
}

/// Whether `x` is a whole number that an `f64` holds together with all smaller ones.
fn is_small_whole(x: f64) -> bool {
    x.abs() < EXACT_LIMIT && x as i64 as f64 == x
}

fn mul_exact(a: f64, b: f64) -> (f64, bool) {
    if a == 0.0 || b == 0.0 {
        return (0.0, true);
    }
    let r = a * b;
    // The general test takes a fused multiply-add, which is slow where it is done in software.
    if r.abs() < EXACT_LIMIT && is_small_whole(a) && is_small_whole(b) {
        return (r, true);
    }
    (r, !r.is_finite() || a.mul_add(b, -r) == 0.0)
}

fn div_exact(a: f64, b: f64) -> (f64, bool) {
    if b.is_infinite() {
        return (0.0, true);
    }
    let r = a / b;
    (r, !r.is_finite() || r.mul_add(b, -a) == 0.0)
}

fn pow_exact(a: f64, b: f64) -> (f64, bool) {
    let r = a.powf(b);
    let whole = |x: f64| x.fract() == 0.0 && x.abs() < 9e15;
    // Small whole powers of whole numbers are computed without error once rounded.
    if whole(a) && whole(b) && b >= 0.0 && r.abs() < 9e15 {
        return (r.round(), true);
    }
    (r, !r.is_finite())
}

/// Hull of `f` over the corners of two ranges.
fn corners(a: Range, b: Range, f: fn(f64, f64) -> (f64, bool)) -> Option<Range> {
    let (mut lo, mut hi) = (f64::INFINITY, f64::NEG_INFINITY);
    for x in [a.lo, a.hi] {
        for y in [b.lo, b.hi] {
            let (r, exact) = f(x, y);
            if r.is_nan() {
                return None;
            }
            lo = lo.min(down(r, exact));
            hi = hi.max(up(r, exact));
        }
    }
    Some(Range { lo, hi })
}

/// Hull of an increasing function.
fn increasing(a: Range, f: fn(f64) -> f64, exact: fn(f64, f64) -> bool) -> Range {
    let (lo, hi) = (f(a.lo), f(a.hi));
    Range { lo: down(lo, exact(a.lo, lo)), hi: up(hi, exact(a.hi, hi)) }
}

// ---------------------------------------------------------------------------------------------
// Expressions over property indices.

#[derive(Clone, Copy, Debug, PartialEq)]
enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
}

#[derive(Clone, Debug, PartialEq)]
enum Num {
    Lit(Range),
    Var(usize),
    Neg(Box<Num>),
    Bin(Op, Box<Num>, Box<Num>),
    Call(Func, Vec<Num>),
}

/// Conditions with negations pushed down to the atoms.
#[derive(Clone, Debug)]
enum Cond {
    Const(bool),
    Prop(usize, bool),
    Cmp(CmpOp, Num, Num),
    All(Vec<Cond>),
    Any(Vec<Cond>),
}

/// Parameters of the compositional engine that theorems or relations mention. The others cannot
/// contribute to a contradiction, so requirements about them are left out.
const TRACKED: &[&str] = &[
    "total_domination_number", "connected_domination_number", "independent_domination_number",
    "roman_domination_number", "edge_domination_number", "induced_matching_number",
    "power_domination_number", "triangle_packing", "triangle_cover",
];

fn names() -> &'static [&'static str] {
    static NAMES: OnceLock<Vec<&'static str>> = OnceLock::new();
    NAMES.get_or_init(|| module_properties().chain(TRACKED.iter().copied()).collect())
}

fn is_tracked(e: &NumExpr) -> bool {
    match e {
        NumExpr::Lit(_) => true,
        NumExpr::Prop(name) => find_index(name).is_some(),
        NumExpr::Neg(a) => is_tracked(a),
        NumExpr::Add(a, b)
        | NumExpr::Sub(a, b)
        | NumExpr::Mul(a, b)
        | NumExpr::Div(a, b)
        | NumExpr::Mod(a, b)
        | NumExpr::Pow(a, b) => is_tracked(a) && is_tracked(b),
        NumExpr::Call(_, args) => args.iter().all(is_tracked),
    }
}

fn find_index(name: &str) -> Option<usize> {
    static INDEX: OnceLock<HashMap<&str, usize>> = OnceLock::new();
    INDEX.get_or_init(|| names().iter().enumerate().map(|(i, name)| (*name, i)).collect()).get(name).copied()
}

fn index_of(name: &str) -> usize {
    find_index(name).expect("only tracked properties are compiled")
}

/// A decimal with more than six places is taken as an approximation, within the tolerance that
/// formulas use on graphs. A shorter one is taken exactly.
fn literal(x: f64) -> Range {
    if x.fract() == 0.0 {
        return Range::point(x);
    }
    let scaled = x * 1e6;
    if (scaled - scaled.round()).abs() <= 1e-9 * scaled.abs().max(1.0) {
        Range::point(scaled.round() / 1e6)
    } else {
        Range { lo: x - 1e-9, hi: x + 1e-9 }
    }
}

fn compile_num(e: &NumExpr) -> Num {
    let bin = |op, a: &NumExpr, b: &NumExpr| Num::Bin(op, Box::new(compile_num(a)), Box::new(compile_num(b)));
    match e {
        NumExpr::Lit(x) => Num::Lit(literal(*x)),
        NumExpr::Prop(name) => Num::Var(index_of(name)),
        NumExpr::Neg(a) => match compile_num(a) {
            Num::Lit(r) => Num::Lit(Range { lo: -r.hi, hi: -r.lo }),
            a => Num::Neg(Box::new(a)),
        },
        NumExpr::Add(a, b) => bin(Op::Add, a, b),
        NumExpr::Sub(a, b) => bin(Op::Sub, a, b),
        NumExpr::Mul(a, b) => bin(Op::Mul, a, b),
        NumExpr::Div(a, b) => bin(Op::Div, a, b),
        NumExpr::Mod(a, b) => bin(Op::Mod, a, b),
        NumExpr::Pow(a, b) => bin(Op::Pow, a, b),
        NumExpr::Call(Func::Pow, args) => bin(Op::Pow, &args[0], &args[1]),
        NumExpr::Call(f, args) => Num::Call(*f, args.iter().map(compile_num).collect()),
    }
}

/// Compile `e` (or its negation if `want` is false).
fn compile(e: &BoolExpr, want: bool) -> Cond {
    let join = |all: bool, parts: Vec<Cond>| {
        let mut flat = Vec::new();
        for p in parts {
            match p {
                Cond::All(xs) if all => flat.extend(xs),
                Cond::Any(xs) if !all => flat.extend(xs),
                p => flat.push(p),
            }
        }
        if all { Cond::All(flat) } else { Cond::Any(flat) }
    };
    match e {
        BoolExpr::Lit(b) => Cond::Const(*b == want),
        // Not knowing a condition weakens the query, whichever way it is wanted.
        BoolExpr::BoolProp(name) if !find_index(name).is_some() => Cond::Const(true),
        BoolExpr::Cmp { lhs, rhs, .. } if !is_tracked(lhs) || !is_tracked(rhs) => Cond::Const(true),
        BoolExpr::BoolProp(name) => Cond::Prop(index_of(name), want),
        BoolExpr::Cmp { op, lhs, rhs } => {
            Cond::Cmp(if want { *op } else { op.negate() }, compile_num(lhs), compile_num(rhs))
        }
        BoolExpr::Not(a) => compile(a, !want),
        BoolExpr::And(a, b) => join(want, vec![compile(a, want), compile(b, want)]),
        BoolExpr::Or(a, b) => join(!want, vec![compile(a, want), compile(b, want)]),
        BoolExpr::Iff(a, b) => Cond::Any(vec![
            join(true, vec![compile(a, true), compile(b, want)]),
            join(true, vec![compile(a, false), compile(b, !want)]),
        ]),
    }
}

fn num_vars(e: &Num, out: &mut BTreeSet<usize>) {
    match e {
        Num::Lit(_) => {}
        Num::Var(v) => {
            out.insert(*v);
        }
        Num::Neg(a) => num_vars(a, out),
        Num::Bin(_, a, b) => {
            num_vars(a, out);
            num_vars(b, out);
        }
        Num::Call(_, args) => args.iter().for_each(|a| num_vars(a, out)),
    }
}

fn cond_vars(c: &Cond, out: &mut BTreeSet<usize>) {
    match c {
        Cond::Const(_) => {}
        Cond::Prop(v, _) => {
            out.insert(*v);
        }
        Cond::Cmp(_, a, b) => {
            num_vars(a, out);
            num_vars(b, out);
        }
        Cond::All(xs) | Cond::Any(xs) => xs.iter().for_each(|x| cond_vars(x, out)),
    }
}

// ---------------------------------------------------------------------------------------------
// Constraints.

#[derive(Clone, Debug)]
enum Body {
    /// The condition holds for every graph on which it is defined.
    Formula(Cond),
    /// The property is an algebraic integer, so it is not a fraction.
    AlgebraicInteger(usize),
    /// A rational graph energy is an even integer.
    Energy(usize),
    /// Some parameters (n, k, a, c) of a strongly regular graph pass every known test.
    StronglyRegular,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Origin {
    Row(u16),
    StronglyRegularRows,
    Relation(usize),
    Query(usize),
}

/// A set of properties, by index.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
struct VarSet([u64; 4]);

impl VarSet {
    fn insert(&mut self, v: usize) {
        self.0[v / 64] |= 1 << (v % 64);
    }
    fn has(&self, v: usize) -> bool {
        self.0[v / 64] >> (v % 64) & 1 == 1
    }
    fn extend(&mut self, other: &VarSet) {
        self.0.iter_mut().zip(other.0).for_each(|(a, b)| *a |= b);
    }
}

#[derive(Clone, Debug)]
struct Rule {
    body: Body,
    origin: Origin,
    vars: Vec<usize>,
    /// The same as `vars`.
    var_set: VarSet,
    /// Conditions that must be known before the rule applies, because it uses a property that is
    /// undefined without them: `(property, value)`.
    guards: Vec<(usize, f64)>,
    familiar: bool,
}

fn rule(body: Body, origin: Origin) -> Rule {
    let mut vars = BTreeSet::new();
    match &body {
        Body::Formula(c) => cond_vars(c, &mut vars),
        Body::AlgebraicInteger(v) | Body::Energy(v) => {
            vars.insert(*v);
        }
        Body::StronglyRegular => vars.extend(
            STRONGLY_REGULAR_INPUTS.map(index_of),
        ),
    }
    let mut guards = Vec::new();
    // Requirements imply these conditions instead; see `Solver::run`.
    if !matches!(origin, Origin::Query(_)) {
        guards = domain_conditions(&vars);
        vars.extend(guards.iter().map(|g| g.0));
    }
    let familiar = matches!(origin, Origin::Query(_)) || vars.iter().all(|v| FAMILIAR.contains(&names()[*v]));
    let mut var_set = VarSet::default();
    vars.iter().for_each(|v| var_set.insert(*v));
    Rule { body, origin, vars: vars.into_iter().collect(), var_set, guards, familiar }
}

/// What holds on every graph where the properties in `vars` have a value. Unlike
/// [`domain_conditions`], this need not be enough for them to have one: the assortativity is also
/// undefined on some graphs that are not regular, such as a triangle with an isolated vertex.
fn implied_conditions(vars: &BTreeSet<usize>) -> Vec<(usize, f64)> {
    let mut out = domain_conditions(vars);
    if vars.contains(&index_of("assortativity")) {
        out.push((index_of("is_regular"), 0.0));
    }
    out
}

/// What must hold for the properties in `vars` to have a value. No single property decides it for
/// the assortativity and the augmented Zagreb index, so relations state the condition themselves.
fn domain_conditions(vars: &BTreeSet<usize>) -> Vec<(usize, f64)> {
    let uses = |list: &[&str]| vars.iter().any(|v| list.contains(&names()[*v]));
    let mut out = Vec::new();
    if uses(NEEDS_CONNECTED) {
        out.push((index_of("is_connected"), 1.0));
    }
    if uses(&["min_edge_cover_size", "total_domination_number"]) {
        out.push((index_of("num_isolated"), 0.0));
    }
    out
}

struct Theory {
    rules: Vec<Rule>,
    /// Rules that mention each property.
    by_var: Vec<Vec<usize>>,
    start: Vec<Range>,
    whole: Vec<bool>,
    /// Properties whose computed value can miss the true one by a rounding error.
    rounded: Vec<bool>,
    infinite: Vec<bool>,
    strongly_regular: [usize; 6],
}

fn theory() -> &'static Theory {
    static THEORY: OnceLock<Theory> = OnceLock::new();
    THEORY.get_or_init(|| {
        let mut rules = Vec::new();
        let parse = |src: &str| parse_formula(src).unwrap_or_else(|e| panic!("'{src}': {e}"));
        for row in ROWS {
            // A counterexample of the form "a or b" is two separate impossibilities.
            let parts = match compile(&parse(row.counterexample), false) {
                Cond::All(parts) => parts,
                single => vec![single],
            };
            rules.extend(parts.into_iter().map(|c| rule(Body::Formula(c), Origin::Row(row.number))));
        }
        for (i, src) in RELATIONS.iter().enumerate() {
            rules.push(rule(Body::Formula(compile(&parse(src), true)), Origin::Relation(i)));
        }
        for name in ALGEBRAIC_INTEGERS {
            rules.push(rule(Body::AlgebraicInteger(index_of(name)), Origin::Row(ROW_ALGEBRAIC)));
        }
        rules.push(rule(Body::Energy(index_of("graph_energy")), Origin::Row(ROW_ENERGY)));
        rules.push(rule(Body::StronglyRegular, Origin::StronglyRegularRows));

        assert!(names().len() <= 256, "VarSet is too small");
        let mut by_var = vec![Vec::new(); names().len()];
        for (i, r) in rules.iter().enumerate() {
            for &v in &r.vars {
                by_var[v].push(i);
            }
        }
        let start = names()
            .iter()
            .map(|&name| match name {
                _ if property_kind(name) == Some(PropertyKind::Boolean) => Range { lo: 0.0, hi: 1.0 },
                "second_eigenvalue" | "smallest_eigenvalue" | "assortativity" => Range::ALL,
                _ => Range { lo: 0.0, hi: f64::INFINITY },
            })
            .collect();
        Theory {
            rules,
            by_var,
            start,
            whole: names().iter().map(|n| !REAL.contains(n)).collect(),
            rounded: names().iter().map(|n| REAL.contains(n) || COMPUTED_FROM_REALS.contains(n)).collect(),
            infinite: names().iter().map(|n| CAN_BE_INFINITE.contains(n)).collect(),
            strongly_regular: STRONGLY_REGULAR_INPUTS.map(index_of),
        }
    })
}

/// Whether some strongly regular graph on `n` vertices with degree `k` passes rows 169 to 174.
/// `max_common` limits the common neighbors of adjacent and of non-adjacent vertices.
fn strongly_regular_possible(n: i64, k: i64, connected: bool, max_common: (i64, i64)) -> bool {
    if k == 0 || k == n - 1 {
        return true;
    }
    (0..k).any(|a| {
        let paths = k * (k - a - 1);
        if a > max_common.0 || paths % (n - k - 1) != 0 {
            return false;
        }
        let c = paths / (n - k - 1);
        if c > max_common.1 || c > k {
            return false;
        }
        if c == 0 {
            // Disjoint complete graphs.
            return !connected && n % (k + 1) == 0;
        }
        if c == k {
            // Complete multipartite with equal parts.
            return n % (n - k) == 0;
        }
        primitive_strongly_regular_possible(n, k, a, c)
    })
}

/// Rows 170 to 174 for `0 < c < k < n - 1`.
fn primitive_strongly_regular_possible(n: i64, k: i64, a: i64, c: i64) -> bool {
    const EXCLUDED: [(i64, i64, i64, i64); 5] =
        [(49, 16, 3, 6), (57, 14, 1, 4), (75, 32, 10, 16), (76, 30, 8, 14), (95, 40, 12, 20)];
    let complement = (n, n - k - 1, n - 2 - 2 * k + c, n - 2 * k + a);
    if EXCLUDED.contains(&(n, k, a, c)) || EXCLUDED.contains(&complement) {
        return false;
    }
    let shift = 2 * k + (n - 1) * (a - c);
    let disc = (a - c) * (a - c) + 4 * (k - c);
    if shift == 0 {
        // Conference graph: n = 1 mod 4, and n is a sum of two squares.
        let square = |x: i64| (x as f64).sqrt().round() as i64;
        return n % 4 == 1 && (0..=square(n)).any(|x| n >= x * x && square(n - x * x).pow(2) == n - x * x);
    }
    let root = (disc as f64).sqrt().round() as i64;
    if root * root != disc || shift % root != 0 {
        return false;
    }
    let (f2, g2) = (n - 1 - shift / root, n - 1 + shift / root);
    if f2 < 0 || g2 < 0 || f2 % 2 != 0 {
        return false;
    }
    // The other two eigenvalues are (a - c + root) / 2 and (a - c - root) / 2, both integers.
    let (r, s, f, g) = ((a - c + root) / 2, (a - c - root) / 2, f2 / 2, g2 / 2);
    let krein = |r: i64, s: i64| (r + 1) * (k + r + 2 * r * s) <= (k + r) * (s + 1) * (s + 1);
    let absolute = |f: i64| f <= 1 || 2 * n <= f * (f + 3);
    krein(r, s) && krein(s, r) && absolute(f) && absolute(g)
}

// ---------------------------------------------------------------------------------------------
// Propagation.

#[derive(Clone, Debug)]
enum StepKind {
    /// `rule` left `var` with this range.
    Narrowed { rule: usize, now: Range },
    /// `value` was tried and led to a contradiction, using these steps and rules.
    RuledOut { value: f64, conflict: Conflict },
    /// `value` is being tried.
    Supposed,
}

#[derive(Clone, Debug)]
struct Step {
    var: usize,
    kind: StepKind,
    parents: Vec<usize>,
}

#[derive(Clone, Debug)]
struct Conflict {
    rule: usize,
    parents: Vec<usize>,
}

struct Solver<'a> {
    theory: &'static Theory,
    query: &'a [Rule],
    /// Which rules take part, indexed like `rule_at`.
    active: &'a [bool],
    range: Vec<Range>,
    /// Whether to record `steps` and what they follow from. Only an explanation needs them, and
    /// most queries are possible.
    trace: bool,
    /// Last step that changed each property.
    last: Vec<Option<usize>>,
    steps: Vec<Step>,
    /// Properties changed since the solver started, in order, without those of undone suppositions.
    changes: Vec<usize>,
    /// While a value is supposed: what to restore, and the properties that the outcome depends on.
    trail: Vec<(usize, Range, Option<usize>)>,
    reads: VarSet,
    /// Per property and end of its range, when that value was last found possible: the length of
    /// `changes`, and the properties that the finding depends on. It stands until one of them changes.
    possible: Vec<[Option<(usize, VarSet)>; 2]>,
    queued: Vec<bool>,
    /// Expressions that the query fixes, such as `graph_energy^2 == 5`.
    fixed: Vec<(Num, f64)>,
    /// Comparisons between expressions that the query requires.
    known: Vec<(CmpOp, Num, Num)>,
    work: usize,
    work_limit: usize,
}

type Progress = Result<(), Conflict>;

impl<'a> Solver<'a> {
    fn new(order: usize, query: &'a [Rule], active: &'a [bool], work_limit: usize) -> Self {
        let theory = theory();
        let mut range = theory.start.clone();
        range[index_of("order")] = Range::point(order as f64);
        Solver {
            theory,
            query,
            active,
            range,
            trace: true,
            last: vec![None; names().len()],
            steps: Vec::new(),
            changes: Vec::new(),
            trail: Vec::new(),
            reads: VarSet::default(),
            possible: vec![[None; 2]; names().len()],
            queued: vec![false; active.len()],
            fixed: Vec::new(),
            known: Vec::new(),
            work: 0,
            work_limit,
        }
    }

    fn rule_at(&self, i: usize) -> &'a Rule {
        let base = &self.theory.rules;
        if i < base.len() { &base[i] } else { &self.query[i - base.len()] }
    }

    fn parents(&self, rule: usize) -> Vec<usize> {
        if !self.trace {
            return Vec::new();
        }
        self.rule_at(rule).vars.iter().filter_map(|v| self.last[*v]).collect()
    }

    fn conflict(&self, rule: usize) -> Conflict {
        Conflict { rule, parents: self.parents(rule) }
    }

    /// Look for a contradiction. Returns it with the steps before it and the work done.
    fn run(mut self) -> Option<(Conflict, Vec<Step>, usize)> {
        self.learn_comparisons();
        let outcome = self.start().and_then(|()| self.rule_out_values());
        outcome.err().map(|c| (c, self.steps, self.work))
    }

    fn learn_comparisons(&mut self) {
        let base = self.theory.rules.len();
        for (i, r) in self.query.iter().enumerate() {
            if self.active[base + i] {
                if let Body::Formula(c) = &r.body {
                    self.learn_comparison(c);
                }
            }
        }
    }

    fn learn_comparison(&mut self, c: &Cond) {
        let Cond::Cmp(op, l, r) = c else { return };
        if *op == CmpOp::Eq {
            for (e, value) in [(l, r), (r, l)] {
                match (e, value) {
                    (Num::Lit(_), _) => {}
                    (_, Num::Lit(x)) if x.is_point() => self.fixed.push((e.clone(), x.lo)),
                    // x == sqrt(5) fixes x^2.
                    (_, Num::Call(Func::Sqrt, args)) => {
                        if let Num::Lit(x) = args[0] {
                            if x.is_point() {
                                let two = Box::new(Num::Lit(Range::point(2.0)));
                                self.fixed.push((Num::Bin(Op::Pow, Box::new(e.clone()), two), x.lo));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        if !matches!(l, Num::Lit(_)) && !matches!(r, Num::Lit(_)) {
            self.known.push((*op, l.clone(), r.clone()));
        }
    }

    fn start(&mut self) -> Progress {
        let base = self.theory.rules.len();
        self.require_query_domains()?;
        // Requirements first, so that explanations start with what was asked.
        let all = (base..base + self.query.len()).chain(0..base);
        self.propagate(all.filter(|i| self.active[*i]).collect())
    }

    /// A comparison is only satisfied on graphs where its properties have a value.
    fn require_query_domains(&mut self) -> Progress {
        let base = self.theory.rules.len();
        for (i, r) in self.query.iter().enumerate() {
            let rule = base + i;
            if !self.active[rule] {
                continue;
            }
            if let Body::Formula(Cond::Cmp(..)) = &r.body {
                for (v, x) in implied_conditions(&r.vars.iter().copied().collect()) {
                    self.narrow_var(rule, v, Range::point(x))?;
                }
            }
        }
        Ok(())
    }

    fn propagate(&mut self, rules: Vec<usize>) -> Progress {
        let mut waiting = (VecDeque::new(), VecDeque::new());
        for i in rules {
            self.enqueue(i, &mut waiting);
        }
        let outcome = self.work_off(&mut waiting);
        for i in waiting.0.into_iter().chain(waiting.1) {
            self.queued[i] = false;
        }
        outcome
    }

    /// Queue a rule, in familiar terms first.
    fn enqueue(&mut self, i: usize, (first, later): &mut (VecDeque<usize>, VecDeque<usize>)) {
        if !self.queued[i] {
            self.queued[i] = true;
            if self.rule_at(i).familiar { first.push_back(i) } else { later.push_back(i) }
        }
    }

    fn work_off(&mut self, waiting: &mut (VecDeque<usize>, VecDeque<usize>)) -> Progress {
        while let Some(i) = waiting.0.pop_front().or_else(|| waiting.1.pop_front()) {
            self.queued[i] = false;
            self.work += 1;
            if self.work > self.work_limit {
                return Ok(());
            }
            let before = self.changes.len();
            self.reads.extend(&self.rule_at(i).var_set);
            self.apply(i)?;
            for c in before..self.changes.len() {
                self.enqueue_users(self.changes[c], waiting);
            }
        }
        Ok(())
    }

    fn enqueue_users(&mut self, var: usize, waiting: &mut (VecDeque<usize>, VecDeque<usize>)) {
        let (base, theory) = (self.theory.rules.len(), self.theory);
        for i in 0..self.query.len() {
            if self.query[i].var_set.has(var) && self.active[base + i] {
                self.enqueue(base + i, waiting);
            }
        }
        for &i in &theory.by_var[var] {
            if self.active[i] {
                self.enqueue(i, waiting);
            }
        }
    }

    fn rules_using(&self, var: usize) -> Vec<usize> {
        let base = self.theory.rules.len();
        let own = (0..self.query.len()).filter(|i| self.query[*i].var_set.has(var)).map(|i| base + i);
        own.chain(self.theory.by_var[var].iter().copied()).filter(|i| self.active[*i]).collect()
    }

    fn apply(&mut self, i: usize) -> Progress {
        let r = self.rule_at(i);
        if r.guards.iter().any(|(v, x)| self.range[*v] != Range::point(*x)) {
            return Ok(());
        }
        match &r.body {
            Body::Formula(c) => self.require(i, c),
            Body::AlgebraicInteger(v) | Body::Energy(v) => {
                let x = self.range[*v];
                let energy = matches!(r.body, Body::Energy(_));
                let scaled = x.lo * 1e6;
                let fraction = x.lo.fract() != 0.0 && (scaled - scaled.round()).abs() <= 1e-9 * scaled.abs();
                if x.is_point() && x.lo.is_finite() && (fraction || (energy && x.lo % 2.0 == 1.0)) {
                    return Err(self.conflict(i));
                }
                Ok(())
            }
            Body::StronglyRegular => {
                let [srg, n, k, connected, no_triangle, no_c4] =
                    self.theory.strongly_regular.map(|v| self.range[v]);
                if srg.lo == 1.0 && k.is_point() && k.lo < n.lo && n.lo <= 1e5 {
                    let common = if no_c4.lo == 1.0 { 1 } else { i64::MAX };
                    let limits = (if no_triangle.lo == 1.0 { 0 } else { common }, common);
                    if !strongly_regular_possible(n.lo as i64, k.lo as i64, connected.lo == 1.0, limits) {
                        return Err(self.conflict(i));
                    }
                }
                Ok(())
            }
        }
    }

    /// Whether `c` holds for all (`Some(true)`) or none (`Some(false)`) of the remaining values.
    fn truth(&self, c: &Cond) -> Option<bool> {
        match c {
            Cond::Const(b) => Some(*b),
            Cond::Prop(v, want) => {
                let r = self.range[*v];
                r.is_point().then_some((r.lo == 1.0) == *want)
            }
            Cond::Cmp(op, l, r) => self.known_truth(*op, l, r).or_else(|| {
                let (a, b) = (self.eval(l)?, self.eval(r)?);
                compare(*op, a, b)
            }),
            Cond::All(xs) => self.truth_of_list(xs, false),
            Cond::Any(xs) => self.truth_of_list(xs, true),
        }
    }

    /// `decisive` is the value of a single member that settles the list.
    fn truth_of_list(&self, xs: &[Cond], decisive: bool) -> Option<bool> {
        let mut settled = true;
        for x in xs {
            match self.truth(x) {
                Some(b) if b == decisive => return Some(decisive),
                Some(_) => {}
                None => settled = false,
            }
        }
        settled.then_some(!decisive)
    }

    fn known_truth(&self, op: CmpOp, l: &Num, r: &Num) -> Option<bool> {
        self.known.iter().find_map(|(k, a, b)| {
            let k = if a == l && b == r {
                *k
            } else if a == r && b == l {
                mirror(*k)
            } else {
                return None;
            };
            let (have, ask) = (outcomes(k), outcomes(op));
            if have & !ask == 0 {
                Some(true)
            } else if have & ask == 0 {
                Some(false)
            } else {
                None
            }
        })
    }

    /// Range of `e`, or `None` if `e` may be undefined.
    fn eval(&self, e: &Num) -> Option<Range> {
        let r = match e {
            Num::Lit(r) => return Some(*r),
            Num::Var(v) => return Some(self.range[*v]),
            Num::Neg(a) => {
                let a = self.eval(a)?;
                Range { lo: -a.hi, hi: -a.lo }
            }
            Num::Bin(op, a, b) => {
                let (x, y) = (self.eval(a)?, self.eval(b)?);
                let (inf_a, inf_b) = (self.may_be_infinite(a), self.may_be_infinite(b));
                if inf_a && inf_b && *op != Op::Add {
                    return None;
                }
                match op {
                    Op::Add => add(x, y),
                    Op::Sub => add(x, Range { lo: -y.hi, hi: -y.lo }),
                    Op::Mul if (inf_a && y.has_zero()) || (inf_b && x.has_zero()) => return None,
                    Op::Mul => corners(x, y, mul_exact)?,
                    Op::Div if y.has_zero() => return None,
                    Op::Div => corners(x, y, div_exact)?,
                    Op::Mod => modulo(self.as_computed(a, x), self.as_computed(b, y))?,
                    Op::Pow => power(x, y)?,
                }
            }
            Num::Call(f, args) => {
                let steps = matches!(f, Func::Floor | Func::Ceil | Func::Round);
                let arg = |a| self.eval(a).map(|r| if steps { self.as_computed(a, r) } else { r });
                call(*f, &args.iter().map(arg).collect::<Option<Vec<Range>>>()?)?
            }
        };
        if let Some((_, x)) = self.fixed.iter().find(|(known, _)| known == e) {
            if r.lo <= *x && *x <= r.hi {
                return Some(Range::point(*x));
            }
        }
        Some(r)
    }

    /// The range `r` of `e`, with room for rounding in the engine's own value of `e`. Remainders and
    /// rounding functions jump, so a true 6 and a computed 5.999999999 give different results.
    fn as_computed(&self, e: &Num, r: Range) -> Range {
        if !self.is_rounded(e) {
            return r;
        }
        let slack = |x: f64| if x.is_finite() { 1e-9 * x.abs().max(1.0) } else { 0.0 };
        Range { lo: r.lo - slack(r.lo), hi: r.hi + slack(r.hi) }
    }

    fn is_rounded(&self, e: &Num) -> bool {
        match e {
            Num::Lit(_) | Num::Call(Func::Floor | Func::Ceil | Func::Round, _) => false,
            Num::Var(v) => self.theory.rounded[*v],
            Num::Neg(a) => self.is_rounded(a),
            Num::Bin(_, a, b) => self.is_rounded(a) || self.is_rounded(b),
            Num::Call(_, args) => args.iter().any(|a| self.is_rounded(a)),
        }
    }

    fn may_be_infinite(&self, e: &Num) -> bool {
        match e {
            Num::Lit(_) => false,
            Num::Var(v) => self.theory.infinite[*v] && self.range[*v].hi == f64::INFINITY,
            Num::Neg(a) => self.may_be_infinite(a),
            Num::Bin(_, a, b) => self.may_be_infinite(a) || self.may_be_infinite(b),
            Num::Call(_, args) => args.iter().any(|a| self.may_be_infinite(a)),
        }
    }

    /// Remove values for which `c` cannot hold.
    fn require(&mut self, rule: usize, c: &Cond) -> Progress {
        match c {
            Cond::Const(true) => Ok(()),
            Cond::Const(false) => Err(self.conflict(rule)),
            Cond::Prop(v, want) => self.narrow_var(rule, *v, Range::point(f64::from(*want))),
            Cond::All(xs) => xs.iter().try_for_each(|x| self.require(rule, x)),
            Cond::Any(xs) => {
                let mut open = None;
                for x in xs {
                    match self.truth(x) {
                        Some(true) => return Ok(()),
                        Some(false) => {}
                        None if open.is_some() => return Ok(()),
                        None => open = Some(x),
                    }
                }
                match open {
                    Some(x) => self.require(rule, x),
                    None => Err(self.conflict(rule)),
                }
            }
            Cond::Cmp(op, l, r) => self.require_cmp(rule, *op, l, r),
        }
    }

    fn require_cmp(&mut self, rule: usize, op: CmpOp, l: &Num, r: &Num) -> Progress {
        // The requirement itself is what makes the comparison known.
        let own = matches!(self.rule_at(rule).origin, Origin::Query(_));
        match if own { None } else { self.known_truth(op, l, r) } {
            Some(true) => return Ok(()),
            Some(false) => return Err(self.conflict(rule)),
            None => {}
        }
        let (Some(a), Some(b)) = (self.eval(l), self.eval(r)) else { return Ok(()) };
        match compare(op, a, b) {
            Some(true) => return Ok(()),
            Some(false) => return Err(self.conflict(rule)),
            None => {}
        }
        let below = |x: f64| Range { lo: f64::NEG_INFINITY, hi: x };
        let above = |x: f64| Range { lo: x, hi: f64::INFINITY };
        match op {
            CmpOp::Lt | CmpOp::Le => {
                self.narrow(rule, l, below(b.hi), op == CmpOp::Lt)?;
                self.narrow(rule, r, above(a.lo), op == CmpOp::Lt)
            }
            CmpOp::Gt | CmpOp::Ge => {
                self.narrow(rule, l, above(b.lo), op == CmpOp::Gt)?;
                self.narrow(rule, r, below(a.hi), op == CmpOp::Gt)
            }
            CmpOp::Eq => {
                self.narrow(rule, l, b, false)?;
                self.narrow(rule, r, a, false)
            }
            CmpOp::Ne => {
                for (e, x) in [(l, b), (r, a)] {
                    if let (Num::Var(v), true) = (e, x.is_point()) {
                        let now = self.range[*v];
                        if self.theory.whole[*v] && now.lo == x.lo {
                            self.narrow_var(rule, *v, above(x.lo + 1.0))?;
                        } else if self.theory.whole[*v] && now.hi == x.lo {
                            self.narrow_var(rule, *v, below(x.lo - 1.0))?;
                        }
                    }
                }
                Ok(())
            }
        }
    }

    /// Require the value of `e` to lie in `to`, or strictly inside it if `strict`.
    fn narrow(&mut self, rule: usize, e: &Num, to: Range, strict: bool) -> Progress {
        match e {
            Num::Lit(_) => Ok(()),
            Num::Var(v) => {
                let mut to = to;
                if self.theory.whole[*v] && strict {
                    to.lo = if to.lo.fract() == 0.0 { to.lo + 1.0 } else { to.lo };
                    to.hi = if to.hi.fract() == 0.0 { to.hi - 1.0 } else { to.hi };
                }
                self.narrow_var(rule, *v, to)
            }
            Num::Neg(a) => self.narrow(rule, a, Range { lo: -to.hi, hi: -to.lo }, strict),
            Num::Bin(op, a, b) => {
                let (Some(x), Some(y)) = (self.eval(a), self.eval(b)) else { return Ok(()) };
                let neg = |r: Range| Range { lo: -r.hi, hi: -r.lo };
                match op {
                    Op::Add => {
                        self.narrow(rule, a, add(to, neg(y)), strict)?;
                        self.narrow(rule, b, add(to, neg(x)), strict)
                    }
                    Op::Sub => {
                        self.narrow(rule, a, add(to, y), strict)?;
                        self.narrow(rule, b, add(x, neg(to)), strict)
                    }
                    Op::Mul => {
                        if let Some(q) = quotient(to, y) {
                            self.narrow(rule, a, q, strict)?;
                        }
                        if let Some(q) = quotient(to, x) {
                            self.narrow(rule, b, q, strict)?;
                        }
                        Ok(())
                    }
                    Op::Div => {
                        // x / y in [lo, hi] with y of one sign.
                        if y.has_zero() {
                            return Ok(());
                        }
                        if let Some(p) = corners(to, y, mul_exact) {
                            self.narrow(rule, a, p, strict)?;
                        }
                        // For positive x and y: y >= x / hi and y <= x / lo.
                        if x.lo >= 0.0 && y.lo > 0.0 {
                            let lo = if to.hi > 0.0 { div_exact(x.lo, to.hi) } else { (0.0, true) };
                            let hi = if to.lo > 0.0 { div_exact(x.hi, to.lo) } else { (f64::INFINITY, true) };
                            self.narrow(rule, b, Range { lo: down(lo.0, lo.1), hi: up(hi.0, hi.1) }, strict)?;
                        }
                        Ok(())
                    }
                    Op::Pow if x.lo >= 0.0 && y.is_point() && y.lo > 0.0 => {
                        let root = |v: f64| if v <= 0.0 { 0.0 } else { v.powf(1.0 / y.lo) };
                        // Roots are rounded, so keep the bound itself.
                        let snap = |v: f64, r: f64| {
                            let w = r.round();
                            (w.abs() < 1e6 && pow_exact(w, y.lo) == (v, true)).then_some(w)
                        };
                        let lo = if to.lo <= 0.0 {
                            f64::NEG_INFINITY
                        } else {
                            snap(to.lo, root(to.lo)).unwrap_or_else(|| down(root(to.lo), false))
                        };
                        let hi = snap(to.hi, root(to.hi)).unwrap_or_else(|| up(root(to.hi), false));
                        self.narrow(rule, a, Range { lo, hi }, strict)
                    }
                    Op::Mod | Op::Pow => Ok(()),
                }
            }
            Num::Call(f, args) => match f {
                Func::Sqrt => {
                    let square = |v: f64| if v <= 0.0 { (0.0, true) } else { mul_exact(v, v) };
                    let (lo, hi) = (square(to.lo), square(to.hi));
                    let hi = if to.hi == f64::INFINITY { f64::INFINITY } else { up(hi.0, hi.1) };
                    self.narrow(rule, &args[0], Range { lo: down(lo.0, lo.1), hi }, false)
                }
                Func::Abs => self.narrow(rule, &args[0], Range { lo: -to.hi, hi: to.hi }, strict),
                Func::Min => args.iter().try_for_each(|a| {
                    self.narrow(rule, a, Range { lo: to.lo, hi: f64::INFINITY }, strict)
                }),
                Func::Max => args.iter().try_for_each(|a| {
                    self.narrow(rule, a, Range { lo: f64::NEG_INFINITY, hi: to.hi }, strict)
                }),
                _ => Ok(()),
            },
        }
    }

    fn narrow_var(&mut self, rule: usize, v: usize, to: Range) -> Progress {
        let old = self.range[v];
        let mut new = Range { lo: old.lo.max(to.lo), hi: old.hi.min(to.hi) };
        if self.theory.whole[v] {
            new = Range { lo: new.lo.ceil(), hi: new.hi.floor() };
        }
        if new.lo > new.hi {
            let mut conflict = self.conflict(rule);
            conflict.parents.extend(self.last[v]);
            return Err(conflict);
        }
        if new == old {
            return Ok(());
        }
        // Skip tiny improvements of a real range, which can go on forever.
        if !self.theory.whole[v] && !new.is_point() {
            let gain = |a: f64, b: f64| a != b && (a.is_infinite() || (a - b).abs() > 1e-7 * a.abs().max(1.0));
            if !gain(old.lo, new.lo) && !gain(old.hi, new.hi) {
                return Ok(());
            }
        }
        self.record(v, new, |solver| {
            let mut parents = solver.parents(rule);
            parents.extend(solver.last[v]);
            (StepKind::Narrowed { rule, now: new }, parents)
        });
        Ok(())
    }

    /// Set the range of `var`, with the reason for the explanation.
    fn record(&mut self, var: usize, now: Range, why: impl FnOnce(&Self) -> (StepKind, Vec<usize>)) {
        self.trail.push((var, self.range[var], self.last[var]));
        self.changes.push(var);
        self.range[var] = now;
        if self.trace {
            let (kind, parents) = why(self);
            self.last[var] = Some(self.steps.len());
            self.steps.push(Step { var, kind, parents });
        }
    }

    /// Try the smallest and the largest remaining value of every whole-number property, and
    /// remove the ones that lead to a contradiction.
    ///
    /// A value stays possible until something changes that the attempt looked at, so each round only
    /// repeats the attempts that could now end differently.
    fn rule_out_values(&mut self) -> Progress {
        let vars: Vec<usize> = (0..names().len())
            .filter(|v| self.theory.whole[*v] && !self.rules_using(*v).is_empty())
            .collect();
        loop {
            let mut changed = false;
            for &v in &vars {
                for low in [true, false] {
                    let mut width = 1.0;
                    while self.work <= self.work_limit && !self.still_possible(v, low) {
                        let now = self.range[v];
                        let value = if low { now.lo } else { now.hi };
                        if now.is_point() || value.abs() >= EXACT_LIMIT {
                            break;
                        }
                        if width > 1.0 {
                            // Several values at once, for a bound that is far off.
                            let (block, rest) = if low {
                                let end = (value + width - 1.0).min(now.hi);
                                (Range { lo: value, hi: end }, Range { lo: end + 1.0, hi: now.hi })
                            } else {
                                let end = (value - width + 1.0).max(now.lo);
                                (Range { lo: end, hi: value }, Range { lo: now.lo, hi: end - 1.0 })
                            };
                            if block != now && self.suppose(v, block).is_err() {
                                self.record(v, rest, |_| unreachable!("explanations go value by value"));
                                self.propagate(self.rules_using(v))?;
                                width *= 2.0;
                                changed = true;
                                continue;
                            }
                            width = 1.0;
                        }
                        let Err(conflict) = self.suppose(v, Range::point(value)) else {
                            self.possible[v][usize::from(low)] = Some((self.changes.len(), self.reads));
                            break;
                        };
                        let new = if low {
                            Range { lo: value + 1.0, hi: now.hi }
                        } else {
                            Range { lo: now.lo, hi: value - 1.0 }
                        };
                        self.record(v, new, |solver| {
                            let mut parents = conflict.parents.clone();
                            parents.extend(solver.last[v]);
                            (StepKind::RuledOut { value, conflict }, parents)
                        });
                        self.propagate(self.rules_using(v))?;
                        changed = true;
                        if !self.trace {
                            width = 2.0;
                        }
                    }
                }
            }
            if !changed || self.work > self.work_limit {
                return Ok(());
            }
        }
    }

    fn still_possible(&self, v: usize, low: bool) -> bool {
        self.possible[v][usize::from(low)]
            .is_some_and(|(at, reads)| self.changes[at..].iter().all(|c| !reads.has(*c)))
    }

    /// Propagate with `v` limited to `values`, then undo everything except the recorded steps.
    fn suppose(&mut self, v: usize, values: Range) -> Progress {
        let (steps, changes) = (self.steps.len(), self.changes.len());
        self.trail.clear();
        self.reads = VarSet::default();
        self.reads.insert(v);
        self.record(v, values, |_| (StepKind::Supposed, Vec::new()));
        let outcome = self.propagate(self.rules_using(v));
        while let Some((var, range, last)) = self.trail.pop() {
            self.range[var] = range;
            self.last[var] = last;
        }
        self.changes.truncate(changes);
        if outcome.is_ok() {
            self.steps.truncate(steps);
        }
        outcome
    }
}

/// How hard to look for a contradiction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effort {
    /// Only follow what the requirements imply. Takes microseconds and finds almost every
    /// contradiction that [`Effort::Full`] finds.
    Quick,
    /// Also suppose values that remain and see whether they lead to a contradiction.
    Full,
}

/// What the theorems say about all graphs with a given number of vertices, worked out once.
struct Known {
    range: Vec<Range>,
    /// Rules that can still tell something. The others hold for every remaining value, and removing
    /// more values cannot change that.
    active: Vec<bool>,
}

/// [`Known`] for `order`, from the last few that were asked for.
fn known(order: usize) -> Rc<Known> {
    const KEPT: usize = 64;
    thread_local! {
        static CACHE: RefCell<VecDeque<(usize, Rc<Known>)>> = const { RefCell::new(VecDeque::new()) };
    }
    if let Some(found) = CACHE.with_borrow(|c| c.iter().find(|(n, _)| *n == order).map(|(_, k)| k.clone())) {
        return found;
    }
    let mut active = vec![true; theory().rules.len()];
    let all = active.clone();
    let mut solver = Solver::new(order, &[], &all, WORK_LIMIT);
    solver.trace = false;
    let outcome = solver.start();
    debug_assert!(outcome.is_ok(), "there is a graph with {order} vertices");
    for (i, r) in theory().rules.iter().enumerate() {
        if let Body::Formula(c) = &r.body {
            active[i] = solver.truth(c) != Some(true);
        }
    }
    let found = Rc::new(Known { range: solver.range, active });
    CACHE.with_borrow_mut(|c| {
        c.truncate(KEPT - 1);
        c.push_front((order, found.clone()));
    });
    found
}

/// The values that remain for every property on graphs that satisfy `query`, or `None` if one has
/// none left. Starts from what is known without the query, and records no steps.
fn remaining(order: usize, query: &[Rule], effort: Effort, work_limit: usize) -> Option<Vec<Range>> {
    narrowed(order, &known(order).range, query, effort, work_limit)
}

/// [`remaining`] for graphs whose values are known to lie in `range`.
fn narrowed(order: usize, range: &[Range], query: &[Rule], effort: Effort, work_limit: usize) -> Option<Vec<Range>> {
    let known = known(order);
    let mut active = known.active.clone();
    active.resize(active.len() + query.len(), true);
    let mut solver = Solver::new(order, query, &active, work_limit);
    solver.trace = false;
    solver.range.copy_from_slice(range);
    solver.learn_comparisons();
    let base = theory().rules.len();
    // Rules can use what the query fixes between expressions even before a property changes.
    let mut fixed = BTreeSet::new();
    solver.fixed.iter().for_each(|(e, _)| num_vars(e, &mut fixed));
    solver.known.iter().for_each(|(_, a, b)| {
        num_vars(a, &mut fixed);
        num_vars(b, &mut fixed);
    });
    let mut first: Vec<usize> = (base..base + query.len()).collect();
    for &v in &fixed {
        first.extend(solver.rules_using(v));
        solver.changes.push(v);
    }
    let outcome = solver
        .require_query_domains()
        .and_then(|()| {
            for c in 0..solver.changes.len() {
                first.extend(solver.rules_using(solver.changes[c]));
            }
            solver.propagate(first)
        })
        .and_then(|()| if effort == Effort::Full { solver.rule_out_values() } else { Ok(()) });
    outcome.is_ok().then_some(solver.range)
}

fn mirror(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Lt => CmpOp::Gt,
        CmpOp::Le => CmpOp::Ge,
        CmpOp::Gt => CmpOp::Lt,
        CmpOp::Ge => CmpOp::Le,
        op => op,
    }
}

/// The orders of two numbers that satisfy `op`, as bits: less, equal, greater.
fn outcomes(op: CmpOp) -> u8 {
    match op {
        CmpOp::Lt => 0b100,
        CmpOp::Le => 0b110,
        CmpOp::Eq => 0b010,
        CmpOp::Ne => 0b101,
        CmpOp::Ge => 0b011,
        CmpOp::Gt => 0b001,
    }
}

fn compare(op: CmpOp, a: Range, b: Range) -> Option<bool> {
    let mut possible = 0u8;
    possible |= if a.lo < b.hi { 0b100 } else { 0 };
    possible |= if a.lo <= b.hi && b.lo <= a.hi { 0b010 } else { 0 };
    possible |= if a.hi > b.lo { 0b001 } else { 0 };
    let ask = outcomes(op);
    if possible & !ask == 0 {
        Some(true)
    } else if possible & ask == 0 {
        Some(false)
    } else {
        None
    }
}

fn add(a: Range, b: Range) -> Range {
    let (lo, hi) = (add_exact(a.lo, b.lo), add_exact(a.hi, b.hi));
    let or = |x: f64, y: f64| if x.is_nan() { y } else { x };
    Range {
        lo: or(down(lo.0, lo.1), f64::NEG_INFINITY),
        hi: or(up(hi.0, hi.1), f64::INFINITY),
    }
}

/// Values `x` with `x * y` in `to`, for a factor of known sign.
fn quotient(to: Range, y: Range) -> Option<Range> {
    if y.lo > 0.0 || y.hi < 0.0 {
        return corners(to, y, div_exact);
    }
    if y.lo == 0.0 && y.hi > 0.0 {
        // y >= 0: only a bound that keeps the product away from zero says something.
        let lo = if to.lo > 0.0 { div_exact(to.lo, y.hi) } else { (f64::NEG_INFINITY, true) };
        let hi = if to.hi < 0.0 { div_exact(to.hi, y.hi) } else { (f64::INFINITY, true) };
        return Some(Range { lo: down(lo.0, lo.1), hi: up(hi.0, hi.1) });
    }
    None
}

fn modulo(x: Range, y: Range) -> Option<Range> {
    if y.has_zero() || !y.is_point() || x.hi == f64::INFINITY || x.lo == f64::NEG_INFINITY {
        return None;
    }
    if x.is_point() {
        return Some(Range::point(x.lo % y.lo));
    }
    let m = y.lo.abs();
    // Without a multiple of `m` in between, remainders keep their order.
    let ends = Range { lo: x.lo % m, hi: x.hi % m };
    if !x.has_zero() && x.hi - x.lo <= m / 2.0 && ends.lo <= ends.hi {
        return Some(ends);
    }
    Some(Range { lo: if x.lo < 0.0 { -m } else { 0.0 }, hi: if x.hi > 0.0 { m } else { 0.0 } })
}

fn power(x: Range, y: Range) -> Option<Range> {
    if x.lo > 0.0 || (x.lo == 0.0 && y.lo > 0.0) {
        return corners(x, y, pow_exact);
    }
    // A negative base needs a whole, positive exponent.
    if !y.is_point() || y.lo.fract() != 0.0 || y.lo <= 0.0 {
        return None;
    }
    let ends = corners(x, y, pow_exact)?;
    let even = y.lo % 2.0 == 0.0;
    Some(if even && x.has_zero() { Range { lo: 0.0, hi: ends.hi } } else { ends })
}

fn call(f: Func, args: &[Range]) -> Option<Range> {
    let x = args[0];
    let exact = |_: f64, _: f64| true;
    let inexact = |_: f64, _: f64| false;
    Some(match f {
        Func::Abs if x.has_zero() => Range { lo: 0.0, hi: x.hi.max(-x.lo) },
        Func::Abs => Range { lo: x.lo.abs().min(x.hi.abs()), hi: x.lo.abs().max(x.hi.abs()) },
        Func::Min => args.iter().copied().reduce(|a, b| Range { lo: a.lo.min(b.lo), hi: a.hi.min(b.hi) })?,
        Func::Max => args.iter().copied().reduce(|a, b| Range { lo: a.lo.max(b.lo), hi: a.hi.max(b.hi) })?,
        Func::Sqrt if x.lo < 0.0 => return None,
        Func::Sqrt => increasing(x, f64::sqrt, |x, r| r.mul_add(r, -x) == 0.0),
        Func::Floor => increasing(x, f64::floor, exact),
        Func::Ceil => increasing(x, f64::ceil, exact),
        Func::Round => increasing(x, |x| (x + 0.5).floor(), exact),
        Func::Ln if x.lo > 0.0 => increasing(x, f64::ln, inexact),
        Func::Log if x.lo > 0.0 && args.len() == 1 => increasing(x, f64::log10, inexact),
        Func::Ln | Func::Log => return None,
        Func::Pow => power(x, args[1])?,
    })
}

// ---------------------------------------------------------------------------------------------
// Proofs.

/// A contradiction with the rules it uses, for one case of the query.
struct Proof {
    conflict: Conflict,
    steps: Vec<Step>,
    used: BTreeSet<usize>,
    work: usize,
}

fn attempt(order: usize, query: &[Rule], active: &[bool], work_limit: usize) -> Option<Proof> {
    let (conflict, steps, work) = Solver::new(order, query, active, work_limit).run()?;
    let mut used = BTreeSet::new();
    for s in needed(&conflict, &steps) {
        match &steps[s].kind {
            StepKind::Narrowed { rule, .. } => used.insert(*rule),
            StepKind::RuledOut { conflict, .. } => used.insert(conflict.rule),
            StepKind::Supposed => false,
        };
    }
    used.insert(conflict.rule);
    Some(Proof { conflict, steps, used, work })
}

/// Steps that a contradiction depends on, in order.
fn needed(conflict: &Conflict, steps: &[Step]) -> BTreeSet<usize> {
    let mut seen = BTreeSet::new();
    let mut todo = conflict.parents.clone();
    while let Some(s) = todo.pop() {
        if seen.insert(s) {
            todo.extend(&steps[s].parents);
        }
    }
    seen
}

/// Find a contradiction, then drop every requirement and every rule that it does not need.
fn prove(order: usize, query: &[Rule], work_limit: usize) -> Option<Proof> {
    let base = theory().rules.len();
    let total = base + query.len();
    let mut proof = attempt(order, query, &vec![true; total], work_limit)?;
    // A requirement can take part without a step of its own, through `Solver::known` and
    // `Solver::fixed`, so all of them stay until shown to be unnecessary.
    let mut active: Vec<bool> = (0..total).map(|i| i >= base || proof.used.contains(&i)).collect();
    // Fewer rules may need a longer proof. Keep the rule that makes it short.
    let first = proof.work;
    let effort = |proof: &Proof| proof.work.min(first) * 5 / 4 + 50;
    let mut spent = 0;
    match attempt(order, query, &active, effort(&proof)) {
        Some(smaller) => proof = smaller,
        None => active = vec![true; total],
    }
    // Requirements first, to report a small set of them.
    for i in (0..total).rev() {
        if !active[i] || spent > work_limit {
            continue;
        }
        spent += effort(&proof);
        active[i] = false;
        match attempt(order, query, &active, effort(&proof)) {
            Some(smaller) => {
                active = (0..total).map(|j| active[j] && (j >= base || smaller.used.contains(&j))).collect();
                proof = smaller;
            }
            None => active[i] = true,
        }
    }
    proof.used = (0..total).filter(|i| active[*i]).collect();
    Some(proof)
}

/// Split requirements that contain `or` into cases. `None` when there are too many.
fn cases(query: &[Requirement]) -> Option<Vec<Vec<Rule>>> {
    fn expand(c: Cond) -> Option<Vec<Vec<Cond>>> {
        match c {
            Cond::Any(xs) => {
                let mut out = Vec::new();
                for x in xs {
                    out.extend(expand(x)?);
                    if out.len() > MAX_CASES {
                        return None;
                    }
                }
                Some(out)
            }
            Cond::All(xs) => {
                let mut out = vec![Vec::new()];
                for x in xs {
                    let parts = expand(x)?;
                    if out.len() * parts.len() > MAX_CASES {
                        return None;
                    }
                    out = out
                        .iter()
                        .flat_map(|a| parts.iter().map(move |b| [a.as_slice(), b.as_slice()].concat()))
                        .collect();
                }
                Some(out)
            }
            atom => Some(vec![vec![atom]]),
        }
    }
    let mut out: Vec<Vec<Rule>> = vec![Vec::new()];
    for (i, r) in query.iter().enumerate() {
        let parts = expand(compile(&r.expr, true))?;
        if out.len() * parts.len() > MAX_CASES {
            return None;
        }
        let mut next = Vec::new();
        for case in &out {
            for part in &parts {
                let mut case = case.clone();
                case.extend(part.iter().map(|c| rule(Body::Formula(c.clone()), Origin::Query(i))));
                next.push(case);
            }
        }
        out = next;
    }
    Some(out)
}

/// [`cases`], or the query as a single one if there are too many.
fn cases_or_whole(query: &[Requirement]) -> Vec<Vec<Rule>> {
    cases(query).unwrap_or_else(|| {
        let whole = |(i, r): (usize, &Requirement)| rule(Body::Formula(compile(&r.expr, true)), Origin::Query(i));
        vec![query.iter().enumerate().map(whole).collect()]
    })
}

/// Try to prove that no graph on `order` vertices satisfies all requirements.
pub fn refute(order: usize, query: &[Requirement]) -> Option<Refutation> {
    refute_with(order, query, Effort::Full)
}

/// [`refute`] with a choice of how hard to try.
pub fn refute_with(order: usize, query: &[Requirement], effort: Effort) -> Option<Refutation> {
    if order == 0 {
        return None;
    }
    let cases = cases_or_whole(query);
    // Most queries are possible, and finding that out takes no explanation.
    let work_limit = WORK_LIMIT / cases.len();
    if cases.iter().any(|case| remaining(order, case, effort, work_limit).is_some()) {
        return None;
    }
    let mut proofs = Vec::new();
    for case in &cases {
        proofs.push((case, prove(order, case, work_limit)?));
    }
    // A case whose proof does not use the split settles every case.
    let split = |i: usize| cases.iter().any(|c| c.iter().filter(|r| r.origin == Origin::Query(i)).count() != 1)
        || cases.len() > 1 && !matches!(compile(&query[i].expr, true), Cond::Prop(..) | Cond::Cmp(..));
    if let Some(single) = proofs.iter().position(|(case, p)| {
        used_requirements(case, p).iter().all(|i| !split(*i))
    }) {
        proofs = vec![proofs.swap_remove(single)];
    }
    Some(explain(order, query, &proofs))
}

/// Smallest and largest value of every property that the theorems leave for some query.
#[derive(Clone, Debug)]
pub struct Bounds(Vec<Range>);

impl Bounds {
    /// Bounds of a property of the `props_*` modules, with 0 for false and 1 for true.
    pub fn of(&self, name: &str) -> (f64, f64) {
        let r = self.0[index_of(name)];
        (r.lo, r.hi)
    }

    /// The bounds for those of the graphs that satisfy `requirement` as well, or `None` if there are
    /// none.
    pub fn with(&self, order: usize, requirement: &Requirement) -> Option<Bounds> {
        let rule = rule(Body::Formula(compile(&requirement.expr, true)), Origin::Query(0));
        narrowed(order, &self.0, &[rule], Effort::Quick, WORK_LIMIT).map(Bounds)
    }

    /// Whether every matching graph satisfies this condition.
    pub fn holds(&self, name: &str) -> bool {
        self.of(name).0 == 1.0
    }
}

/// What every graph on `order` vertices that satisfies the requirements has in common, or `None` if
/// there is no such graph. This is what [`Effort::Quick`] works out.
pub fn bounds(order: usize, query: &[Requirement]) -> Option<Bounds> {
    let cases = cases_or_whole(query);
    let possible = cases.iter().filter_map(|case| remaining(order, case, Effort::Quick, WORK_LIMIT / cases.len()));
    possible
        .reduce(|a, b| a.iter().zip(&b).map(|(a, b)| Range { lo: a.lo.min(b.lo), hi: a.hi.max(b.hi) }).collect())
        .map(Bounds)
}

fn used_requirements(case: &[Rule], proof: &Proof) -> BTreeSet<usize> {
    let base = theory().rules.len();
    let origin = |i: &usize| match case.get(i.wrapping_sub(base)).map(|r| r.origin) {
        Some(Origin::Query(q)) if *i >= base => Some(q),
        _ => None,
    };
    proof.used.iter().filter_map(origin).collect()
}

// ---------------------------------------------------------------------------------------------
// Explanations.

fn show(x: f64) -> String {
    if x == f64::INFINITY {
        "infinity".to_string()
    } else if x.fract() == 0.0 {
        format!("{x}")
    } else {
        format!("{x:.6}").trim_end_matches('0').to_string()
    }
}

/// `var` restricted to `r`, in words. `old` leaves out a bound that did not change.
fn describe(var: usize, r: Range, old: Range) -> String {
    let name = names()[var];
    if property_kind(name) == Some(PropertyKind::Boolean) {
        return if r.lo == 1.0 { name.to_string() } else { format!("not {name}") };
    }
    if r.is_point() {
        return format!("{name} = {}", show(r.lo));
    }
    if show(r.lo) == show(r.hi) {
        return format!("{name} ≈ {}", show(r.lo));
    }
    let mut parts = Vec::new();
    if r.lo > old.lo {
        parts.push(format!("{name} ≥ {}", show(r.lo)));
    }
    if r.hi < old.hi {
        parts.push(format!("{name} ≤ {}", show(r.hi)));
    }
    parts.join(" and ")
}

struct Writer<'a> {
    order: usize,
    query: &'a [Requirement],
    case: &'a [Rule],
    proof: &'a Proof,
}

impl Writer<'_> {
    fn origin(&self, rule: usize) -> Origin {
        let base = &theory().rules;
        if rule < base.len() { base[rule].origin } else { self.case[rule - base.len()].origin }
    }

    fn because(&self, rule: usize) -> String {
        match self.origin(rule) {
            Origin::Row(n) => match ROWS.iter().find(|r| r.number == n) {
                Some(row) => format!("result {n}, no graph has: {}", row.statement),
                None => format!("result {n}, no graph has: {ALGEBRAIC_STATEMENT}"),
            },
            Origin::StronglyRegularRows => format!("results 169 to 174: {STRONGLY_REGULAR_BECAUSE}"),
            Origin::Relation(i) => format!("always {}", RELATIONS[i]),
            Origin::Query(i) => format!("required: {}", self.query[i].label),
        }
    }

    fn lines(&self) -> Vec<String> {
        let steps = &self.proof.steps;
        let mut range = theory().start.clone();
        range[index_of("order")] = Range::point(self.order as f64);
        let main = self.main_steps();
        let mut out = self.silent_requirements();
        let mut i = 0;
        while i < main.len() {
            let step = &steps[main[i]];
            match &step.kind {
                StepKind::Narrowed { rule, now } => {
                    out.push(format!("{} ({})", describe(step.var, *now, range[step.var]), self.because(*rule)));
                    range[step.var] = *now;
                }
                StepKind::RuledOut { .. } => {
                    // Consecutive values excluded for the same reasons share a line.
                    let mut values = Vec::new();
                    let reasons = self.reasons(step);
                    while i < main.len() {
                        let s = &steps[main[i]];
                        let StepKind::RuledOut { value, .. } = s.kind else { break };
                        if s.var != step.var || self.reasons(s) != reasons {
                            break;
                        }
                        values.push(value);
                        i += 1;
                    }
                    i -= 1;
                    out.push(format!("{} ({})", self.excluded(step.var, &values), reasons.join("; ")));
                }
                StepKind::Supposed => {}
            }
            i += 1;
        }
        out.push(format!("contradiction ({})", self.because(self.proof.conflict.rule)));
        out
    }

    /// Requirements that the proof uses in no step of its own: comparisons between expressions.
    fn silent_requirements(&self) -> Vec<String> {
        let base = theory().rules.len();
        let mut shown = BTreeSet::from([self.proof.conflict.rule]);
        for step in &self.proof.steps {
            match &step.kind {
                StepKind::Narrowed { rule, .. } => shown.insert(*rule),
                StepKind::RuledOut { conflict, .. } => shown.insert(conflict.rule),
                StepKind::Supposed => false,
            };
        }
        self.proof.used.iter().filter(|r| **r >= base && !shown.contains(r)).map(|r| self.because(*r)).collect()
    }

    /// Needed steps that hold outright, not only for a value being tried.
    fn main_steps(&self) -> Vec<usize> {
        let steps = &self.proof.steps;
        let mut inner = BTreeSet::new();
        for (i, s) in steps.iter().enumerate() {
            if let StepKind::RuledOut { .. } = s.kind {
                // The trial steps directly before it, back to the supposition.
                for j in (0..i).rev() {
                    inner.insert(j);
                    if matches!(steps[j].kind, StepKind::Supposed) {
                        break;
                    }
                }
            }
        }
        needed(&self.proof.conflict, steps).into_iter().filter(|s| !inner.contains(s)).collect()
    }

    /// Why a tried value fails: the rules between the supposition and the contradiction.
    fn reasons(&self, step: &Step) -> Vec<String> {
        let StepKind::RuledOut { conflict, .. } = &step.kind else { return Vec::new() };
        let steps = &self.proof.steps;
        let mut rules = Vec::new();
        let used = needed(conflict, steps);
        let start = used.iter().copied().filter(|s| matches!(steps[*s].kind, StepKind::Supposed)).max();
        for s in used.into_iter().filter(|s| start.is_some_and(|start| *s > start)) {
            if let StepKind::Narrowed { rule, .. } = steps[s].kind {
                rules.push(rule);
            }
        }
        rules.push(conflict.rule);
        let mut out: Vec<String> = Vec::new();
        for text in rules.into_iter().map(|r| self.because(r)) {
            if !out.contains(&text) {
                out.push(text);
            }
        }
        out
    }

    fn excluded(&self, var: usize, values: &[f64]) -> String {
        let name = names()[var];
        if property_kind(name) == Some(PropertyKind::Boolean) {
            return describe(var, Range::point(1.0 - values[0]), Range::ALL);
        }
        let (first, last) = (show(values[0]), show(values[values.len() - 1]));
        match values.len() {
            1 => format!("{name} cannot be {first}"),
            2 => format!("{name} cannot be {first} or {last}"),
            _ => format!("{name} cannot be {first}, …, {last}"),
        }
    }

    fn rows(&self) -> BTreeSet<u16> {
        let mut out = BTreeSet::new();
        for &rule in &self.proof.used {
            match self.origin(rule) {
                Origin::Row(n) => {
                    out.insert(n);
                }
                Origin::StronglyRegularRows => out.extend(ROWS_STRONGLY_REGULAR),
                _ => {}
            }
        }
        out
    }
}

/// The theorem in one paragraph. `classifyUnsatTheorem` in `web/app.js` parses this format.
fn headline(order: usize, row: u16) -> String {
    if row == ROWS_STRONGLY_REGULAR[0] {
        return format!(
            "No graph has: Strongly regular with these parameters on {order} vertices (results 169 to 174). \
             {STRONGLY_REGULAR_BECAUSE}."
        );
    }
    match ROWS.iter().find(|r| r.number == row) {
        Some(r) => format!("No graph has: {} (result {row}). {}", r.statement, r.because),
        None => format!(
            "No graph has: {ALGEBRAIC_STATEMENT} (result {row}). \
             Eigenvalues are roots of a monic polynomial with integer coefficients."
        ),
    }
}

fn explain(order: usize, query: &[Requirement], proofs: &[(&Vec<Rule>, Proof)]) -> Refutation {
    let mut derivation = Vec::new();
    let mut rows = BTreeSet::new();
    let mut used = BTreeSet::new();
    let mut reason = None;
    for (i, (case, proof)) in proofs.iter().enumerate() {
        let writer = Writer { order, query, case, proof };
        let indent = if proofs.len() > 1 {
            derivation.push(format!("Case {} of {}:", i + 1, proofs.len()));
            "  "
        } else {
            ""
        };
        derivation.extend(writer.lines().into_iter().map(|l| format!("{indent}{l}")));
        let found = writer.rows();
        // Name the theorem at the contradiction, or else the last one used.
        let last = match writer.origin(proof.conflict.rule) {
            Origin::Row(n) => Some(n),
            Origin::StronglyRegularRows => Some(ROWS_STRONGLY_REGULAR[0]),
            _ => found.iter().next_back().copied(),
        };
        reason = reason.or(last.map(|n| headline(order, n)));
        rows.extend(found);
        used.extend(used_requirements(case, proof));
    }
    let mut conflicting = vec![format!("n={order}")];
    for i in used {
        if !conflicting.contains(&query[i].label) {
            conflicting.push(query[i].label.clone());
        }
    }
    Refutation {
        reason: reason.unwrap_or_else(|| "The requirements contradict each other by definition".to_string()),
        conflicting,
        derivation,
        rows: rows.into_iter().collect(),
    }
}

/// Text of a formula, for a [`Requirement`] label.
pub fn requirement(expr: BoolExpr) -> Requirement {
    Requirement { label: format_bool_expr(&expr), expr }
}

// ---------------------------------------------------------------------------------------------
// Checking the data against graphs.

/// Every theorem row or relation that `g` contradicts, allowing for rounding in real values.
/// An empty list is expected for every graph; anything else is an error in the data or in a
/// property's implementation.
pub fn contradicted_by<B: Bits>(g: &Graph<B>) -> Vec<String> {
    let theory = theory();
    let active = vec![true; theory.rules.len()];
    let mut solver = Solver::new(g.n(), &[], &active, 0);
    let mut undefined = BTreeSet::new();
    for (v, name) in names().iter().enumerate() {
        let value = eval_num(g, name).or_else(|| eval_bool(g, name).map(f64::from));
        solver.range[v] = match value {
            None => {
                undefined.insert(v);
                Range::ALL
            }
            Some(x) if !x.is_finite() => Range::point(x),
            Some(x) if theory.whole[v] => Range::point(x.round()),
            Some(x) => {
                let slack = 1e-7 * x.abs().max(1.0);
                Range { lo: x - slack, hi: x + slack }
            }
        };
    }
    let mut out = Vec::new();
    for r in &theory.rules {
        let Body::Formula(c) = &r.body else { continue };
        if r.vars.iter().any(|v| undefined.contains(v)) {
            continue;
        }
        if solver.truth(c) == Some(false) {
            out.push(match r.origin {
                Origin::Row(n) => format!("row {n}"),
                Origin::Relation(i) => format!("relation '{}'", RELATIONS[i]),
                other => format!("{other:?}"),
            });
        }
    }
    out
}

/// Label for a numeric requirement, used when a query is not written as a formula.
pub fn compare_property(name: &str, op: CmpOp, value: f64) -> BoolExpr {
    BoolExpr::Cmp { op, lhs: NumExpr::Prop(name.to_string()), rhs: NumExpr::Lit(value) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formula::eval_formula;
    use crate::graph::BitGraph;
    use crate::graph6::decode_graph6;

    /// Small repeatable generator, so that a failure can be reproduced.
    struct Random(u64);

    impl Random {
        fn below(&mut self, n: usize) -> usize {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (self.0 >> 33) as usize % n
        }
    }

    fn value(g: &BitGraph, v: usize) -> Option<f64> {
        let name = names()[v];
        let x = eval_num(g, name).or_else(|| eval_bool(g, name).map(f64::from))?;
        Some(if theory().whole[v] && x.is_finite() { x.round() } else { x })
    }

    /// A requirement on one property that `g` meets.
    fn simple(g: &BitGraph, values: &[Option<f64>], random: &mut Random) -> Option<BoolExpr> {
        let v = random.below(names().len());
        let x = values[v].filter(|x| x.is_finite())?;
        if property_kind(names()[v]) == Some(PropertyKind::Boolean) {
            let p = BoolExpr::BoolProp(names()[v].to_string());
            return Some(if eval_bool(g, names()[v])? { p } else { BoolExpr::Not(Box::new(p)) });
        }
        let slack = if theory().whole[v] { 0.0 } else { 1e-6 * x.abs().max(1.0) };
        Some(match random.below(3) {
            0 if slack == 0.0 => compare_property(names()[v], CmpOp::Eq, x),
            1 => compare_property(names()[v], CmpOp::Ge, x - slack),
            _ => compare_property(names()[v], CmpOp::Le, x + slack),
        })
    }

    fn expression(random: &mut Random, depth: usize) -> String {
        let numeric = |random: &mut Random| loop {
            let name = names()[random.below(names().len())];
            if property_kind(name) != Some(PropertyKind::Boolean) {
                break name.to_string();
            }
        };
        if depth == 0 {
            return if random.below(4) == 0 { format!("{}", random.below(6)) } else { numeric(random) };
        }
        let (a, b) = (expression(random, depth - 1), expression(random, depth - 1));
        match random.below(12) {
            0 | 1 => format!("({a} + {b})"),
            2 | 3 => format!("({a} - {b})"),
            4 | 5 => format!("({a} * {b})"),
            6 => format!("({a} / {b})"),
            7 => format!("({a})^2"),
            8 => format!("sqrt({a})"),
            9 => format!("min({a}, {b})"),
            10 => format!("max({a}, abs({b}))"),
            _ => format!("({a} % 3)"),
        }
    }

    /// A requirement between expressions, possibly with `or` or `iff`, that `g` meets with some
    /// margin, so that rounding in a real property cannot decide it.
    fn compound(g: &BitGraph, random: &mut Random) -> Option<BoolExpr> {
        let (l, r) = (expression(random, 1), expression(random, 1));
        let holds = |src: &str| eval_formula(g, &parse_formula(src).unwrap()).unwrap_or(false);
        let atom = [">", "<"].into_iter().find_map(|op| {
            let sign = if op == ">" { "+" } else { "-" };
            holds(&format!("{l} {op} {r} {sign} 0.0001*(1 + abs({r}))")).then(|| format!("{l} {op} {r}"))
        })?;
        let other = format!("{} <= {}", expression(random, 1), expression(random, 0));
        Some(parse_formula(&match random.below(5) {
            0 => format!("{atom} or {other}"),
            1 => format!("not (not ({atom}) and {other})"),
            2 => format!("({atom}) == (is_forest or not is_forest)"),
            _ => atom,
        }).unwrap())
    }

    /// Queries that `g` satisfies must leave `g`'s own value in every range. This is stronger
    /// than not refuting them, because it finds a wrong step even if nothing else depends on it.
    fn check_true_queries(g: &BitGraph, random: &mut Random, count: usize) {
        let values: Vec<Option<f64>> = (0..names().len()).map(|v| value(g, v)).collect();
        for _ in 0..count {
            let query: Vec<Requirement> = (0..1 + random.below(5))
                .filter_map(|_| match random.below(3) {
                    0 => compound(g, random),
                    _ => simple(g, &values, random),
                })
                .map(requirement)
                .collect();
            let shown = || {
                let labels: Vec<&str> = query.iter().map(|r| r.label.as_str()).collect();
                format!("{labels:?} on {}", crate::graph6::encode_graph6(g))
            };
            for case in cases(&query).into_iter().filter(|c| c.len() == 1).flatten() {
                let active = vec![true; theory().rules.len() + case.len()];
                let mut solver = Solver::new(g.n(), &case, &active, WORK_LIMIT);
                let outcome = solver.start().and_then(|()| solver.rule_out_values());
                assert!(outcome.is_ok(), "refuted {}", shown());
                for (v, x) in values.iter().enumerate() {
                    let Some(x) = *x else { continue };
                    let r = solver.range[v];
                    let slack = if theory().whole[v] || x.is_infinite() { 0.0 } else { 2e-6 * x.abs().max(1.0) };
                    let inside = r.lo <= x + slack && x - slack <= r.hi;
                    assert!(inside, "{} = {x} excluded by {r:?} for {}", names()[v], shown());
                }
            }
            if cases(&query).is_none_or(|c| c.len() > 1) {
                assert!(refute(g.n(), &query).is_none(), "refuted {}", shown());
            }
        }
    }

    fn graphs() -> Vec<BitGraph> {
        let small = include_str!("../tests/data/graphs_up_to_7.g6").lines();
        let large = include_str!("../tests/data/larger_graphs.tsv").lines().map(|l| l.split_once('\t').unwrap().1);
        small.chain(large).map(|s| decode_graph6(s).unwrap()).collect()
    }

    /// Checks a tenth of the graphs. `THEORY_QUERIES=1 cargo test --release theory` checks all of
    /// them, that many times each, and `THEORY_SEED` changes the queries.
    #[test]
    fn no_step_excludes_an_existing_graph() {
        let setting = |name| std::env::var(name).ok().and_then(|s| s.parse::<usize>().ok());
        let per_graph = setting("THEORY_QUERIES");
        let mut random = Random(setting("THEORY_SEED").unwrap_or(1) as u64);
        for (i, g) in graphs().iter().enumerate() {
            if per_graph.is_some() || i % 10 == 0 || g.n() > 7 {
                check_true_queries(g, &mut random, per_graph.unwrap_or(1));
            }
        }
    }

    fn query(src: &str) -> Vec<Requirement> {
        let parts = crate::formula::FormulaConstraint::split_conjuncts(src).unwrap();
        parts.iter().map(|c| requirement(c.expr().clone())).collect()
    }

    /// Asking for a counterexample to a result must be refused.
    #[test]
    fn every_row_refuses_its_own_counterexample() {
        for row in ROWS {
            let refused = [2, 3, 6, 8, 11].map(|n| refute(n, &query(row.counterexample)).is_some());
            // These test rounded values or parity, which needs the value itself; see the next test.
            if ![11, 13, 14, 85, 154].contains(&row.number) {
                assert_eq!(refused, [true; 5], "row {}: {}", row.number, row.counterexample);
            }
        }
    }

    #[test]
    fn refusals_name_the_theorem() {
        for (n, src, row) in [
            (9, "is_cubic", 21),
            (10, "second_eigenvalue == -0.5", 11),
            (10, "graph_energy == 7", 13),
            (10, "graph_energy == sqrt(5)", 14),
            (10, "graph_energy^2 == 5", 14),
            (9, "matching_deficiency == 2", 85),
            (6, "is_symmetric_spectrum and not is_bipartite", 154),
            (8, "algebraic_connectivity == 0.5", 8),
            (8, "spectral_radius > max_degree", 144),
            (12, "is_planar and chromatic_number > 4", 118),
            (12, "is_planar and (chromatic_number == 5 or chromatic_number == 6)", 118),
            (21, "is_strongly_regular and max_degree == 8", 174),
            (100, "is_cubic and girth == 12", 44),
            (9, "num_spanning_trees == 2", 5),
            (9, "albertson_index == 7", 6),
            (10, "size == 28 and arboricity == 3", 28),
            (6, "is_connected and size == 7 and num_spanning_trees > 100", 166),
            (12, "num_c4 == 0 and first_zagreb_index == 176 and size == 22 and max_degree < 11", 167),
            (8, "is_regular and is_asymmetric", 179),
            (12, "is_cubic and num_distinct_eigenvalues == 12 and automorphism_group_order == 6", 180),
            (10, "num_vertex_orbits == 1 and degree_span == 1", 181),
            (12, "is_vertex_transitive and is_connected and max_degree == 5 and vertex_connectivity == 3", 182),
            (10, "is_vertex_transitive and is_connected and max_matching_size == 4", 183),
            (10, "num_edge_orbits == 1 and num_vertex_orbits == 2 and chromatic_number == 3 and min_degree == 2", 184),
            (18, "is_cubic and is_edge_transitive and not is_vertex_transitive", 185),
            (20, "is_distance_transitive and is_cubic and automorphism_group_order == 1200", 186),
            (9, "is_interval and girth == 4", 196),
            (9, "is_line_graph and num_claws == 2", 196),
        ] {
            let found = refute(n, &query(src)).unwrap_or_else(|| panic!("{src} on {n} vertices was not refused"));
            assert!(found.rows.contains(&row), "{src}: {found:?}");
            assert_eq!(found.conflicting[0], format!("n={n}"));
        }
    }

    /// Values outside the range of a real, infinite, undefined or very large property are refused, and
    /// the values that some graph has are not.
    #[test]
    fn ranges_of_special_properties_are_right() {
        for (n, src) in [
            (6, "assortativity < -1.5"),
            (6, "is_regular and assortativity <= 1"),
            (6, "is_bipartite and odd_girth <= 5"),
            (6, "odd_girth == 4"),
            (6, "transitivity > 1"),
            (6, "average_degree == 2.5"),
            (6, "coloring_number == 4 and degeneracy == 2"),
            (6, "is_asymmetric and automorphism_group_order == 2"),
            (6, "is_tree and num_spanning_trees == 3"),
            (30, "is_complete and num_spanning_trees < 1e41"),
        ] {
            assert!(refute(n, &query(src)).is_some(), "{src} on {n} vertices was not refused");
        }
        for (n, src) in [
            (6, "assortativity < -0.99 and is_tree"),
            (6, "odd_girth > 100 and girth == 4"),
            (6, "odd_girth - girth > 0"),
            (7, "average_degree == 2.857142857142857"),
            (6, "augmented_zagreb_index < 20 and num_components == 2"),
            (6, "is_asymmetric and num_spanning_trees == 11"),
            (30, "is_complete and num_spanning_trees > 1e41 and automorphism_group_order > 1e32"),
            (30, "is_complete and automorphism_group_order % 7 == 1"),
            (200, "is_complete and num_spanning_trees > 1e300 and automorphism_group_order > 1e300"),
            (9, "is_vertex_transitive and is_edge_transitive and binding_number > 1"),
        ] {
            assert_eq!(refute(n, &query(src)), None, "{src}");
        }
    }

    /// A computed 6 may be 5.999999999, whose remainder modulo 3 is near 3 instead of 0.
    #[test]
    fn remainders_of_rounded_values_are_not_trusted_at_a_jump() {
        for src in ["adjacency_sum_sq % 3 > 2", "floor(spectral_radius) == 1", "laplacian_trace % 2 > 1"] {
            assert_eq!(refute(6, &query(&format!("is_connected and is_regular and size == 6 and {src}"))), None, "{src}");
        }
        assert!(refute(6, &query("size == 6 and degree_sum % 3 > 0")).is_some());
        assert!(refute(6, &query("size == 7 and adjacency_sum_sq % 3 > 2.1")).is_some());
    }

    /// Where a property has no value, a relation that uses it must be settled by the others, or it
    /// could rule out values that the graph has.
    #[test]
    fn relations_ignore_undefined_properties() {
        let active = vec![true; theory().rules.len()];
        for g in graphs() {
            let mut solver = Solver::new(g.n(), &[], &active, 0);
            let values: Vec<Option<f64>> = (0..names().len()).map(|v| value(&g, v)).collect();
            for (v, x) in values.iter().enumerate() {
                solver.range[v] = x.map_or(Range::ALL, Range::point);
            }
            for r in &theory().rules {
                let guarded = r.guards.iter().any(|(v, x)| values[*v] != Some(*x));
                let undefined = r.vars.iter().filter(|v| values[**v].is_none()).count();
                let Body::Formula(c) = &r.body else { continue };
                if !guarded && undefined > 0 && undefined < r.vars.len() {
                    assert_eq!(solver.truth(c), Some(true), "{:?} on {}", r.origin, crate::graph6::encode_graph6(&g));
                }
            }
        }
    }

    #[test]
    fn conflicting_requirements_are_a_minimal_set() {
        let found = refute(12, &query("is_connected and is_planar and radius >= 2 and size == 31")).unwrap();
        assert_eq!(found.conflicting, ["n=12", "is_planar", "size == 31"]);
        assert_eq!(found.rows, [113]);
    }

    /// Requirements written with the digits that the program prints are approximate.
    #[test]
    fn long_decimals_are_approximate() {
        for src in ["adjacency_sum_sq == 24.000000000000007", "spectral_radius == 2.23606797749979 and size == 5"] {
            assert_eq!(refute(6, &query(src)), None, "{src}");
        }
        assert!(refute(6, &query("spectral_radius == 2.25")).is_some());
    }

    /// Vertices and smaller degree of every known parameter set of a strongly regular graph on at
    /// most 40 vertices, without disjoint complete graphs and their complements (Brouwer's tables).
    #[test]
    fn strongly_regular_parameters_match_the_tables() {
        let known = [
            (5, 2), (9, 4), (10, 3), (13, 6), (15, 6), (16, 5), (16, 6), (17, 8), (21, 10), (25, 8), (25, 12),
            (26, 10), (27, 10), (28, 12), (29, 14), (35, 16), (36, 10), (36, 14), (36, 15), (37, 18), (40, 12),
        ];
        for n in 4..=40i64 {
            for k in 1..n - 1 {
                let possible = (0..k).any(|a| {
                    let paths = k * (k - a - 1);
                    let c = paths / (n - k - 1);
                    paths % (n - k - 1) == 0 && 0 < c && c < k && primitive_strongly_regular_possible(n, k, a, c)
                });
                assert_eq!(possible, known.contains(&(n, k.min(n - 1 - k))), "n={n} k={k}");
            }
        }
    }

    #[test]
    fn data_holds_on_every_small_graph() {
        for g in graphs() {
            let found = contradicted_by(&g);
            assert!(found.is_empty(), "{}: {found:?}", crate::graph6::encode_graph6(&g));
        }
    }
}
