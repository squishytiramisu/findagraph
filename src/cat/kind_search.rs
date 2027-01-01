//! Finds structures of any kind that satisfy a formula.
//!
//! The search is simulated annealing with weights that adapt, as in [`crate::search::constraints`]. Moves add,
//! remove or replace one cell, so one loop serves every kind, and a cell that is valid for the
//! kind and clashes with no other keeps the structure valid.

use super::kinds::{forest_frustration, lightest_even_set, pairs_without_rainbow_path, strong_components};
use super::kinds::{temporal_reach, tournament_defects};
use super::parameter::Cost;
use super::structure::{Cell, Kind, Structure};
use super::{find, is_costly};
use crate::graph::builders::Rng;
use crate::query::formula::{eval_formula, format_bool_expr, penalty_formula, BoolExpr, CmpOp, NumExpr, Subject, FAR};
use crate::query::spec::Certificate;

/// What to look for.
#[derive(Clone, Debug)]
pub struct KindQuery {
    pub kind: Kind,
    pub n: usize,
    /// Exact number of cells, if it is given.
    pub cells: Option<usize>,
    /// Smallest and largest label to use, for kinds whose cells have labels.
    pub labels: (i64, i64),
    /// All of these must hold.
    pub formulas: Vec<BoolExpr>,
    /// Steps of each restart.
    pub max_iters: usize,
    pub restarts: usize,
    pub seed: u64,
}

impl KindQuery {
    /// A query with the usual labels and effort. A conjunction is split into its parts.
    pub fn new(kind: Kind, n: usize, formula: BoolExpr) -> Self {
        let mut formulas = Vec::new();
        split_and(formula, &mut formulas);
        KindQuery {
            kind,
            n,
            cells: None,
            labels: default_labels(kind, n),
            formulas,
            max_iters: 40_000,
            restarts: 5,
            seed: 42,
        }
    }
}

/// Labels that a search uses unless told otherwise.
pub fn default_labels(kind: Kind, n: usize) -> (i64, i64) {
    match kind {
        Kind::Signed => (-1, 1),
        Kind::Weighted => (1, 10),
        Kind::Colored => (0, 2),
        Kind::Temporal => (1, n.max(3) as i64),
        _ => (1, 1),
    }
}

/// The best structure found, and how each part of the formula fares on it.
#[derive(Clone, Debug)]
pub struct KindResult {
    pub found: bool,
    pub structure: Structure,
    /// Steps over all restarts.
    pub iterations: usize,
    /// Distance from satisfying each part; 0 if it holds.
    pub penalties: Vec<f64>,
    pub certificates: Vec<Certificate>,
    /// Why no search was made, if the query rules out every structure or is out of range.
    pub refusal: Option<String>,
}

fn split_and(e: BoolExpr, out: &mut Vec<BoolExpr>) {
    match e {
        BoolExpr::And(a, b) => {
            split_and(*a, out);
            split_and(*b, out);
        }
        other => out.push(other),
    }
}

// Guidance

/// How far a structure is from satisfying a condition, 0 exactly if it does.
type Distance = fn(&Structure) -> f64;

/// Smooth distances for true-or-false parameters that should have the given value.
const TOWARDS: &[(Kind, &str, bool, Distance)] = &[
    (Kind::Directed, "is_acyclic", true, |s| (s.n - strong_components(s).len()) as f64),
    (Kind::Directed, "is_strongly_connected", true, |s| strong_components(s).len().saturating_sub(1) as f64),
    (Kind::Directed, "is_tournament", true, |s| tournament_defects(s) as f64),
    (Kind::Signed, "is_balanced", true, |s| {
        let quick = forest_frustration(s) as f64;
        if quick > 0.0 && s.n <= GUIDE_EXACTLY { s.num("frustration_index").unwrap_or(quick) } else { quick }
    }),
    (Kind::Colored, "is_rainbow_connected", true, |s| {
        pairs_without_rainbow_path(s, false).map_or(1.0, |x| x as f64)
    }),
    (Kind::Weighted, "has_negative_cycle", false, |s| lightest_even_set(s).map_or(1.0, |x| x.min(0).abs() as f64)),
];

/// How far a structure is from giving a number to a parameter that can be undefined.
const TOWARDS_DEFINED: &[(Kind, &str, Distance)] = &[
    (Kind::Weighted, "min_spanning_tree_weight", parts),
    (Kind::Weighted, "weighted_diameter", |s| parts(s) + negative_labels(s)),
    (Kind::Weighted, "global_min_cut", negative_labels),
    (Kind::Weighted, "shortest_hamiltonian_cycle", |s| {
        let short: usize = s.neighbors().iter().map(|row| 2usize.saturating_sub(row.len())).sum();
        parts(s) + short as f64
    }),
    (Kind::Temporal, "temporal_diameter", |s| temporal_reach(s).1 as f64),
];

/// Up to this many vertices, NP-hard parameters are quick enough for every step of a search.
const GUIDE_EXACTLY: usize = 12;
/// Most cells that a query can require.
const MAX_CELLS: usize = 1_000_000;
/// Added to the penalty of a condition that uses an undefined value. It is more than the distance
/// from any target, so that a value is always better than none.
const UNDEFINED: f64 = 500.0;

fn parts(s: &Structure) -> f64 {
    s.components().len().saturating_sub(1) as f64
}

fn negative_labels(s: &Structure) -> f64 {
    s.cells.iter().filter(|c| c.label < 0).count() as f64
}

/// Penalty of one part of the formula: 0 exactly if it holds.
fn penalty(s: &Structure, e: &BoolExpr) -> f64 {
    let (name, wanted) = match e {
        BoolExpr::BoolProp(name) => (name, true),
        BoolExpr::Not(inner) => match &**inner {
            BoolExpr::BoolProp(name) => (name, false),
            _ => return number_penalty(s, e),
        },
        _ => return number_penalty(s, e),
    };
    if s.flag(name) == Some(wanted) {
        return 0.0;
    }
    if name == "is_connected" && wanted {
        return parts(s).max(1.0);
    }
    let row = TOWARDS.iter().find(|row| row.0 == s.kind && row.1 == name && row.2 == wanted);
    row.map_or_else(|| number_penalty(s, e), |row| row.3(s).max(1.0))
}

fn number_penalty(s: &Structure, e: &BoolExpr) -> f64 {
    let p = penalty_formula(s, e);
    // Weights can be far off, and only the order of such penalties matters.
    if p < FAR {
        return if p <= 10.0 { p } else { 10.0 + 10.0 * (p / 10.0).ln() };
    }
    if eval_formula(s, e).is_ok() {
        return 10.0 + 10.0 * ((FAR / 10.0).ln() + p - FAR);
    }
    let mut distance = 0.0;
    e.visit_properties(&mut |name| {
        if s.num(name).is_none() && s.flag(name).is_none() {
            let row = TOWARDS_DEFINED.iter().find(|row| row.0 == s.kind && row.1 == name);
            distance += row.map_or(0.0, |row| row.2(s));
        }
    });
    UNDEFINED + distance
}

/// Whether a part should be evaluated only once the others hold.
fn costly(kind: Kind, n: usize, e: &BoolExpr) -> bool {
    let mut out = false;
    e.visit_properties(&mut |name| {
        let base = name.split('(').next().unwrap_or(name);
        out |= match find(kind, base) {
            Some(p) => p.cost == Cost::High,
            None => is_costly(name),
        };
    });
    out && n > GUIDE_EXACTLY
}

// Limits that single comparisons put on the moves

/// The cells a search may use. Parts such as `size == 9` or `rank <= 3` narrow it from the start,
/// which loses nothing because every part must hold.
struct Space {
    kind: Kind,
    n: usize,
    count: (usize, usize),
    /// Sizes of a hyperedge.
    ends: (usize, usize),
    labels: (i64, i64),
}

impl Space {
    /// Fails if there is no structure to look at.
    fn new(q: &KindQuery) -> Result<Space, String> {
        crate::graph::check_vertex_count(q.n)?;
        let what = q.kind.cell_name();
        let (lo, hi) = q.kind.label_range();
        let labels = if q.kind.labeled() { (q.labels.0.max(lo), q.labels.1.min(hi)) } else { (1, 1) };
        if labels.0 > labels.1 || (q.kind == Kind::Signed && labels == (0, 0)) {
            return Err(match q.kind {
                Kind::Signed => "labels must include 1 or -1".to_string(),
                _ => format!("labels must be a range within {lo}..{hi}"),
            });
        }
        let mut ends = if q.kind == Kind::Hyper { (1, q.n) } else { (2, 2) };
        let mut count = q.cells.map_or((0, usize::MAX), |m| (m, m));
        for e in &q.formulas {
            let BoolExpr::Cmp { op, lhs: NumExpr::Prop(name), rhs: NumExpr::Lit(x) } = e else { continue };
            if x.fract() != 0.0 {
                continue;
            }
            let least = if *op == CmpOp::Gt { x + 1.0 } else { *x };
            let most = if *op == CmpOp::Lt { x - 1.0 } else { *x };
            let (from_below, from_above) =
                (matches!(op, CmpOp::Eq | CmpOp::Ge | CmpOp::Gt), matches!(op, CmpOp::Eq | CmpOp::Le | CmpOp::Lt));
            if (from_above && most < 0.0) && matches!(&**name, "size" | "rank" | "corank") {
                return Err(format!("'{}' never holds", format_bool_expr(e)));
            }
            match (&**name, q.kind) {
                ("size", _) => {
                    if from_below {
                        count.0 = count.0.max(least.max(0.0) as usize);
                    }
                    if from_above {
                        count.1 = count.1.min(most as usize);
                    }
                }
                // Without hyperedges both are 0, so only a positive rank says something.
                ("rank", Kind::Hyper) if from_above && most >= 1.0 => ends.1 = ends.1.min(most as usize),
                ("corank", Kind::Hyper) if from_below && least >= 1.0 => {
                    ends.0 = ends.0.max(least as usize);
                    count.0 = count.0.max(1);
                }
                _ => {}
            }
        }
        let mut space = Space { kind: q.kind, n: q.n, count, ends, labels };
        let capacity = space.capacity();
        space.count.1 = space.count.1.min(capacity);
        let (least, most) = space.count;
        if least > most {
            return Err(format!("at least {least} {what}s are asked for, but at most {most} are possible"));
        }
        if least > MAX_CELLS {
            return Err(format!("{least} {what}s are too many to search with; the limit is {MAX_CELLS}"));
        }
        Ok(space)
    }

    /// Most cells that a structure can have.
    fn capacity(&self) -> usize {
        let pairs = self.n * self.n.saturating_sub(1) / 2;
        match self.kind {
            Kind::Simple | Kind::Signed | Kind::Weighted | Kind::Colored => pairs,
            Kind::Directed => 2 * pairs,
            Kind::Multi => if self.n == 0 { 0 } else { usize::MAX },
            Kind::Temporal => {
                usize::try_from(self.labels.1 - self.labels.0 + 1).unwrap_or(usize::MAX).saturating_mul(pairs)
            }
            Kind::Hyper => {
                let mut sum = 0usize;
                let mut choose = 1u128;
                for k in 1..=self.ends.1.min(self.n) {
                    choose = choose.saturating_mul((self.n - k + 1) as u128) / k as u128;
                    if k >= self.ends.0 {
                        sum = sum.saturating_add(usize::try_from(choose).unwrap_or(usize::MAX));
                    }
                }
                sum
            }
        }
    }

    fn label(&self, rng: &mut Rng) -> i64 {
        loop {
            let span = (self.labels.1 - self.labels.0) as u64 + 1;
            let x = self.labels.0 + (rng.next_u64() % span) as i64;
            if self.kind != Kind::Signed || x != 0 {
                return x;
            }
        }
    }

    fn sorted(&self, mut ends: Vec<u32>, label: i64) -> Cell {
        if !self.kind.oriented() {
            ends.sort_unstable();
        }
        Cell { ends, label }
    }

    /// Any cell, or `None` if the draw has a loop that the kind does not allow.
    fn cell(&self, rng: &mut Rng) -> Option<Cell> {
        let mut size = 2;
        if self.kind == Kind::Hyper {
            // Each size is half as likely as the one before, so that no size takes over.
            let (lo, hi) = (self.ends.0, self.ends.1.min(self.n));
            size = lo;
            while size < hi && rng.next_usize(2) == 0 {
                size += 1;
            }
            if size > hi {
                return None;
            }
        }
        let mut ends: Vec<u32> = Vec::with_capacity(size);
        while ends.len() < size {
            let v = rng.next_usize(self.n) as u32;
            if !ends.contains(&v) {
                ends.push(v);
            } else if self.kind != Kind::Hyper {
                if self.kind != Kind::Multi {
                    return None;
                }
                ends.push(v);
            }
        }
        Some(self.sorted(ends, self.label(rng)))
    }

    /// A cell near `c`: with another label, the other direction, or one end moved, added or
    /// dropped.
    fn neighbor(&self, c: &Cell, rng: &mut Rng) -> Option<Cell> {
        let mut ends = c.ends.clone();
        let roll = rng.next_usize(4);
        if self.kind.labeled() && roll < 2 {
            let step = [-1, 1][rng.next_usize(2)];
            let near = (c.label + step).clamp(self.labels.0, self.labels.1);
            let label = match self.kind {
                Kind::Signed => -c.label,
                Kind::Weighted | Kind::Temporal if roll == 0 => near,
                _ => self.label(rng),
            };
            let allowed = self.labels.0 <= label && label <= self.labels.1;
            return (label != c.label && allowed).then_some(Cell { ends, label });
        }
        if self.kind == Kind::Directed && roll == 0 {
            ends.reverse();
            return Some(Cell { ends, label: c.label });
        }
        let i = rng.next_usize(ends.len());
        let v = rng.next_usize(self.n) as u32;
        if self.kind == Kind::Hyper && roll == 0 && ends.len() > self.ends.0 {
            ends.swap_remove(i);
        } else if ends.contains(&v) && self.kind != Kind::Multi {
            return None;
        } else if self.kind == Kind::Hyper && roll == 1 && ends.len() < self.ends.1 {
            ends.push(v);
        } else {
            ends[i] = v;
        }
        let out = self.sorted(ends, c.label);
        (out != *c).then_some(out)
    }

    /// A random structure, sparse unless the number of cells says otherwise.
    fn start(&self, rng: &mut Rng) -> Option<Structure> {
        let usual = self.n + rng.next_usize(self.n + 1);
        let m = usual.clamp(self.count.0, self.count.1);
        let mut s = Structure::empty(self.kind, self.n);
        let mut tries = 0;
        while s.cells.len() < m && tries < 50 * m + 1000 {
            tries += 1;
            if let Some(c) = self.cell(rng).filter(|c| fits(&s, c, None)) {
                s.cells.push(c);
            }
        }
        // Dense structures are nearly full by now; the last cells are found by going through all.
        if s.cells.len() < self.count.0 && self.kind != Kind::Multi {
            self.fill(&mut s, m, rng);
        }
        (s.cells.len() >= self.count.0).then_some(s)
    }

    /// Add cells in lexicographic order until there are `m`.
    fn fill(&self, s: &mut Structure, m: usize, rng: &mut Rng) {
        for size in self.ends.0..=self.ends.1.min(self.n) {
            let mut ends: Vec<usize> = (0..size).collect();
            loop {
                let mut cells = vec![self.sorted(ends.iter().map(|&v| v as u32).collect(), self.label(rng))];
                if self.kind == Kind::Directed {
                    cells.push(Cell { ends: ends.iter().rev().map(|&v| v as u32).collect(), label: 1 });
                }
                if self.kind == Kind::Temporal {
                    let any = cells.remove(0).ends;
                    cells.extend((self.labels.0..=self.labels.1).map(|label| Cell { ends: any.clone(), label }));
                }
                for c in cells {
                    if s.cells.len() == m {
                        return;
                    }
                    if fits(s, &c, None) {
                        s.cells.push(c);
                    }
                }
                // The next set of this size.
                let Some(i) = (0..size).rev().find(|&i| ends[i] < self.n - size + i) else { break };
                ends[i] += 1;
                for j in i + 1..size {
                    ends[j] = ends[j - 1] + 1;
                }
            }
        }
    }

    fn propose(&self, s: &Structure, rng: &mut Rng) -> Option<Edit> {
        let m = s.cells.len();
        let roll = rng.next_usize(10);
        if roll < 3 && m < self.count.1 {
            return self.cell(rng).filter(|c| fits(s, c, None)).map(Edit::Add);
        }
        if m == 0 {
            return None;
        }
        let i = rng.next_usize(m);
        if roll >= 7 && m > self.count.0 {
            return Some(Edit::Remove(i));
        }
        let new = if roll == 6 { self.cell(rng) } else { self.neighbor(&s.cells[i], rng) };
        new.filter(|c| fits(s, c, Some(i))).map(|c| Edit::Replace(i, c))
    }
}

/// Whether a cell clashes with none of the others, apart from the one it is to replace.
fn fits(s: &Structure, c: &Cell, replaced: Option<usize>) -> bool {
    !s.cells.iter().enumerate().any(|(i, d)| Some(i) != replaced && s.clash(c, d))
}

/// A change of one cell. Applying one gives the change that takes it back.
enum Edit {
    Add(Cell),
    Remove(usize),
    /// Undoes `Remove`.
    Insert(usize, Cell),
    /// Undoes `Add`.
    Pop,
    Replace(usize, Cell),
}

fn apply(s: &mut Structure, edit: Edit) -> Edit {
    match edit {
        Edit::Add(c) => {
            s.cells.push(c);
            Edit::Pop
        }
        Edit::Pop => {
            s.cells.pop();
            Edit::Pop
        }
        Edit::Remove(i) => Edit::Insert(i, s.cells.swap_remove(i)),
        Edit::Insert(i, c) => {
            s.cells.push(c);
            let last = s.cells.len() - 1;
            s.cells.swap(i, last);
            Edit::Remove(i)
        }
        Edit::Replace(i, c) => Edit::Replace(i, std::mem::replace(&mut s.cells[i], c)),
    }
}

// The search

/// Penalties of all parts. Costly ones are evaluated only if the others are 0. Until then they
/// keep the value in `last`, or count as violated if that is 0.
fn penalties(s: &Structure, parts: &[(BoolExpr, bool)], last: &[f64]) -> Vec<f64> {
    let mut out: Vec<f64> = parts.iter().map(|(e, costly)| if *costly { 0.0 } else { penalty(s, e) }).collect();
    let quick: f64 = out.iter().sum();
    for (i, (e, _)) in parts.iter().enumerate().filter(|(_, p)| p.1) {
        out[i] = match last[i] {
            _ if quick == 0.0 => penalty(s, e),
            held => if held == 0.0 { 1.0 } else { held },
        };
    }
    out
}

fn certificate(s: &Structure, e: &BoolExpr) -> Certificate {
    let mut values: Vec<String> = Vec::new();
    e.visit_properties(&mut |name| {
        let value = match (s.num(name), s.flag(name)) {
            (Some(x), _) => x.to_string(),
            (_, Some(b)) => b.to_string(),
            _ => "undefined".to_string(),
        };
        let text = format!("{name} = {value}");
        if !values.contains(&text) {
            values.push(text);
        }
    });
    Certificate {
        property: format_bool_expr(e),
        satisfied: eval_formula(s, e) == Ok(true),
        evidence: values.join(", "),
    }
}

/// Search for a structure that satisfies the query. The result depends on the query alone, and
/// `found` is true only if every part of the formula was evaluated again on the final structure.
pub fn find_structure(q: &KindQuery) -> KindResult {
    let report = |s: Structure, iterations: usize| {
        let (structure, valid) = match s.clone().canonical() {
            Ok(s) => (s, true),
            Err(_) => (s, false),
        };
        let certificates: Vec<Certificate> = q.formulas.iter().map(|e| certificate(&structure, e)).collect();
        let penalties = q.formulas.iter().map(|e| penalty(&structure, e)).collect();
        let as_asked = q.cells.unwrap_or(structure.cells.len()) == structure.cells.len();
        let found = valid && as_asked && certificates.iter().all(|c| c.satisfied);
        KindResult { found, structure, iterations, penalties, certificates, refusal: None }
    };
    let space = match Space::new(q) {
        Ok(space) => space,
        Err(reason) => {
            return KindResult {
                found: false,
                structure: Structure::empty(q.kind, 0),
                iterations: 0,
                penalties: Vec::new(),
                certificates: Vec::new(),
                refusal: Some(reason),
            }
        }
    };
    let parts: Vec<(BoolExpr, bool)> =
        q.formulas.iter().map(|e| (e.clone(), costly(q.kind, q.n, e))).collect();
    let mut rng = Rng::new(q.seed);
    let mut best = (f64::INFINITY, Structure::empty(q.kind, q.n));
    let mut iterations = 0;
    for _ in 0..q.restarts.max(1) {
        let Some(mut s) = space.start(&mut rng) else { continue };
        let mut held = penalties(&s, &parts, &vec![0.0; parts.len()]);
        let mut weights = vec![1.0f64; parts.len()];
        let mut lowest = held.iter().sum::<f64>();
        let mut candidate = s.clone();
        let (hot, cold) = (2.0f64, 0.05f64);
        let cooling = (cold / hot).powf(1.0 / (q.max_iters / 4).max(500) as f64);
        let mut heat = hot;
        for step in 0..q.max_iters {
            if lowest == 0.0 {
                break;
            }
            iterations += 1;
            if step > 0 && step % 200 == 0 {
                for (w, &p) in weights.iter_mut().zip(&held) {
                    *w = if p > 0.0 { (*w * 1.15).min(50.0) } else { 1.0 + (*w - 1.0) * 0.9 };
                }
            }
            heat = if heat <= cold { hot } else { heat * cooling };
            let Some(edit) = space.propose(&s, &mut rng) else { continue };
            let undo = apply(&mut s, edit);
            let next = penalties(&s, &parts, &held);
            let rise: f64 = next.iter().zip(&held).zip(&weights).map(|((a, b), w)| (a - b) * w).sum();
            if rise > 0.0 && rng.next_f64() >= (-rise / heat).exp() {
                apply(&mut s, undo);
                continue;
            }
            held = next;
            let sum = held.iter().sum::<f64>();
            if sum < lowest {
                lowest = sum;
                candidate.clone_from(&s);
            }
        }
        if lowest == 0.0 {
            let result = report(candidate.clone(), iterations);
            if result.found {
                return result;
            }
        }
        if lowest < best.0 {
            best = (lowest, candidate);
        }
    }
    report(best.1, iterations)
}
