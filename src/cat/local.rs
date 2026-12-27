//! Parameters whose algebra remembers something about each open vertex on its own. The algebras are
//! in `local_rules.rs`; each serves several parameters, one per question asked of it.

use super::exact::Exact;
use super::fold::{fold, fold_term, Algebra, TooLarge};
use super::parameter::{Accepts, Arg, Cost, Parameter, Value};
use super::partition::potts;
use super::semiring::{Count, Decide, Interpretation, Maximize, Minimize};
use super::structure::{Kind, Structure};
use super::subsets;
use super::term::Term;
use crate::bits::MAX_CAPACITY;
use crate::graph::Graph;
use crate::invariants::max_matching_size;
use crate::props_hard::eval_hard_num;
use crate::snark::is_bridgeless;
use crate::with_row_type;

#[path = "local_matrix.rs"]
mod matrix;
#[path = "local_rules.rs"]
mod rules;

pub use rules::{Classes, Cut, Graded, Hom, Label, Matching, Potts, SetRule, Supply, Unmatched};

/// Any number of neighbors.
const ANY: u32 = !0;
const INDEPENDENT: SetRule = SetRule { inside: 1, outside: ANY, cap: 1 };

/// Largest or smallest cost over all solutions; undefined if there is none. All solutions must end
/// with the same [`State::extra`](super::fold::State::extra).
pub fn optimum_on<A: Algebra, I: Interpretation>(
    rule: &A,
    goal: &I,
    s: &Structure,
    term: &Term,
    cost: impl Fn(&I::Value) -> i64,
) -> Value {
    match fold_term(rule, goal, s, term) {
        Err(e) => e.into(),
        Ok(table) => table.values().next().map_or(Value::Undefined, |x| Value::Num(cost(x) as f64)),
    }
}

/// [`optimum_on`] a term that is compiled for the purpose.
fn optimum<A: Algebra, I: Interpretation>(rule: &A, goal: &I, s: &Structure, cost: impl Fn(&I::Value) -> i64) -> Value {
    Term::new(s).map_or(Value::TooLarge, |term| optimum_on(rule, goal, s, &term, cost))
}

fn smallest(rule: impl Algebra, s: &Structure) -> Value {
    optimum(&rule, &Minimize, s, |x| x.0)
}

fn largest(rule: impl Algebra, s: &Structure) -> Value {
    optimum(&rule, &Maximize, s, |x| x.0)
}

/// [`smallest`] for sets whose optimum can be small although many vertices are open at once, as in
/// dense graphs. There, few states are left if the cost must stay below a bound, so this tries
/// bounds from 0 up for as long as there are fewer sets of that size than states without a bound.
fn smallest_set<A: Algebra>(algebra: A, s: &Structure) -> Value {
    let Some(term) = Term::new(s) else { return Value::TooLarge };
    let mut rule = Graded { algebra, most: 0 };
    let (mut sets, mut sets_to) = (1.0, 1.0);
    while sets_to < 4.0 * 2f64.powi(term.width as i32) {
        match fold_term(&rule, &Decide, s, &term) {
            Err(e) => return e.into(),
            Ok(table) if !table.is_empty() => return Value::Num(rule.most as f64),
            Ok(_) => rule.most += 1,
        }
        if rule.most > 2 * s.n as u64 {
            return Value::Undefined;
        }
        sets *= (s.n as f64 + 1.0 - rule.most as f64) / rule.most as f64;
        sets_to += sets;
    }
    optimum_on(&rule.algebra, &Minimize, s, &term, |x| x.0)
}

/// Number of solutions.
fn count(rule: impl Algebra, s: &Structure) -> Value {
    match fold(&rule, &Count, s) {
        Err(e) => e.into(),
        Ok(table) => Value::Num(table.get(&0).map_or(0.0, Exact::to_f64)),
    }
}

/// Number of solutions of cost `k`.
fn count_of_cost(algebra: impl Algebra, k: u64, s: &Structure) -> Value {
    match fold(&Graded { algebra, most: k }, &Count, s) {
        Err(e) => e.into(),
        Ok(table) => Value::Num(table.get(&k).map_or(0.0, Exact::to_f64)),
    }
}

/// A whole-number argument. Its range has been checked.
fn whole(args: &[Arg]) -> usize {
    match args.first() {
        Some(Arg::Num(x)) => *x as usize,
        _ => 0,
    }
}

fn pattern(args: &[Arg]) -> Structure {
    match args.first() {
        Some(Arg::Graph(_, g)) => g.clone(),
        _ => Structure::empty(Kind::Simple, 0),
    }
}

fn total_domination(s: &Structure, _: &[Arg]) -> Value {
    if s.neighbors().iter().any(Vec::is_empty) {
        return Value::Undefined;
    }
    smallest_set(SetRule { inside: 0b10, outside: 0b10, cap: 1 }, s)
}

fn independent_domination(s: &Structure, _: &[Arg]) -> Value {
    smallest_set(SetRule { inside: 1, outside: 0b10, cap: 1 }, s)
}

fn k_domination(s: &Structure, args: &[Arg]) -> Value {
    let k = whole(args);
    let max_degree = s.neighbors().iter().map(Vec::len).max().unwrap_or(0);
    if k > max_degree {
        return Value::Num(s.n as f64);
    }
    if k >= 1 << 14 {
        return Value::TooLarge;
    }
    smallest_set(Supply(&[Label { cost: 0, needs: k as u16, gives: 0 }, Label { cost: 1, needs: 0, gives: 1 }]), s)
}

fn roman_domination(s: &Structure, _: &[Arg]) -> Value {
    let labels = [
        Label { cost: 0, needs: 1, gives: 0 },
        Label { cost: 1, needs: 0, gives: 0 },
        Label { cost: 2, needs: 0, gives: 1 },
    ];
    smallest_set(Supply(&labels), s)
}

fn independent_sets(s: &Structure, _: &[Arg]) -> Value {
    count(INDEPENDENT, s)
}

fn independent_sets_of_size(s: &Structure, args: &[Arg]) -> Value {
    count_of_cost(INDEPENDENT, whole(args) as u64, s)
}

fn induced_matching(s: &Structure, _: &[Arg]) -> Value {
    match largest(SetRule { inside: 0b10, outside: ANY, cap: 2 }, s) {
        Value::Num(x) => Value::Num(x / 2.0),
        other => other,
    }
}

fn perfect_matchings(s: &Structure, _: &[Arg]) -> Value {
    count(Matching(Unmatched::None), s)
}

fn matchings(s: &Structure, _: &[Arg]) -> Value {
    count(Matching(Unmatched::Any), s)
}

fn matchings_of_size(s: &Structure, args: &[Arg]) -> Value {
    count_of_cost(Matching(Unmatched::Any), whole(args) as u64, s)
}

/// The smallest maximal matching is also a smallest edge dominating set. If many vertices are open
/// at once, the graph is dense and has few maximal independent sets, which give the answer too.
fn edge_domination(s: &Structure, _: &[Arg]) -> Value {
    let Some(term) = Term::new(s) else { return Value::TooLarge };
    let states = 3f64.powi(term.width as i32);
    if let Some(nbrs) = s.masks().filter(|_| states > 1e4) {
        let mut search = Uncovered { nbrs, graph: s.to_graph(), best: s.n, steps: states as u64 };
        let all = if s.n == 64 { !0 } else { (1 << s.n) - 1 };
        if search.visit(all, 0, 0) {
            return Value::Num(search.best as f64);
        }
    }
    optimum_on(&Matching(Unmatched::Independent), &Minimize, s, &term, |x| x.0)
}

/// Searches the maximal independent sets (Bron–Kerbosch) for the ends that a smallest edge
/// dominating set leaves out. If it leaves out `I`, it needs one edge per other vertex, less one
/// for each pair that a matching joins. Moving a vertex to `I` never makes that larger.
struct Uncovered {
    nbrs: Vec<u64>,
    graph: Graph<u128>,
    best: usize,
    /// Gives up at 0.
    steps: u64,
}

impl Uncovered {
    /// Extend `chosen` by vertices of `free`. Those in `tried` belong to sets already seen.
    fn visit(&mut self, mut free: u64, mut tried: u64, chosen: u64) -> bool {
        if self.steps == 0 {
            return false;
        }
        self.steps -= 1;
        let n = self.nbrs.len();
        if (n - (free | chosen).count_ones() as usize).div_ceil(2) >= self.best {
            return true;
        }
        let Some(pivot) = ones(free | tried).min_by_key(|&v| (free & (self.nbrs[v] | 1 << v)).count_ones()) else {
            let mut rest = self.graph.clone();
            for v in ones(chosen) {
                for u in ones(self.nbrs[v]) {
                    rest.remove_edge(u, v);
                }
            }
            self.best = self.best.min(n - chosen.count_ones() as usize - max_matching_size(&rest));
            return true;
        };
        for v in ones(free & (self.nbrs[pivot] | 1 << pivot)) {
            if !self.visit(free & !self.nbrs[v] & !(1 << v), tried & !self.nbrs[v], chosen | 1 << v) {
                return false;
            }
            free &= !(1 << v);
            tried |= 1 << v;
        }
        true
    }
}

fn ones(mut set: u64) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        let v = (set != 0).then(|| set.trailing_zeros() as usize);
        set &= set.wrapping_sub(1);
        v
    })
}

/// Largest total label of the cells between two sides, one of which may be empty.
pub fn heaviest_cut(s: &Structure) -> Value {
    let total: i64 = s.cells.iter().map(|c| c.label).sum();
    optimum(&Classes { most: 2, proper: false }, &Minimize, s, |x| total - x.0)
}

/// Smallest total label of a cut that has exactly `k` vertices on one side, for each `k <= most`.
pub fn lightest_cuts_by_size(s: &Structure, most: usize) -> Result<Vec<Option<i64>>, TooLarge> {
    let table = fold(&Cut { most: most as u64 }, &Minimize, s)?;
    Ok((0..=most as u64).map(|k| table.get(&k).map(|x| x.0)).collect())
}

fn max_cut(s: &Structure, _: &[Arg]) -> Value {
    heaviest_cut(s)
}

/// Smallest total label between halves of sizes `floor(n/2)` and `ceil(n/2)`.
pub fn bisection_width(s: &Structure, _: &[Arg]) -> Value {
    match lightest_cuts_by_size(s, s.n / 2) {
        Err(e) => e.into(),
        Ok(cuts) => cuts[s.n / 2].map_or(Value::Undefined, |x| Value::Num(x as f64)),
    }
}

/// Smallest total label of a cut per vertex on its smaller side; undefined below 2 vertices.
pub fn cheeger_constant(s: &Structure, _: &[Arg]) -> Value {
    match lightest_cuts_by_size(s, s.n / 2) {
        Err(e) => e.into(),
        Ok(cuts) => cuts
            .iter()
            .enumerate()
            .skip(1)
            .filter_map(|(k, cut)| cut.map(|x| x as f64 / k as f64))
            .min_by(f64::total_cmp)
            .map_or(Value::Undefined, Value::Num),
    }
}

fn odd_cycle_transversal(s: &Structure, _: &[Arg]) -> Value {
    // Two sides without edges inside, and a third place that allows everything at a cost of 1.
    let target = vec![vec![1, 2], vec![0, 2], vec![0, 1, 2]];
    smallest(Hom { target, cost: vec![0, 0, 1], negative: None }, s)
}

/// Number of maps from `source` to `target` that send edges to edges.
fn homs(source: &Structure, target: &Structure) -> Value {
    Hom::to(target).map_or(Value::TooLarge, |rule| count(rule, source))
}

fn homs_to(s: &Structure, args: &[Arg]) -> Value {
    homs(s, &pattern(args))
}

fn homs_from(s: &Structure, args: &[Arg]) -> Value {
    homs(&pattern(args), s)
}

fn hom_density(s: &Structure, args: &[Arg]) -> Value {
    let source = pattern(args);
    match homs(&source, s) {
        _ if s.n == 0 => Value::Undefined,
        // A state can name the target, so n < 2^16, and with at most 64 vertices in the pattern
        // the number of all maps is a finite f64.
        Value::Num(x) => Value::Num(x / Exact::from(s.n as i128).power(source.n as u32).to_f64()),
        other => other,
    }
}

/// `x / k` for a multiple `x` of `k`.
fn divided(x: &Exact, k: u32) -> Exact {
    let (negative, digits) = match x {
        Exact::Small(x) => return Exact::from(x / i128::from(k)),
        Exact::Big(negative, digits) => (*negative, digits),
    };
    let (mut out, mut rest) = (Exact::from(0), 0u64);
    for &d in digits.iter().rev() {
        rest = rest << 32 | u64::from(d);
        out = out.times(&Exact::from(1 << 32)).plus(&Exact::from(i128::from(rest / u64::from(k))));
        rest %= u64::from(k);
    }
    if negative { out.negated() } else { out }
}

/// Number of ways to put nonzero integers modulo `k` on directed cells such that inflow equals
/// outflow at every vertex. By Fourier inversion over the potentials of the vertices it is
/// `(-1)^m k^-n` times the sum of `(1 - k)^(cells inside a class)` over all maps to `k` colors.
pub fn flows(s: &Structure, k: u32) -> Result<Exact, TooLarge> {
    let mut plain = s.clone();
    plain.cells.iter_mut().for_each(|c| c.label = 1);
    let table = fold(&Classes { most: k, proper: false }, &Potts { k, x: 1 - i64::from(k) }, &plain)?;
    let mut out = table.get(&0).cloned().unwrap_or(Exact::from(0));
    for _ in 0..s.n {
        out = divided(&out, k);
    }
    Ok(if s.cells.len() % 2 == 1 { out.negated() } else { out })
}

/// [`flows`] of a connected simple graph, where the sum over maps is a [`subsets::Potts`] model.
fn flows_of_graph(s: &Structure, k: u32) -> Result<Exact, TooLarge> {
    if k < 2 {
        return flows(s, k);
    }
    // The values on the edges outside a spanning tree decide the rest.
    let bits = ((k as f64).log2() * (s.cells.len() + 1 - s.n) as f64) as usize + 1;
    let k = i64::from(k);
    let found = potts(s, subsets::Potts { colors: k, inside: 1 - k, across: 1, divisor: k }, bits)?;
    Ok(if s.cells.len() % 2 == 1 { found.negated() } else { found })
}

fn num_flows(s: &Structure, args: &[Arg]) -> Value {
    let mut product = Exact::from(1);
    for part in s.components() {
        match flows_of_graph(&s.induced(&part), whole(args) as u32) {
            Err(e) => return e.into(),
            Ok(x) => product = product.times(&x),
        }
    }
    Value::Num(product.to_f64())
}

/// Without a bridge there is a 6-flow (Seymour), so only 2 to 5 need a test.
fn flow_number(s: &Structure, _: &[Arg]) -> Value {
    let parts: Vec<Structure> = s.components().iter().map(|c| s.induced(c)).collect();
    if parts.iter().any(|c| c.n > MAX_CAPACITY) {
        return Value::TooLarge;
    }
    if !parts.iter().all(|c| with_row_type!(c.n, B => is_bridgeless(&c.to_graph::<B>()))) {
        return Value::Undefined;
    }
    let mut k = 2;
    for part in &parts {
        let degrees: Vec<usize> = part.neighbors().iter().map(Vec::len).collect();
        if degrees.iter().all(|d| d % 2 == 0) {
            continue;
        }
        k = k.max(3);
        // 6 edge-disjoint paths between any two vertices give a 3-flow (Lovász, Thomassen, Wu and
        // Zhang 2013) and 4 give a 4-flow (Jaeger 1979).
        let connectivity = match degrees.iter().min() {
            Some(4..) if part.n <= 4096 => with_row_type!(part.n, B => eval_hard_num(&part.to_graph::<B>(), "edge_connectivity")),
            _ => None,
        };
        let enough = match connectivity {
            Some(c) if c >= 6.0 => 3,
            Some(c) if c >= 4.0 => 4,
            _ => 6,
        };
        while k < enough {
            match flows_of_graph(part, k) {
                Err(e) => return e.into(),
                Ok(x) if x.is_zero() => k += 1,
                Ok(_) => break,
            }
        }
    }
    Value::Num(f64::from(k))
}

/// The common fields of the entries below.
const BASE: Parameter = Parameter {
    name: "",
    number: 0,
    kind: Kind::Simple,
    label: "",
    group: "",
    description: "",
    accepts: &[],
    example: "",
    boolean: false,
    cost: Cost::Low,
    eval: |_, _| Value::Undefined,
};

/// Largest number accepted where any number makes sense.
const LARGE: i64 = 1_000_000;

pub const PARAMETERS: &[Parameter] = &[
    Parameter {
        name: "total_domination_number",
        number: 83,
        label: "Total Domination Number",
        group: "Domination",
        description: "Fewest vertices such that every vertex has a neighbor among them; undefined with an isolated vertex.",
        cost: Cost::High,
        eval: total_domination,
        ..BASE
    },
    Parameter {
        name: "independent_domination_number",
        number: 85,
        label: "Independent Domination Number",
        group: "Domination",
        description: "Fewest vertices of a maximal independent set, which are the independent sets that dominate.",
        cost: Cost::High,
        eval: independent_domination,
        ..BASE
    },
    Parameter {
        name: "k_domination_number",
        number: 88,
        label: "k-Domination Number",
        group: "Domination",
        description: "Fewest vertices such that every other vertex has at least k neighbors among them.",
        accepts: &[Accepts::Whole { name: "k", min: 1, max: LARGE }],
        example: "2",
        cost: Cost::High,
        eval: k_domination,
        ..BASE
    },
    Parameter {
        name: "roman_domination_number",
        number: 87,
        label: "Roman Domination Number",
        group: "Domination",
        description: "Smallest total of labels 0, 1 and 2 on the vertices such that every 0 has a neighbor labeled 2.",
        cost: Cost::High,
        eval: roman_domination,
        ..BASE
    },
    Parameter {
        name: "edge_domination_number",
        number: 86,
        label: "Edge Domination Number",
        group: "Domination",
        description: "Fewest edges such that every other edge shares an end with one of them; also the size of the smallest maximal matching.",
        cost: Cost::High,
        eval: edge_domination,
        ..BASE
    },
    Parameter {
        name: "num_independent_sets",
        number: 15,
        label: "Independent Sets",
        group: "Counting",
        description: "Number of independent sets, with the empty one (Merrifield–Simmons index).",
        eval: independent_sets,
        ..BASE
    },
    Parameter {
        name: "independent_set_count",
        number: 169,
        label: "Independent Sets of Size k",
        group: "Counting",
        description: "Number of independent sets with k vertices, the coefficients of the independence polynomial.",
        accepts: &[Accepts::Whole { name: "k", min: 0, max: LARGE }],
        example: "3",
        eval: independent_sets_of_size,
        ..BASE
    },
    Parameter {
        name: "num_matchings",
        number: 16,
        label: "Matchings",
        group: "Counting",
        description: "Number of matchings, with the empty one (Hosoya index).",
        cost: Cost::High,
        eval: matchings,
        ..BASE
    },
    Parameter {
        name: "num_perfect_matchings",
        number: 14,
        label: "Perfect Matchings",
        group: "Counting",
        description: "Number of matchings that cover every vertex.",
        cost: Cost::High,
        eval: perfect_matchings,
        ..BASE
    },
    Parameter {
        name: "matching_count",
        number: 168,
        label: "Matchings of Size k",
        group: "Counting",
        description: "Number of matchings with k edges, the coefficients of the matching polynomial without their signs.",
        accepts: &[Accepts::Whole { name: "k", min: 0, max: LARGE }],
        example: "2",
        cost: Cost::High,
        eval: matchings_of_size,
        ..BASE
    },
    Parameter {
        name: "induced_matching_number",
        number: 72,
        label: "Induced Matching Number",
        group: "Matching & Cover",
        description: "Most edges that pairwise share no end and are not joined by an edge.",
        cost: Cost::High,
        eval: induced_matching,
        ..BASE
    },
    Parameter {
        name: "max_cut",
        number: 62,
        label: "Maximum Cut",
        group: "Connectivity & Cuts",
        description: "Most edges between the two sides of a split of the vertices.",
        cost: Cost::High,
        eval: max_cut,
        ..BASE
    },
    Parameter {
        name: "bisection_width",
        number: 63,
        label: "Bisection Width",
        group: "Connectivity & Cuts",
        description: "Fewest edges between two sides of sizes ⌊n/2⌋ and ⌈n/2⌉.",
        cost: Cost::High,
        eval: bisection_width,
        ..BASE
    },
    Parameter {
        name: "cheeger_constant",
        number: 61,
        label: "Cheeger Constant",
        group: "Connectivity & Cuts",
        description: "Minimum of edges leaving S divided by |S| over nonempty sets S of at most n/2 vertices; undefined below 2 vertices.",
        cost: Cost::High,
        eval: cheeger_constant,
        ..BASE
    },
    Parameter {
        name: "odd_cycle_transversal",
        number: 78,
        label: "Odd Cycle Transversal",
        group: "Connectivity & Cuts",
        description: "Fewest vertices whose removal leaves a bipartite graph.",
        cost: Cost::High,
        eval: odd_cycle_transversal,
        ..BASE
    },
    Parameter {
        name: "homs_to",
        number: 12,
        label: "Homomorphisms to H",
        group: "Homomorphisms & Flows",
        description: "Number of maps from the vertices to those of H that send every edge to an edge.",
        accepts: &[Accepts::Pattern { name: "H" }],
        example: "C5",
        eval: homs_to,
        ..BASE
    },
    Parameter {
        name: "homs_from",
        number: 12,
        label: "Homomorphisms from F",
        group: "Homomorphisms & Flows",
        description: "Number of maps from the vertices of F to those of the graph that send every edge to an edge.",
        accepts: &[Accepts::Pattern { name: "F" }],
        example: "C5",
        eval: homs_from,
        ..BASE
    },
    Parameter {
        name: "hom_density",
        number: 12,
        label: "Homomorphism Density",
        group: "Homomorphisms & Flows",
        description: "Chance that a random map from the vertices of F sends every edge to an edge; undefined without vertices.",
        accepts: &[Accepts::Pattern { name: "F" }],
        example: "C4",
        eval: hom_density,
        ..BASE
    },
    Parameter {
        name: "num_flows",
        number: 166,
        label: "Nowhere-Zero k-Flows",
        group: "Homomorphisms & Flows",
        description: "Number of nowhere-zero flows with values modulo k, which is the flow polynomial at k.",
        accepts: &[Accepts::Whole { name: "k", min: 1, max: 65_535 }],
        example: "3",
        cost: Cost::High,
        eval: num_flows,
        ..BASE
    },
    Parameter {
        name: "flow_number",
        number: 112,
        label: "Flow Number",
        group: "Homomorphisms & Flows",
        description: "Smallest k from 2 for which there is a nowhere-zero k-flow; undefined with a bridge.",
        cost: Cost::High,
        eval: flow_number,
        ..BASE
    },
    Parameter {
        name: "degree",
        number: 22,
        label: "k-th Largest Degree",
        group: "Degrees",
        description: "Entry k of the degrees in decreasing order; undefined for k above the number of vertices.",
        accepts: &[Accepts::Whole { name: "k", min: 1, max: LARGE }],
        example: "2",
        eval: matrix::degree,
        ..BASE
    },
    Parameter {
        name: "rich_club",
        number: 206,
        label: "Rich-Club Coefficient",
        group: "Degrees",
        description: "Share of the pairs of vertices of degree above k that are adjacent; undefined with fewer than 2 such vertices.",
        accepts: &[Accepts::Whole { name: "k", min: 0, max: LARGE }],
        example: "2",
        eval: matrix::rich_club,
        ..BASE
    },
    Parameter {
        name: "adjacency_eigenvalue",
        number: 142,
        label: "k-th Largest Adjacency Eigenvalue",
        group: "Adjacency Spectrum",
        description: "Entry k of the adjacency eigenvalues in decreasing order; undefined for k above the number of vertices.",
        accepts: &[Accepts::Whole { name: "k", min: 1, max: LARGE }],
        example: "3",
        eval: matrix::adjacency_eigenvalue,
        ..BASE
    },
    Parameter {
        name: "laplacian_eigenvalue",
        number: 143,
        label: "k-th Largest Laplacian Eigenvalue",
        group: "Laplacian Spectrum",
        description: "Entry k of the eigenvalues of L = D − A in decreasing order; undefined for k above the number of vertices.",
        accepts: &[Accepts::Whole { name: "k", min: 1, max: LARGE }],
        example: "2",
        eval: matrix::laplacian_eigenvalue,
        ..BASE
    },
    Parameter {
        name: "characteristic_coefficient",
        number: 163,
        label: "Characteristic Coefficient",
        group: "Adjacency Spectrum",
        description: "Coefficient of xⁿ⁻ᵏ in the characteristic polynomial det(xI − A); undefined for k above the number of vertices.",
        accepts: &[Accepts::Whole { name: "k", min: 0, max: LARGE }],
        example: "4",
        eval: matrix::characteristic_coefficient,
        ..BASE
    },
];

#[cfg(test)]
mod tests {
    use super::super::fold::check_laws;
    use super::super::functor::named_graph;
    use super::*;
    use crate::builders::Rng;

    fn value(g: &Structure, name: &str) -> Value {
        let (base, rest) = name.split_once('(').unwrap_or((name, ""));
        let args: Vec<Arg> = match rest.trim_end_matches(')') {
            "" => Vec::new(),
            x => vec![x.parse().map_or_else(|_| Arg::Graph(x.into(), named_graph(x).unwrap()), Arg::Num)],
        };
        (PARAMETERS.iter().find(|p| p.name == base).unwrap().eval)(g, &args)
    }

    fn random(n: usize, p: f64, rng: &mut Rng) -> Structure {
        let pairs = (0..n).flat_map(|v| (0..v).map(move |u| (u, v)));
        Structure::simple(n, pairs.filter(|_| rng.next_f64() < p).collect::<Vec<_>>())
    }

    fn orders(n: usize) -> Vec<Vec<usize>> {
        let step = [3, 5, 7].into_iter().find(|k| n % k != 0).unwrap();
        vec![(0..n).collect(), (0..n).rev().collect(), (0..n).map(|i| i * step % n).collect()]
    }

    #[test]
    fn values_do_not_depend_on_the_order() {
        let mut graphs: Vec<Structure> =
            ["Petersen", "K5", "K3_4", "C7", "P6"].iter().map(|g| named_graph(g).unwrap()).collect();
        graphs.push(random(8, 0.2, &mut Rng::new(1)));
        for g in &graphs {
            let orders = orders(g.n);
            check_laws(&SetRule { inside: 0b10, outside: 0b10, cap: 1 }, g, &orders);
            check_laws(&SetRule { inside: 0b10, outside: ANY, cap: 2 }, g, &orders);
            check_laws(&Graded { algebra: INDEPENDENT, most: 3 }, g, &orders);
            for needs in 1..4 {
                let labels = [(0, needs, 0), (1, 0, 1), (2, 0, 2)];
                check_laws(&Supply(&labels.map(|(cost, needs, gives)| Label { cost, needs, gives })), g, &orders);
            }
            for unmatched in [Unmatched::Any, Unmatched::None, Unmatched::Independent] {
                check_laws(&Matching(unmatched), g, &orders);
                check_laws(&Graded { algebra: Matching(unmatched), most: 2 }, g, &orders);
            }
            check_laws(&Cut { most: 4 }, g, &orders);
            check_laws(&Hom::to(&named_graph("C5").unwrap()).unwrap(), g, &orders);
            let target = vec![vec![1, 2], vec![0, 2], vec![0, 1, 2]];
            check_laws(&Hom { target, cost: vec![0, 0, 1], negative: None }, g, &orders);
        }
    }

    #[test]
    fn color_classes_do_not_depend_on_the_order() {
        for g in ["Petersen", "K5", "K3_4", "C7"].map(|g| named_graph(g).unwrap()) {
            for (k, x) in [(2, -1), (3, 0), (4, -3), (100, 2)] {
                let mut seen = None;
                for order in orders(g.n) {
                    let mut term = Term::with_order(&g, &order).unwrap();
                    for quotient in [true, false] {
                        if !quotient {
                            term.steps.iter_mut().for_each(|s| s.classes.clear());
                        }
                        let total = fold_term(&Classes { most: k, proper: false }, &Potts { k, x }, &g, &term).unwrap();
                        assert_eq!(*seen.get_or_insert(total.clone()), total);
                    }
                }
            }
        }
    }

    #[test]
    fn known_values() {
        for (g, name, want) in [
            ("Petersen", "total_domination_number", 4.0),
            ("Petersen", "k_domination_number(2)", 4.0),
            ("Petersen", "k_domination_number(9)", 10.0),
            ("Petersen", "roman_domination_number", 6.0),
            ("Petersen", "edge_domination_number", 3.0),
            ("Petersen", "num_independent_sets", 76.0),
            ("Petersen", "independent_set_count(2)", 30.0),
            ("Petersen", "independent_set_count(4)", 5.0),
            ("Petersen", "num_perfect_matchings", 6.0),
            ("Petersen", "num_matchings", 332.0),
            ("Petersen", "matching_count(5)", 6.0),
            ("Petersen", "matching_count(6)", 0.0),
            ("Petersen", "max_cut", 12.0),
            ("Petersen", "bisection_width", 5.0),
            ("Petersen", "cheeger_constant", 1.0),
            ("Petersen", "odd_cycle_transversal", 3.0),
            ("Petersen", "homs_from(C5)", 120.0),
            ("Petersen", "homs_to(K3)", 120.0),
            ("Petersen", "hom_density(C4)", 0.015),
            ("Petersen", "num_flows(4)", 0.0),
            ("Petersen", "num_flows(6)", 1920.0),
            ("Petersen", "flow_number", 5.0),
            ("C6", "num_independent_sets", 18.0),
            ("C6", "induced_matching_number", 2.0),
            ("K20_20", "num_independent_sets", 2_097_151.0),
            ("K20", "num_perfect_matchings", 654_729_075.0),
            ("K40", "max_cut", 400.0),
            ("K40", "edge_domination_number", 20.0),
            ("K40", "flow_number", 3.0),
            ("K24", "k_domination_number(7)", 7.0),
            ("K24", "characteristic_coefficient(24)", -23.0),
            // The total before the division by k^n is far above an i128.
            ("C64", "num_flows(1000)", 999.0),
            ("K3_3", "rich_club(2)", 0.6),
        ] {
            assert_eq!(value(&named_graph(g).unwrap(), name), Value::Num(want), "{name} of {g}");
        }
        let undefined = ["degree(6)", "rich_club(4)", "adjacency_eigenvalue(6)", "laplacian_eigenvalue(6)",
            "characteristic_coefficient(6)"];
        for name in undefined {
            assert_eq!(value(&named_graph("K5").unwrap(), name), Value::Undefined, "{name}");
        }
        assert_eq!(value(&named_graph("P4").unwrap(), "flow_number"), Value::Undefined);
        assert_eq!(value(&named_graph("K1").unwrap(), "total_domination_number"), Value::Undefined);
    }

    #[test]
    fn a_large_sparse_target_is_handled() {
        // Closed walks of length 4 on a cycle: 6 per vertex.
        let ring = Structure::simple(3000, (0..3000).map(|v| (v, (v + 1) % 3000)));
        assert_eq!(value(&ring, "homs_from(C4)"), Value::Num(18_000.0));
        assert_eq!(value(&ring, "homs_from(C5)"), Value::Num(0.0));
    }

    /// Nonzero flows modulo `k` by deletion and contraction, on edges that may repeat.
    fn flows_by_contraction(edges: &[(usize, usize)], k: i64) -> i64 {
        let Some((&(u, v), rest)) = edges.split_last() else { return 1 };
        if u == v {
            return (k - 1) * flows_by_contraction(rest, k);
        }
        let join = |x| if x == u { v } else { x };
        let contracted: Vec<_> = rest.iter().map(|&(a, b)| (join(a), join(b))).collect();
        flows_by_contraction(&contracted, k) - flows_by_contraction(rest, k)
    }

    #[test]
    fn random_graphs_match_the_definitions() {
        let mut rng = Rng::new(7);
        for round in 0..12 {
            let n = 8 + round % 2;
            let g = random(n, [0.25, 0.4, 0.6][round % 3], &mut rng);
            let edges: Vec<(usize, usize)> = g.cells.iter().map(|c| (c.ends[0] as usize, c.ends[1] as usize)).collect();
            let nbrs = g.masks().unwrap();
            let num = |name: &str| match value(&g, name) {
                Value::Num(x) => Some(x),
                Value::Undefined => None,
                other => panic!("{other:?}"),
            };
            let check = |name: &str, want: Option<f64>| assert_eq!(num(name), want, "{name} of n={n} {edges:?}");
            let some = |x: u32| Some(f64::from(x));
            let sets = 0u64..1 << n;
            let inside = |set: u64, v: usize| (nbrs[v] & set).count_ones();
            let least = |ok: &dyn Fn(u64) -> bool| sets.clone().filter(|&x| ok(x)).map(|x| x.count_ones()).min().map(f64::from);

            check("total_domination_number", least(&|x| (0..n).all(|v| inside(x, v) > 0)));
            for k in 1..4 {
                let want = least(&|x| (0..n).all(|v| x >> v & 1 == 1 || inside(x, v) >= k));
                check(&format!("k_domination_number({k})"), want);
            }
            let bipartite = |keep: u64| {
                sets.clone().any(|side| edges.iter().all(|&(u, v)| {
                    (keep >> u & keep >> v & 1 == 0) || (side >> u ^ side >> v) & 1 == 1
                }))
            };
            check("odd_cycle_transversal", least(&|x| bipartite(!x)));
            // With the vertices labeled 2 fixed, 1 goes to those that have no such neighbor.
            let roman = sets.clone().map(|two| {
                let alone = (0..n).filter(|&v| two >> v & 1 == 0 && inside(two, v) == 0).count() as u32;
                2 * two.count_ones() + alone
            });
            check("roman_domination_number", roman.min().map(f64::from));

            let cut = |x: u64| edges.iter().filter(|&&(u, v)| (x >> u ^ x >> v) & 1 == 1).count() as u32;
            check("max_cut", sets.clone().map(cut).max().map(f64::from));
            let halves = sets.clone().filter(|x| x.count_ones() as usize == n / 2);
            check("bisection_width", halves.map(cut).min().map(f64::from));
            let ratios = sets.clone().filter(|x| (1..=n / 2).contains(&(x.count_ones() as usize)));
            let ratios = ratios.map(|x| f64::from(cut(x)) / f64::from(x.count_ones()));
            check("cheeger_constant", ratios.min_by(f64::total_cmp));

            let independent = |x: u64| (0..n).all(|v| x >> v & 1 == 0 || inside(x, v) == 0);
            let induced = sets.clone().filter(|&x| (0..n).all(|v| x >> v & 1 == 0 || inside(x, v) == 1));
            check("induced_matching_number", induced.map(|x| x.count_ones() / 2).max().map(f64::from));
            for k in 0..5 {
                let want = sets.clone().filter(|&x| x.count_ones() == k && independent(x)).count();
                check(&format!("independent_set_count({k})"), some(want as u32));
            }

            // All matchings, as the sets of their ends.
            let mut matchings = vec![0u64];
            for &(u, v) in &edges {
                let ends = 1u64 << u | 1 << v;
                let more: Vec<u64> = matchings.iter().filter(|&&x| x & ends == 0).map(|x| x | ends).collect();
                matchings.extend(more);
            }
            let pairs = |x: &u64| x.count_ones() / 2;
            check("num_matchings", some(matchings.len() as u32));
            check("num_perfect_matchings", some(matchings.iter().filter(|x| pairs(x) * 2 == n as u32).count() as u32));
            check("matching_count(3)", some(matchings.iter().filter(|x| pairs(x) == 3).count() as u32));
            let maximal = matchings.iter().filter(|&&x| independent(!x & ((1 << n) - 1)));
            check("edge_domination_number", maximal.map(pairs).min().map(f64::from));

            let flows: Vec<i64> = (2..=6).map(|k| flows_by_contraction(&edges, k)).collect();
            for (k, &want) in (2..).zip(&flows) {
                check(&format!("num_flows({k})"), Some(want as f64));
            }
            check("num_flows(1)", some(u32::from(edges.is_empty())));
            check("flow_number", flows.iter().position(|&x| x != 0).map(|i| i as f64 + 2.0));

            let joined = |a: &Structure, u: usize, v: usize| a.masks().unwrap()[u] >> v & 1 == 1;
            let count_maps = |a: &Structure, b: &Structure| {
                let to: Vec<Vec<bool>> = (0..b.n).map(|u| (0..b.n).map(|v| joined(b, u, v)).collect()).collect();
                let ends: Vec<_> = a.cells.iter().map(|c| (c.ends[0], c.ends[1])).collect();
                let image = |map: usize, v: u32| map / b.n.pow(v) % b.n;
                let maps = 0..b.n.pow(a.n as u32);
                maps.filter(|&m| ends.iter().all(|&(u, v)| to[image(m, u)][image(m, v)])).count() as f64
            };
            check("homs_to(P3)", Some(count_maps(&g, &named_graph("P3").unwrap())));
            for f in ["P1", "C4", "K1_3"] {
                let want = count_maps(&named_graph(f).unwrap(), &g);
                check(&format!("homs_from({f})"), Some(want));
                let all = (n as f64).powi(named_graph(f).unwrap().n as i32);
                check(&format!("hom_density({f})"), Some(want / all));
            }

            let mut degrees: Vec<u32> = nbrs.iter().map(|x| x.count_ones()).collect();
            degrees.sort_unstable_by(|a, b| b.cmp(a));
            check("degree(3)", some(degrees[2]));
            let rich: Vec<usize> = (0..n).filter(|&v| nbrs[v].count_ones() > 2).collect();
            let within = edges.iter().filter(|(u, v)| rich.contains(u) && rich.contains(v)).count();
            let pairs = rich.len() * rich.len().saturating_sub(1) / 2;
            check("rich_club(2)", (pairs > 0).then(|| within as f64 / pairs as f64));

            // The characteristic polynomial from its roots.
            let mut poly = vec![1.0];
            for k in 1..=n {
                let root = num(&format!("adjacency_eigenvalue({k})")).unwrap();
                poly.push(0.0);
                (1..poly.len()).rev().for_each(|i| poly[i] -= root * poly[i - 1]);
            }
            for (k, x) in poly.iter().enumerate() {
                let got = num(&format!("characteristic_coefficient({k})")).unwrap();
                assert!((got - x).abs() < 1e-6 && got.fract() == 0.0, "coefficient {k} of {edges:?}: {got}, {x}");
            }
            let trace: f64 = (1..=n).map(|k| num(&format!("laplacian_eigenvalue({k})")).unwrap()).sum();
            assert!((trace - 2.0 * edges.len() as f64).abs() < 1e-9);
        }
    }

    /// Shortcuts for dense graphs against the plain folds.
    #[test]
    fn dense_graphs_match_the_plain_fold() {
        let mut rng = Rng::new(3);
        for round in 0..6 {
            let g = random(12, 0.4 + 0.1 * round as f64, &mut rng);
            let plain = smallest(Matching(Unmatched::Independent), &g);
            assert_eq!(value(&g, "edge_domination_number"), plain);
            let two = [Label { cost: 0, needs: 2, gives: 0 }, Label { cost: 1, needs: 0, gives: 1 }];
            assert_eq!(value(&g, "k_domination_number(2)"), smallest(Supply(&two), &g));
            let least = (2..6).find(|&k| !flows(&g, k).unwrap().is_zero());
            assert_eq!(value(&g, "flow_number"), least.map_or(Value::Undefined, |k| Value::Num(f64::from(k))));
        }
    }
}
