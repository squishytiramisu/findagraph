//! Which values of nine graph parameters can occur together, for any choice of the parameters.
//!
//! For 94 of the 511 choices there is an exact rule: a condition on the values that holds exactly
//! when some graph has them. The rules are read from the statements that Lean has proved, so there
//! is one copy of them. For every choice, a table of all graphs with up to 10 vertices settles the
//! small cases. `docs/parameter-combinations.md` describes the results.

use crate::formula::CmpOp;
use crate::theory::{compare_property, refute_with, requirement, Effort};
use std::sync::OnceLock;

/// One of the nine parameters.
#[derive(Clone, Copy, Debug)]
pub struct Parameter {
    pub symbol: char,
    /// Name of the registered property, or `n`.
    pub property: &'static str,
    pub label: &'static str,
}

const fn parameter(symbol: char, property: &'static str, label: &'static str) -> Parameter {
    Parameter { symbol, property, label }
}

/// The parameters, in the order that rules and tables use.
pub const PARAMETERS: [Parameter; 9] = [
    parameter('n', "n", "vertices"),
    parameter('c', "num_components", "components"),
    parameter('δ', "min_degree", "minimum degree"),
    parameter('Δ', "max_degree", "maximum degree"),
    parameter('ω', "clique_number", "clique number"),
    parameter('χ', "chromatic_number", "chromatic number"),
    parameter('α', "independence_number", "independence number"),
    parameter('γ', "domination_number", "domination number"),
    parameter('ν', "max_matching_size", "matching number"),
];

/// Largest value that [`decide`] accepts, so that products cannot overflow.
pub const MAX_VALUE: u64 = 1_000_000_000;

/// Largest number of vertices in the table of all graphs.
pub const TABLE_ORDER: u64 = 10;

/// A set of parameters: bit `i` stands for `PARAMETERS[i]`.
pub type ParameterSet = u16;

/// Values for some of the parameters.
pub type Values = [Option<u64>; 9];

/// The symbols of a set, as in `n, ω`.
pub fn symbols(set: ParameterSet) -> String {
    let names: Vec<_> = members(set).map(|i| PARAMETERS[i].symbol.to_string()).collect();
    names.join(", ")
}

fn members(set: ParameterSet) -> impl Iterator<Item = usize> {
    (0..PARAMETERS.len()).filter(move |i| set >> i & 1 == 1)
}

/// The set of parameters that have a value.
pub fn chosen(values: &Values) -> ParameterSet {
    (0..9).filter(|&i| values[i].is_some()).fold(0, |set, i| set | 1 << i)
}

/// The parameter with this symbol or property name.
pub fn parameter_index(name: &str) -> Option<usize> {
    PARAMETERS.iter().position(|p| p.property == name || name.chars().eq([p.symbol]))
}

// ---------------------------------------------------------------------------------------------
// Rules
// ---------------------------------------------------------------------------------------------

/// An exact rule: some graph has the given values if and only if the condition holds.
#[derive(Debug)]
pub struct Rule {
    /// Name of the theorem in `lean/mathlib/Impossible/Joint`.
    pub theorem: &'static str,
    pub set: ParameterSet,
    /// The condition, as Lean states it.
    pub text: String,
    condition: Condition,
}

impl Rule {
    /// Whether some graph has these values. Every parameter of the rule must have one.
    pub fn allows(&self, values: &Values) -> bool {
        self.condition.holds(&|i| values[i].expect("a value for every parameter of the rule") as i128)
    }

    /// The parts of the condition that these values break.
    pub fn broken(&self, values: &Values) -> Vec<String> {
        let value = |i: usize| values[i].expect("a value for every parameter of the rule") as i128;
        let mut parts = Vec::new();
        self.condition.conjuncts(&mut parts);
        parts.into_iter().filter(|p| !p.holds(&value)).map(|p| p.to_string()).collect()
    }
}

const LEAN_SOURCES: [&str; 3] = [
    include_str!("../lean/mathlib/Impossible/Joint/Singles.lean"),
    include_str!("../lean/mathlib/Impossible/Joint/Pairs.lean"),
    include_str!("../lean/mathlib/Impossible/Joint/Triples.lean"),
];

/// All rules, by number of parameters.
pub fn rules() -> &'static [Rule] {
    static RULES: OnceLock<Vec<Rule>> = OnceLock::new();
    RULES.get_or_init(|| LEAN_SOURCES.iter().flat_map(|source| read_rules(source)).collect())
}

/// Reads `theorem NAME : (∃ G : FinGraph, G.x = x ∧ …) ↔ CONDITION := by`.
fn read_rules(source: &'static str) -> impl Iterator<Item = Rule> {
    source.split("\ntheorem ").skip(1).map(|text| {
        let (statement, _) = text.split_once(":= by").expect("a proof");
        let (theorem, statement) = statement.split_once(" : ").expect("a statement");
        let (graph, condition) = statement.split_once(") ↔").expect("an equivalence");
        let set = (0..9)
            .filter(|&i| graph.contains(&format!("G.{0} = {0}", PARAMETERS[i].symbol)))
            .fold(0, |set, i| set | 1 << i);
        let text = condition.split_whitespace().collect::<Vec<_>>().join(" ");
        let condition = Reader::read(&text);
        Rule { theorem, set, text, condition }
    })
}

#[derive(Debug)]
enum Number {
    Constant(i128),
    Parameter(usize),
    Sum(Box<Number>, Box<Number>),
    /// Subtraction of natural numbers, which stops at 0.
    Difference(Box<Number>, Box<Number>),
    Product(Box<Number>, Box<Number>),
}

#[derive(Debug)]
enum Condition {
    Compare(&'static str, Number, Number),
    And(Box<Condition>, Box<Condition>),
    Or(Box<Condition>, Box<Condition>),
    Implies(Box<Condition>, Box<Condition>),
    Iff(Box<Condition>, Box<Condition>),
}

impl Number {
    fn value(&self, of: &dyn Fn(usize) -> i128) -> i128 {
        match self {
            Number::Constant(k) => *k,
            Number::Parameter(i) => of(*i),
            Number::Sum(a, b) => a.value(of) + b.value(of),
            Number::Difference(a, b) => (a.value(of) - b.value(of)).max(0),
            Number::Product(a, b) => a.value(of) * b.value(of),
        }
    }
}

impl std::fmt::Display for Number {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let factor = |x: &Number| match x {
            Number::Sum(..) | Number::Difference(..) => format!("({x})"),
            _ => x.to_string(),
        };
        match self {
            Number::Constant(k) => write!(f, "{k}"),
            Number::Parameter(i) => write!(f, "{}", PARAMETERS[*i].symbol),
            Number::Sum(a, b) => write!(f, "{a} + {b}"),
            Number::Difference(a, b) => write!(f, "{a} - {}", factor(b)),
            Number::Product(a, b) => write!(f, "{} * {}", factor(a), factor(b)),
        }
    }
}

impl Condition {
    fn holds(&self, of: &dyn Fn(usize) -> i128) -> bool {
        match self {
            Condition::Compare(op, a, b) => {
                let (a, b) = (a.value(of), b.value(of));
                match *op {
                    "≤" => a <= b,
                    "<" => a < b,
                    "=" => a == b,
                    _ => a != b,
                }
            }
            Condition::And(a, b) => a.holds(of) && b.holds(of),
            Condition::Or(a, b) => a.holds(of) || b.holds(of),
            Condition::Implies(a, b) => !a.holds(of) || b.holds(of),
            Condition::Iff(a, b) => a.holds(of) == b.holds(of),
        }
    }

    fn conjuncts<'a>(&'a self, out: &mut Vec<&'a Condition>) {
        match self {
            Condition::And(a, b) => {
                a.conjuncts(out);
                b.conjuncts(out);
            }
            _ => out.push(self),
        }
    }
}

impl std::fmt::Display for Condition {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Condition::Compare(op, a, b) => write!(f, "{a} {op} {b}"),
            Condition::And(a, b) => write!(f, "{a} ∧ {b}"),
            Condition::Or(a, b) => write!(f, "{a} ∨ {b}"),
            Condition::Implies(a, b) => write!(f, "{a} → {b}"),
            Condition::Iff(a, b) => write!(f, "{a} ↔ {b}"),
        }
    }
}

/// Reads conditions with Lean's precedence: `*`, then `+` and `-`, comparisons, `∧`, `∨`, `→`, `↔`.
/// The rules are part of the program, so a mistake in one stops it.
struct Reader {
    tokens: Vec<char>,
    next: usize,
}

impl Reader {
    fn read(text: &str) -> Condition {
        let mut reader = Reader { tokens: text.chars().filter(|c| !c.is_whitespace()).collect(), next: 0 };
        let condition = reader.iff();
        assert_eq!(reader.next, reader.tokens.len(), "unread text in the rule {text}");
        condition
    }

    fn peek(&self) -> Option<char> {
        self.tokens.get(self.next).copied()
    }

    fn accept(&mut self, c: char) -> bool {
        let found = self.peek() == Some(c);
        self.next += usize::from(found);
        found
    }

    fn iff(&mut self) -> Condition {
        let left = self.implies();
        if self.accept('↔') { Condition::Iff(Box::new(left), Box::new(self.implies())) } else { left }
    }

    fn implies(&mut self) -> Condition {
        let left = self.or();
        if self.accept('→') { Condition::Implies(Box::new(left), Box::new(self.implies())) } else { left }
    }

    fn or(&mut self) -> Condition {
        let left = self.and();
        if self.accept('∨') { Condition::Or(Box::new(left), Box::new(self.or())) } else { left }
    }

    fn and(&mut self) -> Condition {
        let left = self.atom();
        if self.accept('∧') { Condition::And(Box::new(left), Box::new(self.and())) } else { left }
    }

    /// A comparison, or a condition in parentheses.
    fn atom(&mut self) -> Condition {
        if self.peek() == Some('(') && self.parenthesis_holds_condition() {
            self.next += 1;
            let inside = self.iff();
            assert!(self.accept(')'), "missing )");
            return inside;
        }
        let left = self.sum();
        let op = ["≤", "<", "=", "≠"].into_iter().find(|op| self.accept(op.chars().next().unwrap()));
        Condition::Compare(op.expect("a comparison"), left, self.sum())
    }

    fn parenthesis_holds_condition(&self) -> bool {
        let mut depth = 0;
        for &c in &self.tokens[self.next..] {
            match c {
                '(' => depth += 1,
                ')' => depth -= 1,
                '≤' | '<' | '=' | '≠' => return true,
                _ => {}
            }
            if depth == 0 {
                break;
            }
        }
        false
    }

    fn sum(&mut self) -> Number {
        let mut total = self.product();
        loop {
            if self.accept('+') {
                total = Number::Sum(Box::new(total), Box::new(self.product()));
            } else if self.accept('-') {
                total = Number::Difference(Box::new(total), Box::new(self.product()));
            } else {
                return total;
            }
        }
    }

    fn product(&mut self) -> Number {
        let mut total = self.number();
        while self.accept('*') {
            total = Number::Product(Box::new(total), Box::new(self.number()));
        }
        total
    }

    fn number(&mut self) -> Number {
        if self.accept('(') {
            let inside = self.sum();
            assert!(self.accept(')'), "missing )");
            return inside;
        }
        let c = self.peek().expect("a number");
        self.next += 1;
        if let Some(i) = PARAMETERS.iter().position(|p| p.symbol == c) {
            return Number::Parameter(i);
        }
        let mut value = i128::from(c.to_digit(10).expect("a digit"));
        while let Some(d) = self.peek().and_then(|c| c.to_digit(10)) {
            value = 10 * value + i128::from(d);
            self.next += 1;
        }
        Number::Constant(value)
    }
}

// ---------------------------------------------------------------------------------------------
// What is known about each set of parameters
// ---------------------------------------------------------------------------------------------

/// A set of parameters whose exact rule would settle an open problem.
#[derive(Debug)]
pub struct OpenProblem {
    pub symbols: &'static str,
    /// What an exact rule would settle.
    pub reason: &'static str,
}

impl OpenProblem {
    pub fn set(&self) -> ParameterSet {
        self.symbols.chars().filter_map(|c| parameter_index(&c.to_string())).fold(0, |set, i| set | 1 << i)
    }
}

pub const OPEN_PROBLEMS: [OpenProblem; 5] = [
    OpenProblem {
        symbols: "nωα",
        reason: "it would give every Ramsey number, and R(5, 5) is only known to be between 43 and 46",
    },
    OpenProblem {
        symbols: "Δωα",
        reason: "the largest Δ for given ω and α is R(ω, α + 1) - 1, so it would give every Ramsey number",
    },
    OpenProblem {
        symbols: "Δωχ",
        reason: "it would settle the conjecture of Borodin and Kostochka, whose proofs need a large Δ",
    },
    OpenProblem {
        symbols: "nωχ",
        reason: "it would give the order of the smallest triangle-free graph with chromatic number 6, \
                 which is only known to be between 32 and 40",
    },
    OpenProblem {
        symbols: "nδγ",
        reason: "it would give the best bound on γ for minimum degree 4, and it is not known whether 4n/11 is best",
    },
];

/// How much is known about the values that a set of parameters can have together.
#[derive(Clone, Copy, Debug)]
pub enum Status {
    /// There is an exact rule.
    Exact(&'static Rule),
    /// An exact rule would settle an open problem.
    Blocked(&'static OpenProblem),
    /// No exact rule has been proved here, and no obstacle is recorded.
    Unknown,
}

pub fn status(set: ParameterSet) -> Status {
    if let Some(rule) = rules().iter().find(|r| r.set == set) {
        return Status::Exact(rule);
    }
    match OPEN_PROBLEMS.iter().find(|p| p.set() & !set == 0) {
        Some(problem) => Status::Blocked(problem),
        None => Status::Unknown,
    }
}

// ---------------------------------------------------------------------------------------------
// All graphs with up to 10 vertices
// ---------------------------------------------------------------------------------------------

/// The parameters of a graph, and the graph as graph6.
#[derive(Debug)]
pub struct TableRow {
    pub values: [u8; 9],
    pub graph6: &'static str,
}

/// Every combination of the nine values that a graph with up to 10 vertices has, each with a graph.
pub fn table() -> &'static [TableRow] {
    static TABLE: OnceLock<Vec<TableRow>> = OnceLock::new();
    TABLE.get_or_init(|| {
        include_str!("joint_table.txt")
            .lines()
            .map(|line| {
                let mut fields = line.split(' ');
                let values = std::array::from_fn(|_| fields.next().and_then(|x| x.parse().ok()).expect("a value"));
                TableRow { values, graph6: fields.next().expect("a graph") }
            })
            .collect()
    })
}

// ---------------------------------------------------------------------------------------------
// Decisions
// ---------------------------------------------------------------------------------------------

/// Whether some graph has given values.
#[derive(Clone, Debug)]
pub enum Decision {
    /// No graph has them, by a rule for some of the parameters. The rules are the smallest ones.
    Impossible(Vec<&'static Rule>),
    /// No graph has them, because no graph with this number of vertices does.
    NotInTable,
    /// No graph has them, by the theorems of the solver, which also use the other properties.
    Refuted(String),
    /// Some graph has them, by the rule for these parameters, with an example if a small one exists.
    Possible(&'static Rule, Option<&'static str>),
    /// This graph has them.
    Example(&'static str),
    /// Not decided here.
    Open(Status),
}

/// Decide whether some graph has these values. Values above [`MAX_VALUE`] are refused.
pub fn decide(values: &Values) -> Result<Decision, String> {
    if let Some(i) = (0..9).find(|&i| values[i].is_some_and(|x| x > MAX_VALUE)) {
        return Err(format!("{} is above {MAX_VALUE}", PARAMETERS[i].symbol));
    }
    let set = chosen(values);
    if set == 0 {
        return Err("no parameter has a value".to_string());
    }
    let broken: Vec<_> = rules().iter().filter(|r| r.set & !set == 0 && !r.allows(values)).collect();
    if !broken.is_empty() {
        let smallest = |r: &&&Rule| !broken.iter().any(|s| s.set != r.set && s.set & !r.set == 0);
        return Ok(Decision::Impossible(broken.iter().filter(smallest).copied().collect()));
    }
    let matches = |row: &&TableRow| (0..9).all(|i| values[i].is_none_or(|x| x == u64::from(row.values[i])));
    let example = table().iter().find(matches).map(|row| row.graph6);
    Ok(match (status(set), example) {
        (Status::Exact(rule), example) => Decision::Possible(rule, example),
        (_, Some(graph6)) => Decision::Example(graph6),
        (_, None) if values[0].is_some_and(|n| n <= TABLE_ORDER) => Decision::NotInTable,
        (status, None) => match refuted(values) {
            Some(reason) => Decision::Refuted(reason),
            None => Decision::Open(status),
        },
    })
}

/// Why the solver's theorems exclude the values. They need the number of vertices.
fn refuted(values: &Values) -> Option<String> {
    let order = values[0]? as usize;
    let query: Vec<_> = (1..PARAMETERS.len())
        .filter_map(|i| Some(requirement(compare_property(PARAMETERS[i].property, CmpOp::Eq, values[i]? as f64))))
        .collect();
    refute_with(order, &query, Effort::Quick).map(|r| r.reason)
}

/// Reads `clique_number=3, max_matching_size=1`. Symbols work as names too.
pub fn parse_values(text: &str) -> Result<Values, String> {
    let mut values = [None; 9];
    for part in text.split([',', ' ']).filter(|p| !p.is_empty()) {
        let (name, value) = part.split_once('=').ok_or(format!("expected name=value, got {part}"))?;
        let i = parameter_index(name).ok_or_else(|| {
            let names: Vec<_> = PARAMETERS.iter().map(|p| p.property).collect();
            format!("{name} is not one of {}", names.join(", "))
        })?;
        let value = value.parse().map_err(|_| format!("{value} is not a whole number"))?;
        if values[i].replace(value).is_some() {
            return Err(format!("{name} is given twice"));
        }
    }
    Ok(values)
}

/// What is known about a set of parameters, in one sentence.
pub fn describe(set: ParameterSet) -> String {
    let names = symbols(set);
    match status(set) {
        Status::Exact(rule) => {
            format!("Exact rule for {names}, proved in Lean (Impossible.{}): {}.", rule.theorem, rule.text)
        }
        Status::Blocked(p) if p.set() == set => format!("No exact rule for {names} is known: {}.", p.reason),
        Status::Blocked(p) => format!(
            "No exact rule for {names} is known. It would include one for {}: {}.",
            symbols(p.set()),
            p.reason
        ),
        Status::Unknown => format!("No exact rule for {names} has been proved here, and no obstacle is recorded."),
    }
}

/// The decision in words, one sentence per line.
pub fn explain(values: &Values) -> Result<String, String> {
    let set = chosen(values);
    Ok(match decide(values)? {
        Decision::Impossible(rules) => {
            let reasons = rules.iter().map(|r| {
                let broken = r.broken(values).join(" and ");
                format!("\nEvery graph has {broken} (Lean: Impossible.{}).", r.theorem)
            });
            format!("Impossible: no graph has these values.{}", reasons.collect::<String>())
        }
        Decision::NotInTable => format!(
            "Impossible: no graph has these values.\nAll graphs with up to {TABLE_ORDER} vertices were computed. \
             This has no Lean proof."
        ),
        Decision::Refuted(reason) => format!("Impossible: no graph has these values.\n{reason}"),
        Decision::Possible(_, example) => {
            let example = example.map_or(String::new(), |g| format!("\nExample: {g}"));
            format!("Possible: some graph has these values.\n{}{example}", describe(set))
        }
        Decision::Example(g) => format!("Possible: some graph has these values.\nExample: {g}"),
        Decision::Open(_) => format!(
            "Not decided: no rule excludes these values, and no graph with up to {TABLE_ORDER} vertices has them.\n{}",
            describe(set)
        ),
    })
}
