//! Collects every result from the documents and the Lean files.

use crate::lean::{is_name, Theorem};
use findagraph::query::formula::parse_formula;
use findagraph::proof::joint::{self, Rule, Values, PARAMETERS};
use findagraph::proof::theory::{refute, requirement};
use findagraph::proof::theory_data::ROWS;
use serde::Deserialize;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::Path;

/// How a result is supported.
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[serde(rename_all = "lowercase")]
pub enum Status {
    Lean,
    Computed,
    Paper,
    Cited,
    Partial,
}

impl Status {
    pub const ALL: [Status; 5] = [
        Status::Lean,
        Status::Computed,
        Status::Paper,
        Status::Cited,
        Status::Partial,
    ];

    pub fn tag(self) -> &'static str {
        match self {
            Status::Lean => "lean",
            Status::Computed => "computed",
            Status::Paper => "paper",
            Status::Cited => "cited",
            Status::Partial => "partial",
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Status::Lean => "Proved in Lean",
            Status::Computed => "Checked by computer",
            Status::Paper => "Proved on paper",
            Status::Cited => "Theorem from the literature",
            Status::Partial => "Partial search",
        }
    }

    pub fn meaning(self) -> &'static str {
        match self {
            Status::Lean => "The whole statement has a proof that Lean 4 checks on every change of the repository.",
            Status::Computed => "A program settled a finite number of cases. The result page says which cases, and how many programs agree.",
            Status::Paper => "A proof in words is given here. Lean has not checked it.",
            Status::Cited => "The statement was read in the source that is linked. The proof is not repeated here.",
            Status::Partial => "A search that did not cover all cases. It proves nothing about the cases it did not reach.",
        }
    }
}

/// What is known about whether somebody stated the result before.
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum Origin {
    New,
    Follows,
    Known,
    Unsearched,
}

impl Origin {
    pub fn tag(self) -> &'static str {
        match self {
            Origin::New => "new",
            Origin::Follows => "follows",
            Origin::Known => "known",
            Origin::Unsearched => "unsearched",
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Origin::New => "No earlier statement found",
            Origin::Follows => "Follows from known work",
            Origin::Known => "Known",
            Origin::Unsearched => "Literature not searched",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// An entry of `results/catalog.toml`.
    Own,
    /// A row of `docs/impossible-graphs.md`.
    Row,
    /// An exact rule for some of the nine parameters.
    Rule,
}

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Source {
    pub text: String,
    pub url: Option<String>,
    /// Where the statement was read, if not at `url`.
    #[serde(default)]
    pub read_at: Vec<String>,
}

pub struct Entry {
    pub id: String,
    pub kind: Kind,
    pub title: String,
    pub statement: String,
    pub about: String,
    /// The argument of a row.
    pub because: String,
    pub status: Status,
    pub origin: Origin,
    pub origin_note: String,
    /// What supports the result, one sentence or more each.
    pub evidence: Vec<String>,
    /// Positions in [`Catalog::theorems`].
    pub lean: Vec<usize>,
    pub docs: Vec<String>,
    pub files: Vec<String>,
    pub parameters: Vec<u32>,
    pub keywords: String,
    pub sources: Vec<Source>,
    /// A query that the solver refuses because of this result.
    pub query: Option<String>,
}

impl Entry {
    /// The last part of the address of its page.
    pub fn slug(&self) -> String {
        self.id.to_lowercase()
    }

    /// Whether this project proved or computed it, rather than collected it.
    pub fn is_ours(&self) -> bool {
        self.kind != Kind::Row || self.id[1..].parse::<u32>().is_ok_and(|n| n >= 200)
    }

    pub fn address(&self) -> String {
        format!("results/{}/", self.slug())
    }
}

pub struct Parameter {
    pub id: String,
    pub name: String,
    pub definition: String,
    pub cost: String,
    pub engine: String,
}

pub struct Catalog {
    pub entries: Vec<Entry>,
    /// Positions of the best results, best first.
    pub featured: Vec<usize>,
    pub parameters: BTreeMap<u32, Parameter>,
    pub theorems: Vec<Theorem>,
}

// The format of `results/catalog.toml`.

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct File {
    featured: Vec<String>,
    result: Vec<OwnResult>,
    rows: HashMap<String, RowText>,
    lean_part: HashMap<String, String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OwnResult {
    id: String,
    title: String,
    statement: String,
    #[serde(default)]
    about: String,
    status: Status,
    origin: Origin,
    #[serde(default)]
    origin_note: String,
    evidence: String,
    #[serde(default)]
    lean: Vec<String>,
    docs: Vec<String>,
    #[serde(default)]
    files: Vec<String>,
    parameters: Vec<u32>,
    keywords: String,
    #[serde(default)]
    sources: Vec<Source>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RowText {
    title: String,
    statement: String,
    #[serde(default)]
    about: String,
    origin: Origin,
    #[serde(default)]
    origin_note: String,
    docs: Vec<String>,
}

const IMPOSSIBLE: &str = "docs/impossible-graphs.md";
const COMBINATIONS: &str = "docs/parameter-combinations.md";

impl Catalog {
    /// Reads everything, and panics with an explanation if something does not fit together.
    pub fn read(root: &Path) -> Catalog {
        let file: File = toml::from_str(&crate::read(root, "results/catalog.toml"))
            .unwrap_or_else(|e| panic!("results/catalog.toml: {e}"));
        let theorems = crate::lean::read(root);
        let parameters = read_parameters(&crate::read(root, "docs/graph-parameters.md"));

        let mut entries: Vec<Entry> = file
            .result
            .into_iter()
            .map(|r| own_entry(r, &theorems))
            .collect();
        entries.extend(row_entries(
            &crate::read(root, IMPOSSIBLE),
            file.rows,
            file.lean_part,
            &theorems,
        ));
        entries.extend(
            joint::rules()
                .iter()
                .map(|r| rule_entry(r, &parameters, &theorems)),
        );

        let mut seen = HashSet::new();
        for entry in &entries {
            assert!(seen.insert(entry.slug()), "{} is used twice", entry.id);
            for path in entry.docs.iter().chain(&entry.files) {
                assert!(
                    root.join(path).is_file(),
                    "{}: there is no file {path}",
                    entry.id
                );
            }
            for number in &entry.parameters {
                assert!(
                    parameters.contains_key(number),
                    "{}: there is no parameter {number}",
                    entry.id
                );
            }
            assert_eq!(
                entry.status == Status::Lean,
                !entry.lean.is_empty()
                    && !entry.evidence.iter().any(|e| e.starts_with("Lean proves ")),
                "{}: a result has a Lean theorem exactly if its status says so",
                entry.id
            );
        }
        let position = |id: &String| {
            entries
                .iter()
                .position(|e| e.id == *id)
                .unwrap_or_else(|| panic!("featured: there is no result {id}"))
        };
        let featured = file.featured.iter().map(position).collect();
        Catalog {
            featured,
            entries,
            parameters,
            theorems,
        }
    }

    pub fn of_kind(&self, kind: Kind) -> impl Iterator<Item = &Entry> {
        self.entries.iter().filter(move |e| e.kind == kind)
    }

    /// Results about a parameter.
    pub fn about(&self, parameter: u32) -> Vec<&Entry> {
        self.entries
            .iter()
            .filter(|e| e.parameters.contains(&parameter))
            .collect()
    }

    /// The results that share the most unusual parameters with this one.
    pub fn related(&self, entry: &Entry) -> Vec<&Entry> {
        let mut scored: Vec<(f64, &Entry)> = self
            .entries
            .iter()
            .filter(|e| e.id != entry.id)
            .map(|e| {
                let shared: f64 = e
                    .parameters
                    .iter()
                    .filter(|p| entry.parameters.contains(p))
                    .map(|&p| 1.0 / self.about(p).len() as f64)
                    .sum();
                // A result about many other things is less related.
                (shared / (e.parameters.len().max(1) as f64).sqrt(), e)
            })
            .filter(|(score, _)| *score > 0.0)
            .collect();
        scored.sort_by(|a, b| b.0.total_cmp(&a.0));
        scored.into_iter().take(5).map(|(_, e)| e).collect()
    }
}

fn find(theorems: &[Theorem], name: &str, id: &str) -> usize {
    let found: Vec<usize> = (0..theorems.len())
        .filter(|&i| is_name(&theorems[i].name, name))
        .collect();
    match found[..] {
        [one] => one,
        [] => panic!("{id}: there is no Lean theorem {name}"),
        _ => panic!("{id}: more than one Lean theorem is called {name}"),
    }
}

fn own_entry(r: OwnResult, theorems: &[Theorem]) -> Entry {
    Entry {
        lean: r
            .lean
            .iter()
            .map(|name| find(theorems, name, &r.id))
            .collect(),
        id: r.id,
        kind: Kind::Own,
        title: r.title,
        statement: r.statement,
        about: r.about,
        because: String::new(),
        status: r.status,
        origin: r.origin,
        origin_note: r.origin_note,
        evidence: vec![r.evidence],
        docs: r.docs,
        files: r.files,
        parameters: r.parameters,
        keywords: r.keywords,
        sources: r.sources,
        query: None,
    }
}

/// Cells of every row of the tables whose header starts with `header`.
fn table(text: &str, header: &str) -> Vec<Vec<String>> {
    let mut rows = Vec::new();
    let mut inside = false;
    for line in text.lines() {
        if line.starts_with(header) {
            inside = true;
        } else if !line.starts_with('|') {
            inside = false;
        } else if inside && !line.starts_with("|---") {
            let line = line.trim().trim_matches('|').replace("\\|", "\u{1}");
            rows.push(
                line.split('|')
                    .map(|c| c.trim().replace('\u{1}', "|"))
                    .collect(),
            );
        }
    }
    rows
}

fn read_parameters(text: &str) -> BTreeMap<u32, Parameter> {
    let rows = table(text, "| # | id | name | definition |");
    let read = |r: Vec<String>| {
        let number = r[0].parse().expect("the number of a parameter");
        let [_, id, name, definition, _, cost, _, engine, _] =
            <[String; 9]>::try_from(r).expect("nine columns");
        (
            number,
            Parameter {
                id,
                name,
                definition,
                cost,
                engine,
            },
        )
    };
    rows.into_iter().map(read).collect()
}

/// Statements are written to follow "No graph has", but not all of them read well after it.
fn impossible(statement: &str) -> String {
    let word = statement.split([' ', '-', ',']).next().expect("a word");
    let names = [
        "Laplacian",
        "Hamiltonian",
        "Hadwiger",
        "Wiener",
        "Randić",
        "Estrada",
        "Cheeger",
    ];
    let lower = !names.contains(&word)
        && word.chars().skip(1).all(char::is_lowercase)
        && word.is_ascii()
        && (word.len() > 1 || word == "A");
    let mut letters = statement.chars();
    let first = letters.next().expect("a letter");
    if lower {
        format!(
            "Impossible: {}{}",
            first.to_ascii_lowercase(),
            letters.as_str()
        )
    } else {
        format!("Impossible: {statement}")
    }
}

/// Links in angle brackets, or `-`.
fn links(cell: &str) -> Vec<String> {
    cell.split_whitespace()
        .filter(|l| *l != "-")
        .map(|l| l.trim_matches(['<', '>']).to_string())
        .collect()
}

fn row_entries(
    text: &str,
    mut texts: HashMap<String, RowText>,
    mut parts: HashMap<String, String>,
    theorems: &[Theorem],
) -> Vec<Entry> {
    let machine: HashMap<String, Vec<String>> = table(text, "| # | parameters |")
        .into_iter()
        .map(|r| (r[0].clone(), r))
        .collect();
    let references: HashMap<String, Vec<String>> = table(text, "| key | original |")
        .into_iter()
        .map(|r| (r[0].clone(), r))
        .collect();
    let mut entries = Vec::new();
    for row in table(text, "| # | No graph has") {
        let [number, statement, because, source] =
            <[String; 4]>::try_from(row).expect("four columns");
        let machine = &machine[&number];
        let id = format!("I{number}");
        let lean: Vec<usize> = machine[4]
            .split(", ")
            .filter(|n| *n != "-")
            .map(|name| find(theorems, name, &id))
            .collect();
        let part = parts.remove(&number);
        let status = match (&part, lean.is_empty(), source.as_str()) {
            (None, false, _) => Status::Lean,
            (_, _, "Proof given") => Status::Paper,
            _ => Status::Cited,
        };
        let mut evidence = Vec::new();
        match status {
            Status::Lean => evidence.push("The row is proved in Lean 4.".to_string()),
            Status::Paper => evidence.push("The argument above is the proof.".to_string()),
            _ => {}
        }
        evidence.extend(part);
        for mark in machine[3].split(", ") {
            match mark {
                "T8" => evidence.push("A formula for the row was tested on all 13,598 graphs with up to 8 vertices, and none is a counterexample. Some formulas test only a part of their row.".to_string()),
                "T7" => evidence.push("A separate computation on all 1,252 graphs with up to 7 vertices found no counterexample.".to_string()),
                _ => {}
            }
        }
        let sources = references.get(&source).map(|r| Source {
            text: r[1].clone(),
            url: links(&r[2]).into_iter().next(),
            read_at: links(&r[3]),
        });
        assert!(
            sources.is_some() || source == "Proof given",
            "{id}: there is no reference {source}"
        );
        let texts = texts.remove(&number);
        let query = ROWS
            .iter()
            .find(|r| r.number.to_string() == number)
            .and_then(|r| refused_query(r.counterexample));
        let own = texts.unwrap_or_else(|| RowText {
            title: impossible(&statement),
            statement: String::new(),
            about: String::new(),
            origin: Origin::Known,
            origin_note: String::new(),
            docs: Vec::new(),
        });
        let mut docs = own.docs;
        docs.push(IMPOSSIBLE.to_string());
        entries.push(Entry {
            id,
            kind: Kind::Row,
            title: own.title,
            statement: if own.statement.is_empty() {
                format!(
                    "No graph has: {statement}{}",
                    if statement.ends_with('.') { "" } else { "." }
                )
            } else {
                own.statement
            },
            about: own.about,
            because,
            status,
            origin: own.origin,
            origin_note: own.origin_note,
            evidence,
            lean,
            docs,
            files: Vec::new(),
            parameters: machine[1]
                .split(", ")
                .map(|p| p.parse().expect("the number of a parameter"))
                .collect(),
            keywords: if source == "Proof given" {
                String::new()
            } else {
                source
            },
            sources: sources.into_iter().collect(),
            query,
        });
    }
    assert!(
        texts.is_empty() && parts.is_empty(),
        "results/catalog.toml names rows that do not exist"
    );
    entries
}

/// The smallest usual order at which the solver refuses a graph with this property.
fn refused_query(formula: &str) -> Option<String> {
    let expr = parse_formula(formula).expect("a formula of the solver");
    (4..=40)
        .find(|&n| refute(n, &[requirement(expr.clone())]).is_some())
        .map(|n| format!("n={n}, {formula}"))
}

/// A list in words.
pub fn list(items: &[String]) -> String {
    match items {
        [] => String::new(),
        [one] => one.clone(),
        [first @ .., last] => format!("{} and {last}", first.join(", ")),
    }
}

fn rule_entry(rule: &Rule, parameters: &BTreeMap<u32, Parameter>, theorems: &[Theorem]) -> Entry {
    let members: Vec<usize> = (0..9).filter(|i| rule.set >> i & 1 == 1).collect();
    let names: Vec<String> = members
        .iter()
        .map(|&i| match PARAMETERS[i].label {
            "vertices" => "number of vertices".to_string(),
            "components" => "number of components".to_string(),
            label => label.to_string(),
        })
        .collect();
    let symbols: Vec<String> = members
        .iter()
        .map(|&i| PARAMETERS[i].symbol.to_string())
        .collect();
    let number_of = |i: usize| {
        let property = if PARAMETERS[i].property == "n" {
            "order"
        } else {
            PARAMETERS[i].property
        };
        *parameters
            .iter()
            .find(|(_, p)| p.id == property)
            .unwrap_or_else(|| panic!("{property} is not in the catalog"))
            .0
    };
    // Greek letters do not survive in every address, and δ and Δ would be the same in lower case.
    let ascii = |i: usize| match PARAMETERS[i].symbol {
        'δ' => "min-degree",
        'Δ' => "max-degree",
        'ω' => "clique",
        'χ' => "chromatic",
        'α' => "independence",
        'γ' => "domination",
        'ν' => "matching",
        'n' => "order",
        _ => "components",
    };
    let id = format!(
        "rule-{}",
        members
            .iter()
            .map(|&i| ascii(i))
            .collect::<Vec<_>>()
            .join("-")
    );
    let text = rule.text.replace(" * ", " · ").replace(" - ", " − ");
    Entry {
        title: format!("Exact rule: {}", list(&names)),
        statement: format!(
            "Some graph has the given {} ({}) if and only if {text}.",
            list(&names),
            symbols.join(", ")
        ),
        about: example(rule, &members),
        because: String::new(),
        status: Status::Lean,
        origin: Origin::Unsearched,
        origin_note:
            "No claim is made that the rule is new. Most of the single laws are well known."
                .to_string(),
        evidence: vec![
            "Both directions are proved in Lean 4 with Mathlib, for graphs of every size."
                .to_string(),
        ],
        lean: vec![find(theorems, &format!("Impossible.{}", rule.theorem), &id)],
        docs: vec![COMBINATIONS.to_string()],
        files: Vec::new(),
        parameters: members.iter().map(|&i| number_of(i)).collect(),
        keywords:
            "which values can occur together, feasible values, realizable, matrix of combinations"
                .to_string(),
        sources: Vec::new(),
        query: None,
        kind: Kind::Rule,
        id,
    }
}

/// Small values that the rule excludes although the rules for fewer parameters allow them.
fn example(rule: &Rule, members: &[usize]) -> String {
    let smaller: Vec<&Rule> = joint::rules()
        .iter()
        .filter(|r| r.set & rule.set == r.set && r.set != rule.set)
        .collect();
    let count = 7usize.pow(members.len() as u32);
    let mut best: Option<(u64, Vec<u64>)> = None;
    for code in 0..count {
        let mut rest = code;
        let mut values: Values = [None; 9];
        let mut numbers = Vec::new();
        for &i in members {
            numbers.push((rest % 7) as u64);
            values[i] = Some((rest % 7) as u64);
            rest /= 7;
        }
        let size = numbers.iter().sum();
        if !rule.allows(&values)
            && smaller.iter().all(|r| r.allows(&values))
            && best.as_ref().is_none_or(|(s, _)| size < *s)
        {
            best = Some((size, numbers));
        }
    }
    let Some((_, numbers)) = best else {
        return String::new();
    };
    let equations: Vec<String> = members
        .iter()
        .zip(numbers)
        .map(|(&i, v)| format!("{} = {v}", PARAMETERS[i].symbol))
        .collect();
    match members.len() {
        1 => format!("For example, no graph has {}.", equations[0]),
        2 => format!(
            "For example, no graph has {}, although each value occurs on its own.",
            list(&equations)
        ),
        _ => format!(
            "For example, no graph has {}, although every two of these values occur together.",
            list(&equations)
        ),
    }
}
