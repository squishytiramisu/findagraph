//! Keeps `docs/graph-parameters.md` parseable and in step with the property registry.

use findagraph::cat::structure::Kind;
use findagraph::cat::{self, listed_name};
use findagraph::props::registry::{all_properties, property_kind, PropertyKind};
use std::collections::HashSet;

const DOC: &str = include_str!("../docs/graph-parameters.md");

/// Cells of every data row in the pipe tables of `section` whose header starts with `header`.
fn rows<'a>(section: &'a str, header: &str) -> Vec<Vec<&'a str>> {
    let mut out = Vec::new();
    let mut in_table = false;
    for line in section.lines() {
        if line.starts_with(header) {
            in_table = true;
        } else if !line.starts_with('|') {
            in_table = false;
        } else if in_table && !line.starts_with("|---") {
            out.push(line.trim_matches('|').split('|').map(str::trim).collect());
        }
    }
    out
}

fn section(from: &str, to: Option<&str>) -> &'static str {
    let start = DOC.find(from).unwrap_or_else(|| panic!("missing '{from}'"));
    let rest = &DOC[start..];
    to.map_or(rest, |t| &rest[..rest.find(t).unwrap_or_else(|| panic!("missing '{t}'"))])
}

fn catalog() -> Vec<Vec<&'static str>> {
    rows(section("## Appendix A", Some("## Appendix B")), "| # |")
}

fn engine_names(row: &[&'static str]) -> Vec<&'static str> {
    if row[7] == "-" { Vec::new() } else { row[7].split(", ").collect() }
}

#[test]
fn rows_are_well_formed() {
    let refs = rows(section("## Appendix B", None), "| key |");
    let keys: HashSet<&str> = refs.iter().map(|r| r[0]).collect();
    assert_eq!(keys.len(), refs.len(), "duplicate reference key");

    let mut numbers: Vec<usize> =
        catalog().iter().map(|r| r[0].parse().unwrap_or_else(|_| panic!("number: {r:?}"))).collect();
    numbers.sort_unstable();
    assert!(numbers.iter().copied().eq(1..=numbers.len()), "numbers must be 1..=n, each used once");

    let mut ids = HashSet::new();
    let mut cited = HashSet::new();
    for row in catalog() {
        assert_eq!(row.len(), 9, "wrong column count: {row:?}");
        assert!(row.iter().all(|c| !c.is_empty()), "empty cell: {row:?}");
        let snake = |c: char| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_';
        assert!(row[1].chars().all(snake), "id is not snake_case: {}", row[1]);
        assert!(ids.insert(row[1]), "duplicate id: {}", row[1]);
        assert!(["bool", "int", "real", "seq", "poly"].contains(&row[4]), "value: {row:?}");
        assert!(["P", "GI", "NP-hard", "#P-hard", "?"].contains(&row[5]), "cost: {row:?}");
        assert!(["query", "-"].contains(&row[6]), "app: {row:?}");
        assert_eq!(row[6] == "query", row[7] != "-", "app and engine disagree: {row:?}");
        for key in row[8].split(", ") {
            assert!(keys.contains(key), "{} cites unknown reference '{key}'", row[1]);
            cited.insert(key);
        }
    }
    for key in keys {
        assert!(cited.contains(key), "reference '{key}' is never cited");
    }
}

/// The kind of graph that a row is about.
fn kind_of(row: &[&str]) -> Kind {
    let first = row[1].split('_').next().unwrap();
    [Kind::Directed, Kind::Weighted, Kind::Signed, Kind::Colored, Kind::Multi, Kind::Hyper, Kind::Temporal]
        .into_iter()
        .find(|k| k.name().replace('-', "") == first && row[0].parse::<usize>().unwrap() > 242)
        .unwrap_or(Kind::Simple)
}

#[test]
fn every_registered_property_is_listed_once_with_the_right_type() {
    let mut listed = HashSet::new();
    for row in catalog() {
        let kind = kind_of(&row);
        for name in engine_names(&row) {
            let boolean = if kind == Kind::Simple {
                property_kind(name).map(|k| k == PropertyKind::Boolean)
            } else {
                cat::find(kind, name).map(|p| p.boolean)
            };
            let boolean = boolean.unwrap_or_else(|| panic!("{} names unregistered property '{name}'", row[1]));
            // Sequences and polynomials are read through several properties, and a yes-or-no
            // question may accompany a number, but a class is never a number.
            assert!(boolean || row[4] != "bool", "type of '{name}'");
            assert!(listed.insert((kind, name.to_string())), "'{name}' is listed twice");
        }
    }
    for name in all_properties() {
        assert!(listed.contains(&(Kind::Simple, name.to_string())), "'{name}' is missing from docs/graph-parameters.md");
    }
    for p in cat::parameters().filter(|p| p.kind != Kind::Simple && p.name != "size") {
        assert!(listed.contains(&(p.kind, listed_name(p))), "'{}' is missing from docs/graph-parameters.md", p.name);
    }
}

#[test]
fn numbers_in_the_engine_match_the_catalog() {
    let rows = catalog();
    for p in cat::parameters().filter(|p| p.name != "size") {
        let row = rows.iter().find(|r| r[0] == p.number.to_string()).unwrap_or_else(|| panic!("no row {}", p.number));
        assert!(engine_names(row).contains(&listed_name(p).as_str()), "{} is not in row {}", p.name, p.number);
        assert_eq!(kind_of(row), p.kind, "kind of {}", p.name);
    }
}

#[test]
fn stated_totals_match_the_tables() {
    let all = catalog();
    let (richer, simple): (Vec<_>, Vec<_>) = all.iter().partition(|r| kind_of(r) != Kind::Simple);
    let computed = |rows: &[&Vec<&str>]| rows.iter().filter(|r| r[6] == "query").count();
    let totals = format!(
        "The catalog has {} parameters. The engine computes {} of them, and all of these work in \
         formulas, searches, the command line and the web app: {} of {} for simple graphs, through {} \
         registered names, and {} of {} for richer ones.",
        all.len(),
        computed(&simple) + computed(&richer),
        computed(&simple),
        simple.len(),
        all_properties().len(),
        computed(&richer),
        richer.len(),
    );
    assert!(DOC.contains(&totals), "section 4 should say: {totals}");
}
