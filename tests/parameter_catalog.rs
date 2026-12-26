//! Keeps `docs/graph-parameters.md` parseable and in step with the property registry.

use findagraph::registry::{all_properties, property_kind, PropertyKind};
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
        assert!(["query", "view", "-"].contains(&row[6]), "app: {row:?}");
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

#[test]
fn every_registered_property_is_listed_once_with_the_right_type() {
    let mut listed = HashSet::new();
    for row in catalog() {
        for name in engine_names(&row) {
            let kind = property_kind(name)
                .unwrap_or_else(|| panic!("{} names unregistered property '{name}'", row[1]));
            assert_eq!(kind == PropertyKind::Boolean, row[4] == "bool", "type of '{name}'");
            assert!(listed.insert(name), "'{name}' is listed twice");
        }
    }
    for name in all_properties() {
        assert!(listed.contains(name), "'{name}' is missing from docs/graph-parameters.md");
    }
}

#[test]
fn stated_totals_match_the_tables() {
    let all = catalog();
    let richer = rows(section("### A16", Some("## Appendix B")), "| # |").len();
    let computed = all.iter().filter(|r| !engine_names(r).is_empty()).count();
    let shown = all.iter().filter(|r| r[6] == "view").count();
    let totals = format!(
        "The catalog has {} parameters: {} for simple graphs and {richer} for richer ones. \
         The web app supports {} of them, all for simple graphs: {computed} can be searched for and \
         are shown for any graph, through {} registered names (a few names are the same parameter), \
         and {shown} more are only shown. The command line supports the same {computed}.",
        all.len(),
        all.len() - richer,
        computed + shown,
        all_properties().len(),
    );
    assert!(DOC.contains(&totals), "section 4 should say: {totals}");
}

#[test]
fn the_web_app_lists_every_registered_property() {
    let catalogs = concat!(
        include_str!("../web/props_structural.js"),
        include_str!("../web/props_spectral_chem.js"),
        include_str!("../web/props_hard.js"),
    )
    .replace('"', "'");
    let mut listed: Vec<&str> =
        catalogs.split("id: '").skip(1).map(|rest| &rest[..rest.find('\'').expect("closing quote")]).collect();
    let mut registered = all_properties();
    listed.sort_unstable();
    registered.sort_unstable();
    assert_eq!(listed, registered);
}
