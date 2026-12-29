//! The lists in the README files are up to date, and the pages lead where they say.

use findagraph::query;
use findagraph_search::Index;
use findagraph_site::catalog::{Catalog, Kind, Status};
use findagraph_site::problems::{Problems, State};
use findagraph_site::{lists, pages, SITE};
use std::collections::{BTreeMap, HashSet};
use std::path::Path;
use std::sync::OnceLock;

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap()
}

fn catalog() -> &'static Catalog {
    static CATALOG: OnceLock<Catalog> = OnceLock::new();
    CATALOG.get_or_init(|| Catalog::read(root()))
}

fn problems() -> &'static Problems {
    static PROBLEMS: OnceLock<Problems> = OnceLock::new();
    PROBLEMS.get_or_init(|| Problems::read(root(), catalog()))
}

fn site() -> &'static BTreeMap<String, String> {
    static PAGES: OnceLock<BTreeMap<String, String>> = OnceLock::new();
    PAGES.get_or_init(|| pages::write(root(), catalog(), problems(), "main"))
}

#[test]
fn lists_are_up_to_date() {
    for (file, expected) in lists::write(root(), catalog(), problems()) {
        assert!(
            findagraph_site::read(root(), file) == expected,
            "{file} is out of date. Run `cargo run --release -p findagraph-site -- lists`."
        );
    }
}

#[test]
fn every_kind_of_result_is_there() {
    let catalog = catalog();
    assert!(catalog.of_kind(Kind::Own).count() >= 22);
    assert!(catalog.of_kind(Kind::Row).count() >= 212);
    assert_eq!(catalog.of_kind(Kind::Rule).count(), 94);
    for theorem in catalog
        .entries
        .iter()
        .filter(|e| e.status == Status::Lean)
        .flat_map(|e| &e.lean)
    {
        let theorem = &catalog.theorems[*theorem];
        assert!(
            theorem.axioms_checked,
            "add {} to a list of `#check_axioms`",
            theorem.name
        );
    }
}

/// Every address in a page is one of the site, or of a file that the build copies.
#[test]
fn links_lead_somewhere() {
    let mut files: HashSet<String> = site().keys().cloned().collect();
    for name in [
        "index.html",
        "results/pages.css",
        "results/search.js",
        "results/search.wasm",
    ] {
        files.insert(name.to_string());
    }
    let ids = |page: &str| -> HashSet<String> {
        page.split(" id=\"")
            .skip(1)
            .map(|p| p.split('"').next().unwrap().to_string())
            .collect()
    };
    let anchors: BTreeMap<&String, HashSet<String>> =
        site().iter().map(|(f, page)| (f, ids(page))).collect();
    for (file, page) in site().iter().filter(|(f, _)| f.ends_with(".html")) {
        for part in page
            .split(" href=\"")
            .skip(1)
            .chain(page.split(" src=\"").skip(1))
        {
            let address = part.split('"').next().unwrap();
            let address = address
                .strip_prefix(SITE)
                .map_or(address.to_string(), |a| format!("/{a}"));
            if address.contains("://") {
                continue;
            }
            let (path, anchor) = address.split_once('#').unwrap_or((&address, ""));
            let mut folder: Vec<&str> = if path.starts_with('/') {
                Vec::new()
            } else {
                file.split('/').collect()
            };
            folder.pop();
            for step in path.trim_start_matches('/').split('/') {
                match step {
                    ".." => assert!(folder.pop().is_some(), "{file}: {address}"),
                    "" | "." => {}
                    step => folder.push(step),
                }
            }
            let mut target = folder.join("/");
            if path.is_empty() {
                target = file.clone();
            } else if path.ends_with('/') || target.is_empty() {
                target = format!("{target}/index.html")
                    .trim_start_matches('/')
                    .to_string();
            }
            assert!(
                files.contains(&target),
                "{file}: {address} leads to {target}"
            );
            if !anchor.is_empty() && target != "index.html" {
                assert!(
                    anchors[&target].contains(anchor),
                    "{file}: {address} has no such place"
                );
            }
        }
    }
}

#[test]
fn the_search_finds_what_people_type() {
    let text = &site()["results/index.tsv"];
    let index = Index::new(text);
    let lines: Vec<&str> = text.lines().collect();
    let found = |query: &str| -> Vec<&str> {
        index
            .search(query)
            .into_iter()
            .take(10)
            .map(|line| lines[line as usize])
            .collect()
    };
    for (query, address) in [
        ("berge fulkerson", "t1/"),
        ("fulkerson petersen", "t1/"),
        ("fan raspaud girth", "t2/"),
        ("roman domination induced matching", "i205/"),
        ("duchet meyniel", "t16/"),
        ("four color theorem", "i118/"),
        ("erdos gallai", "i3/"),
        ("konig", "i87/"),
        ("ramsey", "i67/"),
        ("graceful tree", "problems/#p100"),
        ("mantel", "i63/"),
        ("moore bound", "i38/"),
        ("petersn graph", "t12/"),
        ("connDomNum_add_two_le_romanNum_add", "i205/"),
    ] {
        assert!(
            found(query).iter().any(|line| line.contains(address)),
            "{query}: {:#?}",
            found(query)
        );
    }
    assert!(found("I205")[0].contains("i205/"));
    assert!(index.search("is:new").len() >= 4);
}

#[test]
fn exactly_the_solved_problems_are_green() {
    let page = &site()["problems/index.html"];
    for state in State::ALL {
        let shown = page
            .matches(&format!("<details class=\"problem {}\">", state.tag()))
            .count();
        assert_eq!(shown, problems().count(state), "{state:?}");
    }
    let green: Vec<&str> = include_str!("../static/pages.css")
        .lines()
        .filter(|l| l.starts_with(".problem") && l.contains("--pass"))
        .collect();
    assert!(!green.is_empty() && green.iter().all(|l| l.starts_with(".problem.solved")));
}

#[test]
fn the_workbench_can_read_every_query() {
    let queries: Vec<&String> = catalog()
        .entries
        .iter()
        .filter_map(|e| e.query.as_ref())
        .collect();
    assert!(
        queries.len() > 150,
        "{} results have a query",
        queries.len()
    );
    for query in queries {
        query::parse(query).unwrap_or_else(|e| panic!("{query}: {e}"));
    }
}
