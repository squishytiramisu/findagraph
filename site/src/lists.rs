//! The lists of results in `README.md` and `results/README.md`.

use crate::catalog::{Catalog, Entry, Kind, Origin, Status};
use crate::problems::{self, Problems};
use crate::{read, SITE};
use std::path::Path;

const START: &str =
    "<!-- results:start, written by `cargo run --release -p findagraph-site -- lists` -->\n";
const END: &str = "<!-- results:end -->";

/// Text that Markdown shows as it is.
fn plain(text: &str) -> String {
    let mut out = String::new();
    for c in text.chars() {
        if matches!(
            c,
            '_' | '*' | '<' | '>' | '|' | '[' | ']' | '`' | '\\' | '~'
        ) {
            out.push('\\');
        }
        out.push(c);
    }
    out
}

fn link(entry: &Entry) -> String {
    format!("{SITE}{}", entry.address())
}

/// The status, with the part that Lean covers if it is not all.
fn status(entry: &Entry) -> String {
    let part = entry.status != Status::Lean && !entry.lean.is_empty();
    let known = entry.is_ours() && entry.origin == Origin::Known;
    format!(
        "{}{}{}",
        entry.status.label(),
        if part { ", partly in Lean" } else { "" },
        if known { ", known theorem" } else { "" }
    )
}

fn row(entry: &Entry) -> String {
    format!(
        "| [{}]({}) | {} | {} |\n",
        entry.id,
        link(entry),
        plain(&entry.title),
        status(entry)
    )
}

fn bullet(entry: &Entry) -> String {
    format!(
        "- **[{}]({})**<br>\n  {}. {}\n",
        plain(&entry.title),
        link(entry),
        plain(&entry.statement).trim_end_matches('.'),
        tail(entry)
    )
}

fn tail(entry: &Entry) -> String {
    let origin = match entry.origin {
        Origin::New | Origin::Follows => format!(" · {}", entry.origin.label()),
        _ => String::new(),
    };
    format!("*{}{origin}*", status(entry))
}

pub struct Counts {
    pub all: usize,
    pub ours: usize,
    pub ours_in_lean: usize,
    pub rules: usize,
    pub collected: usize,
}

pub fn counts(catalog: &Catalog) -> Counts {
    let ours = || catalog.entries.iter().filter(|e| e.is_ours());
    Counts {
        all: catalog.entries.len(),
        ours: ours().count(),
        ours_in_lean: ours().filter(|e| e.status == Status::Lean).count(),
        rules: catalog.of_kind(Kind::Rule).count(),
        collected: catalog.entries.iter().filter(|e| !e.is_ours()).count(),
    }
}

/// The part of `README.md` between the two marks.
fn front(catalog: &Catalog) -> String {
    let c = counts(catalog);
    let mut out = format!(
        "{} results were proved or computed in this project, {} of them in Lean. {} are exact rules, and \
         some are formal proofs of known theorems, which are marked as known. \
         **[Search all results]({SITE}results/)** by name, parameter or symbol, or read the \
         [complete list](results/README.md).\n\n### Highlights\n\n",
        c.ours, c.ours_in_lean, c.rules
    );
    for &i in &catalog.featured {
        out.push_str(&bullet(&catalog.entries[i]));
    }
    out.push_str("\n### More results\n\n| Result | Statement | Status |\n|---|---|---|\n");
    for (i, entry) in catalog.entries.iter().enumerate() {
        if entry.is_ours() && entry.kind != Kind::Rule && !catalog.featured.contains(&i) {
            out.push_str(&row(entry));
        }
    }
    out.push_str(&format!(
        "\n### Exact rules and known theorems\n\n\
         - **[{} exact rules](results/README.md#exact-rules)** say which values one, two or three graph \
         parameters can have together. Each is proved in Lean in both directions.\n\
         - **[{} known theorems](results/README.md#known-theorems)** say which parameter values no \
         graph has, each with its proof or its source. findagraph uses most of them to refuse \
         impossible queries.\n",
        c.rules, c.collected
    ));
    out
}

/// `README.md` with its list renewed.
fn readme(root: &Path, catalog: &Catalog) -> String {
    let text = read(root, "README.md");
    let (before, rest) = text
        .split_once(START)
        .expect("README.md has the mark for the start of the results");
    let (_, after) = rest
        .split_once(END)
        .expect("README.md has the mark for the end of the results");
    format!("{before}{START}\n{}\n{END}{after}", front(catalog))
}

/// `results/README.md`, all of it.
fn full(catalog: &Catalog) -> String {
    let c = counts(catalog);
    let mut out = format!(
        "# All results\n\n\
         <!-- Written by `cargo run --release -p findagraph-site -- lists`. Do not edit it by hand. -->\n\n\
         {} results: {} that were proved or computed in this project, and {} known theorems that it collects. Each has a \
         permanent number and a page with its full statement, its proof or evidence, and a citation. \
         [Search them]({SITE}results/).\n\n\
         | Status | Meaning |\n|---|---|\n",
        c.all, c.ours, c.collected
    );
    for status in Status::ALL {
        out.push_str(&format!("| {} | {} |\n", status.label(), status.meaning()));
    }
    let header = "| Result | Statement | Status |\n|---|---|---|\n";
    out.push_str(&format!("\n## Results of this project\n\n{header}"));
    for entry in catalog
        .entries
        .iter()
        .filter(|e| e.is_ours() && e.kind != Kind::Rule)
    {
        out.push_str(&row(entry));
    }
    out.push_str(
        "\n## Exact rules\n\nSome graph has the given values if and only if the condition holds. All \
         rules are proved in Lean, for graphs of every size. [Which combinations of parameters can a \
         graph have?](../docs/parameter-combinations.md) explains the symbols.\n\n\
         | Parameters | Condition |\n|---|---|\n",
    );
    for entry in catalog.of_kind(Kind::Rule) {
        let condition = entry
            .statement
            .split_once(" if and only if ")
            .expect("a rule")
            .1
            .trim_end_matches('.');
        let name = entry.title.trim_start_matches("Exact rule: ");
        out.push_str(&format!(
            "| [{name}]({}) | {} |\n",
            link(entry),
            plain(condition)
        ));
    }
    out.push_str(&format!(
        "\n## Known theorems\n\nThese are theorems of others, or short standard arguments, collected in \
         [Impossible graphs](../docs/impossible-graphs.md).\n\n{header}"
    ));
    for entry in catalog.entries.iter().filter(|e| !e.is_ours()) {
        out.push_str(&row(entry));
    }
    out.push_str(ADDING);
    out
}

const ADDING: &str = "
## Adding a result

| Kind of result | Where to write it |
|---|---|
| Parameter values that no graph has | A row in [docs/impossible-graphs.md](../docs/impossible-graphs.md). It gets the number of the row. |
| An exact rule for some of the nine parameters | The theorem in `lean/mathlib/Impossible/Joint`. The rule is read from its statement. |
| Anything else | An entry in [catalog.toml](catalog.toml), with the next unused number. |

Then run `cargo run --release -p findagraph-site -- lists`. It checks that every theorem, file and
parameter that the entry names exists, and writes this page and the list in the main README. The
site is written from the same data when `main` is deployed. Numbers are permanent: papers may cite
them.

| Field in `catalog.toml` | Content |
|---|---|
| `status` | `lean` if Lean proves the whole statement, `computed`, `paper` for a proof in words, `cited`, or `partial` for a search that proves nothing |
| `origin` | `new` if the literature was searched and no earlier statement was found, `follows` if it is a short consequence of known work, `known`, or `unsearched` |
| `evidence` | What supports the result, and what does not |
| `lean`, `docs`, `files` | Names of theorems, and paths from the root of the repository |
| `parameters` | Numbers from the [parameter catalog](../docs/graph-parameters.md) |
| `keywords` | Other words that somebody might search for |
";

/// The files with lists, and what they should contain.
pub fn write(root: &Path, catalog: &Catalog, problems: &Problems) -> Vec<(&'static str, String)> {
    vec![
        ("README.md", readme(root, catalog)),
        ("results/README.md", full(catalog)),
        (problems::LIST, problems::list(problems, catalog)),
    ]
}
