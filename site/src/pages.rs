//! Writes the site: the workbench from `web/`, and a page for each result, parameter and document.

use crate::catalog::{list, Catalog, Entry, Kind, Origin, Status};
use crate::lists::counts;
use crate::markdown::{self, escape, math};
use crate::problems::{self, Problems, State};
use crate::{read, AUTHOR, REPOSITORY, SITE};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

/// The documents that get a page: file, address, and the date for write-ups that can be cited.
const DOCUMENTS: [(&str, &str, Option<&str>); 13] = [
    (
        "research/snark-cluster/reduce/berge-fulkerson.md",
        "berge-fulkerson",
        Some("2026/12/29"),
    ),
    (
        "docs/domination-case-study.md",
        "domination-case-study",
        Some("2026/12/28"),
    ),
    (
        "docs/parameter-combinations.md",
        "parameter-combinations",
        Some("2026/12/28"),
    ),
    ("docs/impossible-graphs.md", "impossible-graphs", None),
    ("docs/graph-parameters.md", "graph-parameters", None),
    ("docs/cubic-multipoles.md", "cubic-multipoles", None),
    ("docs/categorical-engine.md", "categorical-engine", None),
    ("docs/performance.md", "performance", None),
    ("research/snark-cluster/README.md", "snark-cluster", None),
    (
        "research/snark-cluster/reduce/README.md",
        "reducible-configurations",
        None,
    ),
    (
        "research/snark-cluster/search/report.md",
        "snark-search",
        None,
    ),
    (problems::LINKS, "open-problem-links", None),
    ("research/counterexample-hunt.md", "counterexample-hunt", None),
];

/// Everything that can be found by the search.
struct Record {
    kind: &'static str,
    label: String,
    address: String,
    title: String,
    summary: String,
    badge: String,
    tags: String,
    keywords: String,
    text: String,
}

pub struct Site<'a> {
    root: &'a Path,
    catalog: &'a Catalog,
    problems: &'a Problems,
    /// The commit that links to source files point to, so that line numbers stay right.
    commit: String,
    files: BTreeMap<String, String>,
    records: Vec<Record>,
}

/// All pages, by their path in the site.
pub fn write(
    root: &Path,
    catalog: &Catalog,
    problems: &Problems,
    commit: &str,
) -> BTreeMap<String, String> {
    let mut site = Site {
        root,
        catalog,
        problems,
        commit: commit.to_string(),
        files: BTreeMap::new(),
        records: Vec::new(),
    };
    site.results();
    site.parameters();
    site.problems();
    site.documents();
    site.theorems();
    site.overview();
    site.data();
    site.files
}

/// Text cut at a word, for a description in search results.
fn cut(text: &str, limit: usize) -> String {
    if text.chars().count() <= limit {
        return text.to_string();
    }
    let short: String = text.chars().take(limit).collect();
    let end = short.rfind(' ').unwrap_or(short.len());
    format!("{}…", short[..end].trim_end_matches([',', ';', ':', '.']))
}

fn badge(entry: &Entry) -> String {
    let mut out = format!(
        "<span class=\"badge {}\">{}</span>",
        entry.status.tag(),
        entry.status.label()
    );
    if entry.status != Status::Lean && !entry.lean.is_empty() {
        out.push_str(" <span class=\"badge part\">Partly in Lean</span>");
    }
    if matches!(entry.origin, Origin::New) {
        write!(
            out,
            " <span class=\"badge new\">{}</span>",
            entry.origin.label()
        )
        .unwrap();
    }
    out
}

fn bibtex(entry: &Entry) -> String {
    format!(
        "@misc{{findagraph-{},\n  author       = {{{AUTHOR}}},\n  title        = {{{}}},\n  howpublished = {{findagraph, result {}}},\n  year         = {{2026}},\n  url          = {{{SITE}{}}}\n}}",
        entry.slug(), entry.title, entry.id, entry.address()
    )
}

/// A JSON value that can stand inside a script element.
fn script_json(value: &Value) -> String {
    value.to_string().replace('<', "\\u003c")
}

impl Site<'_> {
    fn source(&self, path: &str) -> String {
        format!("{REPOSITORY}/blob/{}/{path}", self.commit)
    }

    /// The page of a document, if it has one.
    fn document(path: &str) -> Option<String> {
        if path == problems::LIST {
            return Some("problems/".to_string());
        }
        DOCUMENTS
            .iter()
            .find(|(file, ..)| *file == path)
            .map(|(_, name, _)| format!("docs/{name}/"))
    }

    /// Puts a page into the frame that all pages share. `address` is its path in the site, and
    /// `nav` the part of the site it belongs to.
    fn page(
        &mut self,
        address: &str,
        nav: &str,
        title: &str,
        description: &str,
        head: &str,
        body: &str,
    ) {
        let base = "../".repeat(address.matches('/').count());
        let current = |name: &str| {
            if nav == name {
                " aria-current=\"page\""
            } else {
                ""
            }
        };
        let title = escape(&if title.contains("findagraph") {
            title.to_string()
        } else {
            format!("{title} | findagraph")
        });
        let description = escape(&cut(&description.replace('\n', " "), 300));
        let url = format!("{SITE}{address}");
        let html = format!(
            "<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n\
             <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n\
             <meta name=\"color-scheme\" content=\"light\">\n\
             <title>{title}</title>\n<meta name=\"description\" content=\"{description}\">\n\
             <link rel=\"canonical\" href=\"{url}\">\n\
             <meta property=\"og:type\" content=\"article\">\n<meta property=\"og:site_name\" content=\"findagraph\">\n\
             <meta property=\"og:title\" content=\"{title}\">\n<meta property=\"og:description\" content=\"{description}\">\n\
             <meta property=\"og:url\" content=\"{url}\">\n\
             <link rel=\"stylesheet\" href=\"{base}results/pages.css\">\n{head}</head>\n<body>\n\
             <a class=\"skip\" href=\"#content\">Skip to content</a>\n\
             <header class=\"top\"><a class=\"brand\" href=\"{base}\">findagraph</a>\n<nav aria-label=\"Site\">\
             <a href=\"{base}results/\"{}>Results</a> <a href=\"{base}problems/\"{}>Problems</a> <a href=\"{base}results/parameters/\"{}>Parameters</a> \
             <a href=\"{base}docs/\"{}>Documents</a> <a href=\"{base}results/lean/\"{}>Lean</a> \
             <a href=\"{base}\">Find a graph</a></nav></header>\n\
             <main id=\"content\">\n{body}</main>\n\
             <footer><p>By <a href=\"https://github.com/{AUTHOR}\">{AUTHOR}</a>. \
             <a href=\"{REPOSITORY}\">Source on GitHub</a>. Released under the \
             <a href=\"{REPOSITORY}/blob/main/LICENSE\">Apache License 2.0</a>.</p></footer>\n\
             </body>\n</html>\n",
            current("results"), current("problems"), current("parameters"), current("documents"), current("lean"),
        );
        assert!(
            self.files
                .insert(format!("{address}index.html"), html)
                .is_none(),
            "{address} is written twice"
        );
    }

    fn item(&self, entry: &Entry, base: &str) -> String {
        let summary = if entry.kind == Kind::Row && !entry.is_ours() {
            &entry.because
        } else {
            &entry.statement
        };
        format!(
            "<li><a href=\"{base}{}\"><span class=\"id\">{}</span> {}</a>\n<p>{}</p>\n<p>{}</p></li>\n",
            entry.address(), entry.id, math(&entry.title), math(&cut(summary, 260)), badge(entry)
        )
    }

    fn results(&mut self) {
        for entry in &self.catalog.entries {
            let mut body = format!(
                "<p class=\"path\"><a href=\"../\">Results</a> / {}</p>\n<article>\n<h1>{}</h1>\n<p class=\"badges\">{}</p>\n\
                 <p class=\"statement\">{}</p>\n",
                entry.id, math(&entry.title), badge(entry), math(&entry.statement)
            );
            if !entry.about.is_empty() {
                writeln!(body, "<p>{}</p>", self.with_links(&entry.about)).unwrap();
            }
            if !entry.because.is_empty() {
                writeln!(body, "<h2>Why</h2>\n<p>{}</p>", math(&entry.because)).unwrap();
            }

            writeln!(
                body,
                "<h2>Evidence</h2>\n<p>{}</p>",
                math(&entry.evidence.join(" "))
            )
            .unwrap();
            for &i in &entry.lean {
                let theorem = &self.catalog.theorems[i];
                writeln!(
                    body,
                    "<figure class=\"lean\"><figcaption><a href=\"{}#L{}\"><code>{}</code></a>{}</figcaption>\n<pre tabindex=\"0\"><code>{}</code></pre></figure>",
                    self.source(&theorem.file), theorem.line, escape(&theorem.name),
                    if theorem.axioms_checked { " <span>uses only the three standard axioms of Lean, which the build checks</span>" } else { "" },
                    escape(&theorem.statement)
                ).unwrap();
            }
            if !entry.sources.is_empty() {
                body.push_str("<h2>Source</h2>\n<ul>\n");
                for source in &entry.sources {
                    let text = math(&source.text);
                    let text = match &source.url {
                        Some(url) => format!("<a href=\"{}\">{text}</a>", escape(url)),
                        None => text,
                    };
                    let read = list(
                        &source
                            .read_at
                            .iter()
                            .map(|l| format!("<a href=\"{0}\">{0}</a>", escape(l)))
                            .collect::<Vec<_>>(),
                    );
                    let read = if read.is_empty()
                        || source
                            .read_at
                            .iter()
                            .all(|l| Some(l) == source.url.as_ref())
                    {
                        String::new()
                    } else {
                        format!(". The statement was read at {read}")
                    };
                    writeln!(body, "<li>{text}{read}.</li>").unwrap();
                }
                body.push_str("</ul>\n");
            }

            let known = match entry.origin {
                Origin::New if !entry.origin_note.is_empty() => math(&entry.origin_note),
                Origin::Known if entry.origin_note.is_empty() => String::new(),
                _ => format!("{}. {}", entry.origin.label(), math(&entry.origin_note)),
            };
            if !known.is_empty() {
                writeln!(body, "<h2>What was known</h2>\n<p>{}</p>", known.trim_end()).unwrap();
            }

            body.push_str("<h2>Read more</h2>\n<ul>\n");
            for path in &entry.docs {
                let title = document_title(self.root, path);
                let address = Self::document(path)
                    .map_or_else(|| self.source(path), |a| format!("../../{a}"));
                writeln!(body, "<li><a href=\"{address}\">{}</a></li>", math(&title)).unwrap();
            }
            for path in &entry.files {
                writeln!(
                    body,
                    "<li><a href=\"{}\"><code>{path}</code></a></li>",
                    self.source(path)
                )
                .unwrap();
            }
            body.push_str("</ul>\n");
            if let Some(query) = &entry.query {
                writeln!(
                    body,
                    "<p><a class=\"action\" href=\"../../#q={}\">Ask findagraph for such a graph</a> and see how it proves that there is none.</p>",
                    percent(query)
                ).unwrap();
            }

            if !entry.parameters.is_empty() {
                body.push_str("<h2>Parameters</h2>\n<ul class=\"chips\">\n");
                for number in &entry.parameters {
                    let parameter = &self.catalog.parameters[number];
                    writeln!(
                        body,
                        "<li><a href=\"../parameters/{}/\">{}</a></li>",
                        slug(&parameter.id),
                        math(&parameter.name)
                    )
                    .unwrap();
                }
                body.push_str("</ul>\n");
            }
            let (heading, note) = if entry.is_ours() {
                ("Cite this result", "")
            } else {
                (
                    "Cite this page",
                    "<p>For the theorem itself, cite its source.</p>\n",
                )
            };
            writeln!(
                body,
                "<h2>{heading}</h2>\n{note}<p>{AUTHOR}, <cite>{}</cite>, findagraph, result {}, 2026. \
                 <a href=\"{url}\">{url}</a></p>\n<pre tabindex=\"0\"><code>{}</code></pre>",
                math(&entry.title), entry.id, escape(&bibtex(entry)), url = format!("{SITE}{}", entry.address()),
            ).unwrap();
            let related = self.catalog.related(entry);
            if !related.is_empty() {
                body.push_str("<h2>Related results</h2>\n<ul class=\"results\">\n");
                for other in related {
                    body.push_str(&self.item(other, "../../"));
                }
                body.push_str("</ul>\n");
            }
            body.push_str("</article>\n");

            let names: Vec<&str> = entry
                .parameters
                .iter()
                .map(|p| self.catalog.parameters[p].name.as_str())
                .collect();
            let data = json!({
                "@context": "https://schema.org",
                "@type": "ScholarlyArticle",
                "headline": cut(&entry.title, 110),
                "name": entry.title,
                "abstract": entry.statement,
                "identifier": entry.id,
                "url": format!("{SITE}{}", entry.address()),
                "author": { "@type": "Person", "name": AUTHOR, "url": format!("https://github.com/{AUTHOR}") },
                "license": format!("{REPOSITORY}/blob/main/LICENSE"),
                "isPartOf": { "@type": "Dataset", "name": "findagraph results", "url": format!("{SITE}results/") },
                "about": names,
                "citation": entry.sources.iter().map(|s| &s.text).collect::<Vec<_>>(),
            });
            let head = format!(
                "<script type=\"application/ld+json\">{}</script>\n",
                script_json(&data)
            );
            let description = format!("{} {}.", entry.statement, entry.status.label());
            self.page(
                &entry.address(),
                "results",
                &format!("{}: {}", entry.id, cut(&entry.title, 140)),
                &description,
                &head,
                &body,
            );

            let mut tags = vec![entry.status.tag(), entry.origin.tag()];
            tags.push(match entry.kind {
                Kind::Rule => "rule",
                _ if entry.is_ours() => "own",
                _ => "collected",
            });
            let theorems: Vec<&str> = entry
                .lean
                .iter()
                .map(|&i| self.catalog.theorems[i].name.as_str())
                .collect();
            let definitions: Vec<&str> = entry
                .parameters
                .iter()
                .map(|p| self.catalog.parameters[p].id.as_str())
                .collect();
            self.records.push(Record {
                kind: match entry.kind {
                    Kind::Rule => "rule",
                    _ if entry.is_ours() => "best",
                    _ => "result",
                },
                label: entry.id.clone(),
                address: entry.address(),
                title: entry.title.clone(),
                summary: cut(
                    if entry.kind == Kind::Row && !entry.is_ours() {
                        &entry.because
                    } else {
                        &entry.statement
                    },
                    260,
                ),
                badge: entry.status.label().to_string(),
                tags: tags.join(" "),
                keywords: format!(
                    "{} {} {}",
                    names.join(" "),
                    definitions.join(" "),
                    entry.keywords
                ),
                text: format!(
                    "{} {} {} {} {}",
                    entry.because,
                    entry.about,
                    entry.origin_note,
                    theorems.join(" "),
                    entry
                        .sources
                        .iter()
                        .map(|s| s.text.as_str())
                        .collect::<Vec<_>>()
                        .join(" ")
                ),
            });
        }
    }

    /// Numbers of results in a text become links.
    fn with_links(&self, text: &str) -> String {
        let mut out = String::new();
        for (i, word) in text.split(' ').enumerate() {
            if i > 0 {
                out.push(' ');
            }
            let id = word.trim_matches(|c: char| !c.is_ascii_alphanumeric());
            let known = id.len() > 1 && self.catalog.entries.iter().any(|e| e.id == id);
            let text = math(word);
            out.push_str(&if known {
                text.replace(
                    id,
                    &format!("<a href=\"../{}/\">{id}</a>", id.to_lowercase()),
                )
            } else {
                text
            });
        }
        out
    }

    fn parameters(&mut self) {
        let mut index = String::from(
            "<h1>Results by parameter</h1>\n<p>Every graph parameter that a result here is about. \
             The <a href=\"../../docs/graph-parameters/\">full catalog</a> has more parameters.</p>\n<ul class=\"columns\">\n",
        );
        for (number, parameter) in &self.catalog.parameters {
            let about = self.catalog.about(*number);
            if about.is_empty() {
                continue;
            }
            let address = format!("results/parameters/{}/", slug(&parameter.id));
            let count = format!(
                "{} result{}",
                about.len(),
                if about.len() == 1 { "" } else { "s" }
            );
            writeln!(
                index,
                "<li><a href=\"{}/\">{}</a> <span>{count}</span></li>",
                slug(&parameter.id),
                math(&parameter.name)
            )
            .unwrap();
            let mut body = format!(
                "<p class=\"path\"><a href=\"../../\">Results</a> / <a href=\"../\">Parameters</a></p>\n<h1>{}</h1>\n\
                 <p class=\"statement\">{}.</p>\n<dl>\n",
                math(&parameter.name), math(parameter.definition.trim_end_matches('.'))
            );
            let cost = match parameter.cost.as_str() {
                "P" => "Polynomial time",
                "GI" => "As hard as graph isomorphism",
                "NP-hard" => "NP-hard",
                "#P-hard" => "#P-hard, which is the counting version of NP-hard",
                _ => "Open, or not confirmed here",
            };
            writeln!(body, "<dt>Cost of computing it</dt><dd>{cost}</dd>").unwrap();
            if parameter.engine != "-" {
                writeln!(
                    body,
                    "<dt>Name in formulas</dt><dd><code>{}</code></dd>",
                    escape(&parameter.engine).replace(", ", "</code>, <code>")
                )
                .unwrap();
            }
            body.push_str("</dl>\n");
            for (title, wanted) in [
                ("Proved or computed in this project", true),
                ("Known theorems", false),
            ] {
                let some: Vec<&&Entry> = about.iter().filter(|e| e.is_ours() == wanted).collect();
                if !some.is_empty() {
                    writeln!(body, "<h2>{title}</h2>\n<ul class=\"results\">").unwrap();
                    for entry in some {
                        body.push_str(&self.item(entry, "../../../"));
                    }
                    body.push_str("</ul>\n");
                }
            }
            let title = format!("{}: {count} in graph theory", parameter.name);
            let description = format!(
                "{}: {}. Theorems, bounds and impossible values, with proofs and sources.",
                parameter.name, parameter.definition
            );
            self.records.push(Record {
                kind: "parameter",
                label: "Parameter".to_string(),
                address: address.clone(),
                title: parameter.name.clone(),
                summary: format!("{}. {count}.", parameter.definition.trim_end_matches('.')),
                badge: String::new(),
                tags: "parameter".to_string(),
                keywords: parameter.id.replace('_', " "),
                text: String::new(),
            });
            self.page(&address, "parameters", &title, &description, "", &body);
        }
        index.push_str("</ul>\n");
        self.page(
            "results/parameters/",
            "parameters",
            "Graph parameters and the results about them",
            "Every graph parameter with theorems, bounds and impossible values in findagraph.",
            "",
            &index,
        );
    }

    fn problems(&mut self) {
        let problems = self.problems;
        for p in problems.all() {
            self.records.push(Record {
                kind: "problem",
                label: format!("#{}", p.number),
                address: format!("problems/#p{}", p.number),
                title: p.title.clone(),
                summary: cut(&p.question, 260),
                badge: p.status.label().to_string(),
                tags: format!("{} problem", p.status.tag()),
                keywords: "open problem conjecture".to_string(),
                text: format!("{} {} {}", p.find, p.known, p.answer),
            });
        }
        let body = problems::page(problems, self.catalog);
        self.page(
            "problems/",
            "problems",
            "Open problems in graph theory that one graph could settle",
            &format!(
                "{} open problems and conjectures in graph theory that a single finite graph could settle, with what is known, sources, and which are solved.",
                problems.count(State::Open)
            ),
            "",
            &body,
        );
    }

    fn documents(&mut self) {
        let mut index = String::from("<h1>Documents</h1>\n<ul class=\"results\">\n");
        for (file, name, date) in DOCUMENTS {
            let folder = Path::new(file).parent().expect("a folder").to_path_buf();
            let link = |address: &str| self.rewrite(&folder, address);
            let page = markdown::render(&read(self.root, file), &link);
            let address = format!("docs/{name}/");
            let mut head = String::new();
            if let Some(date) = date {
                // Google Scholar reads these.
                for (key, value) in [
                    ("title", page.title.as_str()),
                    ("author", AUTHOR),
                    ("publication_date", date),
                    ("fulltext_html_url", &format!("{SITE}{address}")),
                    ("technical_report_institution", "findagraph"),
                ] {
                    writeln!(
                        head,
                        "<meta name=\"citation_{key}\" content=\"{}\">",
                        escape(value)
                    )
                    .unwrap();
                }
            }
            let body = format!(
                "<p class=\"path\"><a href=\"../\">Documents</a></p>\n<article class=\"document\">\n{}</article>\n\
                 <p class=\"path\"><a href=\"{}\">This document on GitHub</a></p>\n",
                page.html, self.source(file)
            );
            writeln!(
                index,
                "<li><a href=\"{name}/\">{}</a>\n<p>{}</p></li>",
                math(&page.title),
                math(&cut(&page.summary, 260))
            )
            .unwrap();
            self.records.push(Record {
                kind: "document",
                label: "Document".to_string(),
                address: address.clone(),
                title: page.title.clone(),
                summary: cut(&page.summary, 260),
                badge: String::new(),
                tags: "document".to_string(),
                keywords: page.headings.join(" "),
                // The long tables are results of their own.
                text: if page.text.len() < 60_000 {
                    page.text
                } else {
                    String::new()
                },
            });
            self.page(
                &address,
                "documents",
                &page.title,
                &page.summary,
                &head,
                &body,
            );
        }
        index.push_str("</ul>\n");
        self.page(
            "docs/",
            "documents",
            "Documents",
            "Write-ups, proofs and reference lists of findagraph.",
            "",
            &index,
        );
    }

    /// The address of a link in a document of `folder`.
    fn rewrite(&self, folder: &Path, address: &str) -> String {
        if address.contains("://") || address.starts_with('#') || address.starts_with("mailto:") {
            return address.to_string();
        }
        let (path, anchor) = address
            .split_once('#')
            .map_or((address, String::new()), |(p, a)| (p, format!("#{a}")));
        let mut full = PathBuf::new();
        for part in folder.join(path).components() {
            match part {
                std::path::Component::ParentDir => {
                    full.pop();
                }
                part => full.push(part),
            }
        }
        let full = full.to_str().expect("a UTF-8 path").replace('\\', "/");
        assert!(
            self.root.join(&full).exists(),
            "{}: the link {address} leads nowhere",
            folder.display()
        );
        match Self::document(&full) {
            Some(page) => format!("../../{page}{anchor}"),
            None => format!("{}{anchor}", self.source(&full)),
        }
    }

    fn theorems(&mut self) {
        let mut files: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for (i, theorem) in self.catalog.theorems.iter().enumerate() {
            files.entry(&theorem.file).or_default().push(i);
        }
        let mut body = format!(
            "<h1>Every theorem proved in Lean</h1>\n<p>{} theorems and lemmas in {} files. Lean 4 checks all of them on \
             every change, and the build fails if a proof is missing. Most of them are steps of a proof. \
             The <a href=\"../\">results</a> say what they add up to.</p>\n",
            self.catalog.theorems.len(), files.len()
        );
        for (file, members) in &files {
            writeln!(
                body,
                "<h2 id=\"{0}\"><a href=\"{1}\">{0}</a></h2>\n<ul class=\"theorems\">",
                escape(file),
                self.source(file)
            )
            .unwrap();
            for &i in members {
                let theorem = &self.catalog.theorems[i];
                let short = theorem
                    .name
                    .trim_start_matches("Findagraph.")
                    .trim_start_matches("Impossible.");
                let used: Vec<&Entry> = self
                    .catalog
                    .entries
                    .iter()
                    .filter(|e| e.lean.contains(&i))
                    .collect();
                let result = used.first().map_or(String::new(), |e| {
                    format!(
                        " <a class=\"id\" href=\"../{}/\">{}</a>",
                        e.slug(),
                        if e.kind == Kind::Rule { "rule" } else { &e.id }
                    )
                });
                writeln!(
                    body,
                    "<li id=\"{0}\"><a href=\"{1}#L{2}\"><code>{0}</code></a>{result}{3}</li>",
                    escape(short),
                    self.source(file),
                    theorem.line,
                    if theorem.doc.is_empty() {
                        String::new()
                    } else {
                        format!(
                            "<p>{}</p>",
                            math(&theorem.doc.replace("**", "").replace('`', ""))
                        )
                    }
                )
                .unwrap();
                if !theorem.doc.is_empty() {
                    self.records.push(Record {
                        kind: "lean",
                        label: "Lean".to_string(),
                        address: format!("results/lean/#{}", percent(short)),
                        title: short.to_string(),
                        summary: cut(&theorem.doc.replace("**", "").replace('`', ""), 260),
                        badge: String::new(),
                        tags: "theorem".to_string(),
                        keywords: String::new(),
                        text: String::new(),
                    });
                }
            }
            body.push_str("</ul>\n");
        }
        self.page("results/lean/", "lean", "Every graph theory theorem that findagraph proves in Lean 4",
            "All theorems and lemmas of findagraph about graphs, with links to their Lean 4 proofs.", "", &body);
    }

    fn overview(&mut self) {
        let catalog = self.catalog;
        let c = counts(catalog);
        let mut body = format!(
            "<h1>Results</h1>\n<p class=\"lead\">{} results about finite graphs. {} were proved or computed in this project, {} of them in Lean. \
             The other {} are known theorems with their proof or source.</p>\n\
             <form id=\"search\" role=\"search\" hidden>\n<label for=\"query\">Search results, parameters, documents and Lean theorems</label>\n\
             <input id=\"query\" name=\"q\" type=\"search\" autocomplete=\"off\" autocapitalize=\"none\" spellcheck=\"false\" placeholder=\"domination, Petersen, χ, Ramsey, T1\">\n\
             <div id=\"filters\" role=\"group\" aria-label=\"Show only\">\n",
            c.all, c.ours, c.ours_in_lean, c.collected
        );
        for (tag, label) in [
            ("new", "No earlier statement found"),
            ("lean", "Proved in Lean"),
            ("computed", "Checked by computer"),
            ("rule", "Exact rules"),
            ("collected", "Known theorems"),
        ] {
            writeln!(body, "<button type=\"button\" data-tag=\"{tag}\" aria-pressed=\"false\">{label}</button>").unwrap();
        }
        body.push_str("</div>\n</form>\n<p id=\"count\" role=\"status\"></p>\n<ol id=\"found\" class=\"results\" hidden></ol>\n<div id=\"all\">\n");
        let mut section = |title: &str, text: &str, entries: Vec<&Entry>, open: bool| {
            let id = title.to_lowercase().replace(' ', "-");
            if open {
                write!(
                    body,
                    "<h2 id=\"{id}\">{title}</h2>\n<p>{text}</p>\n<ul class=\"results\">\n"
                )
                .unwrap();
            } else {
                write!(body, "<details id=\"{id}\"><summary><h2>{title}</h2> <span>{}</span></summary>\n<p>{text}</p>\n<ul class=\"results\">\n", entries.len()).unwrap();
            }
            for entry in entries {
                body.push_str(&self.item(entry, "../"));
            }
            body.push_str(if open { "</ul>\n" } else { "</ul></details>\n" });
        };
        section(
            "Highlights",
            "The best results of this project.",
            catalog
                .featured
                .iter()
                .map(|&i| &catalog.entries[i])
                .collect(),
            true,
        );
        let more =
            catalog.entries.iter().enumerate().filter(|(i, e)| {
                e.is_ours() && e.kind != Kind::Rule && !catalog.featured.contains(i)
            });
        section(
            "More results",
            "Smaller results, and formal proofs of known theorems.",
            more.map(|(_, e)| e).collect(),
            true,
        );
        section("Exact rules", "Which values one, two or three parameters can have together. Each rule is proved in both directions.", catalog.of_kind(Kind::Rule).collect(), false);
        section(
            "Known theorems",
            "Parameter values that no graph has, from the literature or by a short argument.",
            catalog.entries.iter().filter(|e| !e.is_ours()).collect(),
            false,
        );
        body.push_str("</div>\n<h2 id=\"status\">What the labels mean</h2>\n<dl>\n");
        for status in Status::ALL {
            writeln!(
                body,
                "<dt><span class=\"badge {}\">{}</span></dt><dd>{}</dd>",
                status.tag(),
                status.label(),
                status.meaning()
            )
            .unwrap();
        }
        body.push_str(
            "</dl>\n<h2 id=\"data\">All results as data</h2>\n<p><a href=\"results.json\">results.json</a> has every result with its \
             statement, status, evidence and parameters. <a href=\"results.bib\">results.bib</a> has the citations.</p>\n\
             <script type=\"module\" src=\"search.js\"></script>\n",
        );
        let data = json!({
            "@context": "https://schema.org",
            "@type": "Dataset",
            "name": "findagraph results",
            "alternateName": "Impossible graphs and exact rules for graph parameters",
            "description": format!("{} results about finite graphs, with their status and evidence: theorems proved in Lean 4, exact rules for which values graph parameters can have together, parameter values that no graph has, and computer searches.", c.all),
            "url": format!("{SITE}results/"),
            "keywords": ["graph theory", "graph parameters", "Lean 4", "domination number", "snarks", "Berge-Fulkerson conjecture", "impossible graphs"],
            "creator": { "@type": "Person", "name": AUTHOR, "url": format!("https://github.com/{AUTHOR}") },
            "license": format!("{REPOSITORY}/blob/main/LICENSE"),
            "isAccessibleForFree": true,
            "distribution": [{ "@type": "DataDownload", "encodingFormat": "application/json", "contentUrl": format!("{SITE}results/results.json") }],
        });
        let head = format!(
            "<script type=\"application/ld+json\">{}</script>\n",
            script_json(&data)
        );
        self.page("results/", "results", "Graph theory results, proofs and impossible graphs | findagraph",
            "Search theorems about graph parameters: domination, chromatic number, snarks, the Berge-Fulkerson conjecture, and values that no graph has. Many are proved in Lean 4.", &head, &body);
    }

    /// The files for programs: search index, data, citations, sitemap, and a guide for assistants.
    fn data(&mut self) {
        // The order is the order of equal matches.
        let clean = |text: &str| text.split_whitespace().collect::<Vec<_>>().join(" ");
        let mut index = String::new();
        for r in &self.records {
            let fields = [
                r.kind,
                &r.label,
                &r.address,
                &r.title,
                &r.summary,
                &r.badge,
                &r.tags,
                &r.keywords,
                &r.text,
            ];
            debug_assert_eq!(fields.len(), findagraph_search::FIELDS);
            index.push_str(&fields.map(clean).join("\t"));
            index.push('\n');
        }
        self.files.insert("results/index.tsv".to_string(), index);

        let results: Vec<Value> = self.catalog.entries.iter().map(|e| json!({
            "id": e.id,
            "title": e.title,
            "statement": e.statement,
            "remark": e.about,
            "argument": e.because,
            "status": e.status.tag(),
            "origin": e.origin.tag(),
            "origin_note": e.origin_note,
            "evidence": e.evidence,
            "of_this_project": e.is_ours(),
            "url": format!("{SITE}{}", e.address()),
            "lean": e.lean.iter().map(|&i| {
                let t = &self.catalog.theorems[i];
                json!({ "name": t.name, "statement": t.statement, "url": format!("{}#L{}", self.source(&t.file), t.line) })
            }).collect::<Vec<_>>(),
            "parameters": e.parameters.iter().map(|p| &self.catalog.parameters[p].id).collect::<Vec<_>>(),
            "sources": e.sources.iter().map(|s| json!({ "text": s.text, "url": s.url })).collect::<Vec<_>>(),
        })).collect();
        let meanings = |pairs: Vec<(&str, &str)>| {
            pairs
                .into_iter()
                .map(|(k, v)| (k.to_string(), v.into()))
                .collect::<serde_json::Map<_, Value>>()
        };
        let all = json!({
            "name": "findagraph results",
            "author": AUTHOR,
            "url": format!("{SITE}results/"),
            "license": format!("{REPOSITORY}/blob/main/LICENSE"),
            "commit": self.commit,
            "status": meanings(Status::ALL.iter().map(|s| (s.tag(), s.meaning())).collect()),
            "origin": meanings([Origin::New, Origin::Follows, Origin::Known, Origin::Unsearched].iter().map(|o| (o.tag(), o.label())).collect()),
            "results": results,
        });
        self.files.insert(
            "results/results.json".to_string(),
            serde_json::to_string_pretty(&all).expect("JSON") + "\n",
        );

        let bib: Vec<String> = self.catalog.entries.iter().map(bibtex).collect();
        self.files
            .insert("results/results.bib".to_string(), bib.join("\n\n") + "\n");

        let mut map = String::from("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<urlset xmlns=\"http://www.sitemaps.org/schemas/sitemap/0.9\">\n");
        writeln!(map, "<url><loc>{SITE}</loc></url>").unwrap();
        for file in self
            .files
            .keys()
            .filter_map(|f| f.strip_suffix("index.html"))
        {
            writeln!(map, "<url><loc>{SITE}{file}</loc></url>").unwrap();
        }
        map.push_str("</urlset>\n");
        self.files.insert("sitemap.xml".to_string(), map);

        let mut guide = format!(
            "# findagraph\n\n> Finds graphs with given properties, or proves that there are none. Also a collection of {} results \
             about finite graphs with their evidence, many proved in Lean 4. By {AUTHOR}.\n\n\
             Status labels say how each result is supported. Please keep them when you quote a result.\n\n\
             - [All results as JSON]({SITE}results/results.json)\n- [Results]({SITE}results/)\n- [Open problems]({SITE}problems/)\n- [Source code]({REPOSITORY})\n\n## Results of this project\n\n",
            self.catalog.entries.len()
        );
        for e in self
            .catalog
            .entries
            .iter()
            .filter(|e| e.is_ours() && e.kind != Kind::Rule)
        {
            writeln!(
                guide,
                "- [{}: {}]({SITE}{}): {} ({}. {}.)",
                e.id,
                e.title,
                e.address(),
                e.statement,
                e.status.label(),
                e.origin.label()
            )
            .unwrap();
        }
        guide.push_str("\n## Documents\n\n");
        for (file, name, _) in DOCUMENTS {
            writeln!(
                guide,
                "- [{}]({SITE}docs/{name}/)",
                document_title(self.root, file)
            )
            .unwrap();
        }
        self.files.insert("llms.txt".to_string(), guide);
    }
}

fn document_title(root: &Path, file: &str) -> String {
    let text = read(root, file);
    let title = text
        .lines()
        .find_map(|l| l.strip_prefix("# "))
        .unwrap_or(file);
    title.trim().to_string()
}

fn slug(id: &str) -> String {
    id.replace('_', "-")
}

/// Text for the part of an address after `#`.
fn percent(text: &str) -> String {
    let mut out = String::new();
    for byte in text.bytes() {
        if byte.is_ascii_alphanumeric() || b"-_.~".contains(&byte) {
            out.push(byte as char);
        } else {
            write!(out, "%{byte:02X}").unwrap();
        }
    }
    out
}
