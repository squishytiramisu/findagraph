//! The open problems, and which of them are solved.

use crate::catalog::Catalog;
use crate::markdown::{self, escape, math};
use crate::read;
use serde::Deserialize;
use std::fmt::Write as _;
use std::path::Path;

pub const DATA: &str = "research/open-problems.toml";
pub const LIST: &str = "research/OPEN_PROBLEMS.md";
pub const LINKS: &str = "research/OPEN_PROBLEM_LINKS.md";

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum State {
    Open,
    Claimed,
    Solved,
}

impl State {
    pub const ALL: [State; 3] = [State::Open, State::Claimed, State::Solved];

    pub fn tag(self) -> &'static str {
        match self {
            State::Open => "open",
            State::Claimed => "claimed",
            State::Solved => "solved",
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            State::Open => "Open",
            State::Claimed => "Solution claimed",
            State::Solved => "Solved",
        }
    }

    pub fn meaning(self) -> &'static str {
        match self {
            State::Open => "Not settled as far as we know. Partial results and better bounds do not change this.",
            State::Claimed => "Somebody announced a solution, but it is not refereed or otherwise checked.",
            State::Solved => "Settled by a proof or a graph that was checked.",
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Link {
    pub text: String,
    pub url: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Problem {
    /// Permanent. The notes and the code refer to problems by number.
    pub number: u32,
    pub title: String,
    pub question: String,
    /// What would settle it.
    pub find: String,
    /// Markdown, like `answer`.
    pub known: String,
    pub status: State,
    /// How it was settled, or what is claimed.
    #[serde(default)]
    pub answer: String,
    /// Results of this project about it, by their number in the catalog.
    #[serde(default)]
    pub results: Vec<String>,
    pub sources: Vec<Link>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Section {
    pub name: String,
    pub problem: Vec<Problem>,
}

/// A problem that was settled or claimed before it got a number.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Unnumbered {
    pub title: String,
    pub status: State,
    pub answer: String,
    #[serde(default)]
    pub sources: Vec<Link>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Problems {
    /// The day on which the statuses were last checked.
    pub checked: String,
    pub section: Vec<Section>,
    pub unnumbered: Vec<Unnumbered>,
}

impl Problems {
    /// Reads the data, and panics with an explanation if something does not fit together.
    pub fn read(root: &Path, catalog: &Catalog) -> Problems {
        let problems: Problems =
            toml::from_str(&read(root, DATA)).unwrap_or_else(|e| panic!("{DATA}: {e}"));
        for (i, p) in problems.all().enumerate() {
            assert_eq!(p.number as usize, i + 1, "{DATA}: the numbers have a gap");
            assert!(!p.sources.is_empty(), "problem {} has no source", p.number);
            assert_eq!(
                p.status == State::Open,
                p.answer.is_empty(),
                "problem {}: exactly the problems that are not open have an answer",
                p.number
            );
            for id in &p.results {
                assert!(
                    catalog.entries.iter().any(|e| e.id == *id),
                    "problem {}: there is no result {id}",
                    p.number
                );
            }
        }
        for p in &problems.unnumbered {
            assert!(
                p.status != State::Open,
                "{}: an open problem needs a number",
                p.title
            );
        }
        problems
    }

    /// The numbered problems, in order.
    pub fn all(&self) -> impl Iterator<Item = &Problem> {
        self.section.iter().flat_map(|s| &s.problem)
    }

    /// How many problems have a status, numbered or not.
    pub fn count(&self, state: State) -> usize {
        self.all().filter(|p| p.status == state).count()
            + self.unnumbered.iter().filter(|p| p.status == state).count()
    }

    fn date(&self) -> String {
        let parts: Vec<usize> = self
            .checked
            .split('-')
            .map(|p| p.parse().expect("a date like 2026-12-29"))
            .collect();
        let months = [
            "January",
            "February",
            "March",
            "April",
            "May",
            "June",
            "July",
            "August",
            "September",
            "October",
            "November",
            "December",
        ];
        format!("{} {} {}", parts[2], months[parts[1] - 1], parts[0])
    }
}

const INTRODUCTION: &str = "Every numbered problem here could be settled, or its known bound improved, by one finite graph or by a proof that no such graph exists. “Graph” includes directed, coloured, weighted and geometric graphs, and hypergraphs. “Reported” marks a result that is recent and not yet refereed.";

/// `research/OPEN_PROBLEMS.md`, all of it.
pub fn list(problems: &Problems, catalog: &Catalog) -> String {
    let mut out = format!(
        "# Open problems\n\n<!-- Written from open-problems.toml by `cargo run --release -p findagraph-site -- lists`. Do not edit it by hand. -->\n\n\
         {INTRODUCTION} Checked {}.\n\n",
        problems.date()
    );
    for section in &problems.section {
        let (first, last) = (
            section.problem[0].number,
            section.problem[section.problem.len() - 1].number,
        );
        let range = if first == last {
            first.to_string()
        } else {
            format!("{first}–{last}")
        };
        writeln!(
            out,
            "- [{}](#{}) ({range})",
            section.name,
            markdown::anchor(&section.name)
        )
        .unwrap();
    }
    out.push_str("- [Solved or claimed before they got a number](#solved-or-claimed-before-they-got-a-number)\n");
    let links = |links: &[Link]| {
        links
            .iter()
            .map(|l| format!("[{}]({})", l.text, l.url))
            .collect::<Vec<_>>()
            .join(", ")
    };
    for section in &problems.section {
        writeln!(out, "\n## {}", section.name).unwrap();
        for p in &section.problem {
            writeln!(out, "\n### {}. {}\n", p.number, p.title).unwrap();
            if p.status != State::Open {
                let mark = if p.status == State::Solved {
                    "✅ "
                } else {
                    ""
                };
                writeln!(out, "- **{mark}{}:** {}", p.status.label(), p.answer).unwrap();
            }
            writeln!(
                out,
                "- **Question:** {}\n- **To settle it, find:** {}\n- **Known so far:** {}",
                p.question, p.find, p.known
            )
            .unwrap();
            if !p.results.is_empty() {
                let ours: Vec<String> = results(p, catalog)
                    .map(|e| format!("[{}]({}{})", e.id, crate::SITE, e.address()))
                    .collect();
                writeln!(out, "- **Results of this project:** {}", ours.join(", ")).unwrap();
            }
            writeln!(out, "- **Source:** {}", links(&p.sources)).unwrap();
        }
    }
    out.push_str(
        "\n## Solved or claimed before they got a number\n\n\
         Often still listed as open elsewhere. “Claimed” means announced but not refereed; if a claim fails, the problem belongs in the list above.\n\n\
         | Problem | Status | Answer | Source |\n| --- | --- | --- | --- |\n",
    );
    for p in &problems.unnumbered {
        writeln!(
            out,
            "| {} | {} | {} | {} |",
            p.title,
            p.status.label(),
            p.answer,
            links(&p.sources)
        )
        .unwrap();
    }
    out
}

fn results<'a>(
    p: &'a Problem,
    catalog: &'a Catalog,
) -> impl Iterator<Item = &'a crate::catalog::Entry> {
    p.results.iter().map(|id| {
        catalog
            .entries
            .iter()
            .find(|e| e.id == *id)
            .expect("read checks it")
    })
}

/// A line of Markdown as HTML.
fn inline(text: &str) -> String {
    let html = markdown::render(text, &|l| l.to_string()).html;
    let html = html.trim();
    html.strip_prefix("<p>")
        .and_then(|h| h.strip_suffix("</p>"))
        .unwrap_or(html)
        .to_string()
}

fn sources(links: &[Link]) -> String {
    links
        .iter()
        .map(|l| format!("<a href=\"{}\">{}</a>", escape(&l.url), math(&l.text)))
        .collect::<Vec<_>>()
        .join(", ")
}

/// The first line of a problem on the page. The state is in the words too, not only in the color.
fn heading(state: State, number: &str, title: &str) -> String {
    format!(
        "<summary><span class=\"id\">{number}</span> <span class=\"name\">{}</span> <span class=\"state\">{}</span></summary>",
        math(title),
        state.label()
    )
}

/// The page of the site, without its frame.
pub fn page(problems: &Problems, catalog: &Catalog) -> String {
    let mut body = format!(
        "<h1>Open problems</h1>\n<p class=\"lead\">{INTRODUCTION}</p>\n\
         <p>A problem turns green when it is solved. Statuses were checked on {}.</p>\n\
         <fieldset id=\"show\"><legend>Show</legend>\n\
         <label><input type=\"radio\" name=\"show\" value=\"all\" checked> All <span>{}</span></label>\n",
        problems.date(),
        State::ALL.iter().map(|&s| problems.count(s)).sum::<usize>()
    );
    for state in State::ALL {
        writeln!(
            body,
            "<label><input type=\"radio\" name=\"show\" value=\"{}\"> {} <span>{}</span></label>",
            state.tag(),
            state.label(),
            problems.count(state)
        )
        .unwrap();
    }
    body.push_str("</fieldset>\n");
    for section in &problems.section {
        writeln!(
            body,
            "<section>\n<h2 id=\"{}\">{}</h2>",
            markdown::anchor(&section.name),
            escape(&section.name)
        )
        .unwrap();
        for p in &section.problem {
            write!(
                body,
                "<details class=\"problem {}\">{}\n<dl id=\"p{}\">\n",
                p.status.tag(),
                heading(p.status, &p.number.to_string(), &p.title),
                p.number
            )
            .unwrap();
            let mut fact = |name: &str, html: &str| {
                writeln!(body, "<dt>{name}</dt><dd>{html}</dd>").unwrap();
            };
            if !p.answer.is_empty() {
                fact(p.status.label(), &inline(&p.answer));
            }
            fact("Question", &inline(&p.question));
            fact("To settle it, find", &inline(&p.find));
            fact("Known so far", &inline(&p.known));
            if !p.results.is_empty() {
                let ours: Vec<String> = results(p, catalog)
                    .map(|e| {
                        format!(
                            "<a href=\"../{}\">{}: {}</a>",
                            e.address(),
                            e.id,
                            math(&e.title)
                        )
                    })
                    .collect();
                fact("Results of this project", &ours.join("<br>"));
            }
            fact("Source", &sources(&p.sources));
            body.push_str("</dl></details>\n");
        }
        body.push_str("</section>\n");
    }
    body.push_str(
        "<section>\n<h2 id=\"unnumbered\">Solved or claimed before they got a number</h2>\n\
         <p>These are often still listed as open elsewhere.</p>\n",
    );
    for p in &problems.unnumbered {
        write!(
            body,
            "<details class=\"problem {}\">{}\n<dl>\n<dt>Answer</dt><dd>{}</dd>\n",
            p.status.tag(),
            heading(p.status, "", &p.title),
            inline(&p.answer)
        )
        .unwrap();
        if !p.sources.is_empty() {
            writeln!(body, "<dt>Source</dt><dd>{}</dd>", sources(&p.sources)).unwrap();
        }
        body.push_str("</dl></details>\n");
    }
    body.push_str("</section>\n<h2 id=\"status\">What the statuses mean</h2>\n<dl>\n");
    for state in State::ALL {
        writeln!(
            body,
            "<dt>{}</dt><dd>{}</dd>",
            state.label(),
            state.meaning()
        )
        .unwrap();
    }
    writeln!(
        body,
        "</dl>\n<p><a href=\"../docs/open-problem-links/\">Which of these problems imply each other</a></p>"
    )
    .unwrap();
    body
}
