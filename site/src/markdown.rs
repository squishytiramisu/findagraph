//! Turns the Markdown documents into HTML.

use pulldown_cmark::{html, CowStr, Event, HeadingLevel, LinkType, Options, Parser, Tag, TagEnd};
use std::collections::HashMap;

/// Text with the characters that HTML reserves replaced.
pub fn escape(text: &str) -> String {
    text.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

/// Escaped text in which `γ_t` and `K_5` have a subscript.
pub fn math(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < chars.len() {
        let symbol = i >= 1
            && chars[i] == '_'
            && chars[i - 1].is_alphabetic()
            && (i < 2 || !chars[i - 2].is_alphabetic() && chars[i - 2] != '_')
            && chars.get(i + 1).is_some_and(|c| c.is_alphanumeric())
            && !chars
                .get(i + 2)
                .is_some_and(|c| c.is_alphanumeric() || *c == '_');
        if symbol {
            out.push_str(&format!("<sub>{}</sub>", chars[i + 1]));
            i += 2;
        } else {
            out.push_str(&escape(&chars[i].to_string()));
            i += 1;
        }
    }
    out
}

pub struct Page {
    pub title: String,
    pub html: String,
    /// The first paragraph, without markup.
    pub summary: String,
    pub headings: Vec<String>,
    pub text: String,
}

/// The name that GitHub gives to a heading.
pub fn anchor(heading: &str) -> String {
    heading
        .to_lowercase()
        .chars()
        .filter(|c| c.is_alphanumeric() || matches!(c, ' ' | '-' | '_'))
        .map(|c| if c == ' ' { '-' } else { c })
        .collect()
}

/// Renders a document. `link` rewrites the address of each link.
pub fn render(source: &str, link: &dyn Fn(&str) -> String) -> Page {
    let options = Options::ENABLE_TABLES | Options::ENABLE_STRIKETHROUGH;
    let mut events: Vec<Event> = Vec::new();
    let mut anchors: HashMap<String, usize> = HashMap::new();
    let mut page = Page {
        title: String::new(),
        html: String::new(),
        summary: String::new(),
        headings: Vec::new(),
        text: String::new(),
    };
    // Position of the open heading in `events`, and its text so far.
    let mut heading: Option<(usize, String)> = None;
    let mut paragraph: Option<String> = None;
    let mut code = false;
    for event in Parser::new_ext(source, options) {
        if let Event::Text(t) | Event::Code(t) = &event {
            page.text.push_str(t);
            if let Some((_, text)) = &mut heading {
                text.push_str(t);
            }
            if let Some(text) = &mut paragraph {
                text.push_str(t);
            }
        }
        match event {
            Event::Start(Tag::Heading { .. }) => {
                heading = Some((events.len(), String::new()));
                events.push(event);
            }
            Event::End(TagEnd::Heading(level)) => {
                let (at, text) = heading.take().expect("an open heading");
                let mut id = anchor(&text);
                let uses = anchors.entry(id.clone()).or_insert(0);
                *uses += 1;
                if *uses > 1 {
                    id = format!("{id}-{}", *uses - 1);
                }
                if let Event::Start(Tag::Heading { id: slot, .. }) = &mut events[at] {
                    *slot = Some(id.into());
                }
                if level == HeadingLevel::H1 && page.title.is_empty() {
                    page.title = text;
                } else {
                    page.headings.push(text);
                }
                page.text.push(' ');
                events.push(event);
            }
            Event::Start(Tag::Paragraph) => {
                if page.summary.is_empty() && !page.title.is_empty() {
                    paragraph = Some(String::new());
                }
                events.push(event);
            }
            Event::End(TagEnd::Paragraph) => {
                if let Some(text) = paragraph.take() {
                    page.summary = text;
                }
                page.text.push(' ');
                events.push(event);
            }
            Event::SoftBreak => {
                if let Some(text) = &mut paragraph {
                    text.push(' ');
                }
                page.text.push(' ');
                events.push(event);
            }
            Event::Start(Tag::Link {
                link_type,
                dest_url,
                title,
                id,
            }) => {
                let dest_url: CowStr = match link_type {
                    LinkType::Email => dest_url,
                    _ => link(&dest_url).into(),
                };
                events.push(Event::Start(Tag::Link {
                    link_type,
                    dest_url,
                    title,
                    id,
                }));
            }
            Event::Start(Tag::Table(_)) => {
                events.push(Event::Html("<div class=\"table\" tabindex=\"0\">".into()));
                events.push(event);
            }
            Event::End(TagEnd::Table) => {
                events.push(event);
                events.push(Event::Html("</div>".into()));
            }
            Event::Start(Tag::CodeBlock(_)) => {
                code = true;
                events.push(event);
            }
            Event::End(TagEnd::CodeBlock) => {
                code = false;
                events.push(event);
            }
            Event::Text(t) if !code => events.push(Event::InlineHtml(math(&t).into())),
            Event::End(TagEnd::TableCell | TagEnd::Item) => {
                page.text.push(' ');
                events.push(event);
            }
            _ => events.push(event),
        }
    }
    html::push_html(&mut page.html, events.into_iter());
    page
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn subscripts_only_after_single_letters() {
        assert_eq!(math("γ_t < K_5"), "γ<sub>t</sub> &lt; K<sub>5</sub>");
        assert_eq!(math("min_degree a_long x_"), "min_degree a_long x_");
    }

    #[test]
    fn headings_get_the_anchors_of_github() {
        let page = render("# A title\n\nFirst *words*.\n\n## Part 1: one, two\n\n## Part 1: one, two\n\n[x](a.md)", &|l| format!("/{l}"));
        assert_eq!(
            (page.title.as_str(), page.summary.as_str()),
            ("A title", "First words.")
        );
        assert!(
            page.html.contains("id=\"part-1-one-two\"")
                && page.html.contains("id=\"part-1-one-two-1\"")
        );
        assert!(page.html.contains("href=\"/a.md\""));
    }
}
