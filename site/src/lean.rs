//! Reads theorem statements from the Lean files.

use std::collections::HashSet;

/// Every Lean file with theorems, from the root of the repository.
const FOLDERS: [&str; 3] = [
    "lean/Findagraph",
    "lean/mathlib/Impossible",
    "lean/mathlib/Impossible/Joint",
];

/// The files that make the build fail if a theorem uses an axiom other than the standard ones.
const AXIOM_CHECKS: [&str; 2] = [
    "lean/mathlib/Impossible.lean",
    "lean/Findagraph/Axioms.lean",
];

pub struct Theorem {
    /// Name with its namespaces.
    pub name: String,
    pub file: String,
    pub line: usize,
    /// The comment above it, in one line.
    pub doc: String,
    /// From `theorem` to the end of the statement.
    pub statement: String,
    /// Whether the build checks which axioms it uses.
    pub axioms_checked: bool,
}

/// All theorems that are not private.
pub fn read(root: &std::path::Path) -> Vec<Theorem> {
    let mut checked: HashSet<String> = HashSet::new();
    for file in AXIOM_CHECKS {
        let text = crate::read(root, file);
        for part in text.split("#print axioms ").skip(1) {
            checked.extend(part.split_whitespace().next().map(String::from));
        }
        for part in text.split("\n#check_axioms\n").skip(1) {
            let names = part.split("\n\n").next().expect("names");
            checked.extend(names.split_whitespace().map(String::from));
        }
    }
    let mut theorems = Vec::new();
    for folder in FOLDERS {
        let mut files: Vec<_> = std::fs::read_dir(root.join(folder))
            .unwrap_or_else(|e| panic!("{folder}: {e}"))
            .map(|f| {
                f.expect("a file")
                    .file_name()
                    .into_string()
                    .expect("a UTF-8 name")
            })
            .filter(|f| f.ends_with(".lean") && f != "Axioms.lean")
            .collect();
        files.sort();
        for file in files {
            let path = format!("{folder}/{file}");
            read_file(&crate::read(root, &path), &path, &mut theorems);
        }
    }
    for theorem in &mut theorems {
        theorem.axioms_checked = checked.iter().any(|name| is_name(&theorem.name, name));
    }
    theorems
}

/// Whether `short` is `name` without some of its namespaces.
pub fn is_name(name: &str, short: &str) -> bool {
    name.strip_suffix(short)
        .is_some_and(|rest| rest.is_empty() || rest.ends_with('.'))
}

fn read_file(text: &str, file: &str, theorems: &mut Vec<Theorem>) {
    let lines: Vec<&str> = text.lines().collect();
    // Open namespaces, and `None` for sections.
    let mut open: Vec<Option<&str>> = Vec::new();
    let mut doc = String::new();
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i];
        if line.starts_with("/-") {
            let start = i;
            while !lines[i].contains("-/") {
                i += 1;
            }
            let comment = lines[start..=i].join(" ");
            doc = match comment.strip_prefix("/--") {
                Some(comment) => {
                    let comment = comment.split("-/").next().expect("a comment");
                    comment.split_whitespace().collect::<Vec<_>>().join(" ")
                }
                None => String::new(),
            };
            // A comment and its theorem can share a line.
            i += 1;
            continue;
        }
        let words: Vec<&str> = line.split_whitespace().collect();
        if let Some(name) = line.strip_prefix("namespace ") {
            open.push(Some(name.trim()));
        } else if !line.starts_with(' ') && words.contains(&"section") {
            open.push(None);
        } else if line == "end" || line.starts_with("end ") {
            open.pop();
        } else if line.starts_with("theorem ") || line.starts_with("lemma ") {
            let statement = statement(&lines[i..]);
            let name = words[1]
                .split(".{")
                .next()
                .expect("a name")
                .trim_end_matches(':');
            let mut path: Vec<&str> = open.iter().flatten().copied().collect();
            path.push(name);
            theorems.push(Theorem {
                name: path.join("."),
                file: file.to_string(),
                line: i + 1,
                doc: std::mem::take(&mut doc),
                statement,
                axioms_checked: false,
            });
        } else if !line.starts_with('@')
            && !line.starts_with("open ")
            && !line.starts_with("set_option ")
        {
            doc.clear();
        }
        i += 1;
    }
}

/// The statement of the theorem that starts here: up to `:=` outside of all brackets, or up to the
/// first case of a proof by cases.
fn statement(lines: &[&str]) -> String {
    let mut depth = 0i32;
    let mut taken = Vec::new();
    for (k, line) in lines.iter().enumerate() {
        if k > 0 && line.trim_start().starts_with("| ") {
            break;
        }
        for (at, c) in line.char_indices() {
            match c {
                '(' | '[' | '{' | '⟨' => depth += 1,
                ')' | ']' | '}' | '⟩' => depth -= 1,
                ':' if depth == 0 && line[at..].starts_with(":=") => {
                    taken.push(line[..at].trim_end());
                    return taken.join("\n").trim_end().to_string();
                }
                _ => {}
            }
        }
        taken.push(line);
    }
    taken.join("\n").trim_end().to_string()
}
