//! The query line of the web page: every requirement of a search as one line of text.
//!
//! A query is a list of requirements separated by commas or `&&`, such as
//! `n=10, regular=3, connected, girth>=5, chromatic_number(line(G)) == 4`. Each one is a formula
//! (see [`crate::query::formula`]), or one of a few things that only a query can say: `regular=3`, and the
//! settings `steps`, `restarts` and `seed`.
//!
//! The page also has a control for each common requirement. [`parse`] sorts the requirements into
//! those that a control can show and the others, and [`write`] turns the state of the controls back
//! into a query, so that both always say the same.

pub mod formula;
pub mod spec;
pub mod text;

use crate::query::formula::{parse_formula, BoolExpr, CmpOp, NumExpr};

/// Steps, restarts and seed of a search that says nothing about them. [`write`] leaves these out.
pub const DEFAULT_STEPS: u64 = 6000;
pub const DEFAULT_RESTARTS: u64 = 3;
pub const DEFAULT_SEED: u64 = 42;

/// Requirements with a control that holds a number: the key in a search request, how [`write`]
/// writes it, and the property and comparison that it stands for.
const NUMBERS: [(&str, &str, &str, CmpOp); 7] = [
    ("n", "n=", "order", CmpOp::Eq),
    ("m", "m=", "size", CmpOp::Eq),
    ("girth_min", "girth>=", "girth", CmpOp::Ge),
    ("diameter_max", "diameter<=", "diameter", CmpOp::Le),
    ("diameter_eq", "diameter=", "diameter", CmpOp::Eq),
    ("min_deg", "min_degree>=", "min_degree", CmpOp::Ge),
    ("max_deg", "max_degree<=", "max_degree", CmpOp::Le),
];

/// Requirements with a checkbox: the key, which is also the short name, and the property.
const FLAGS: [(&str, &str); 4] = [
    ("connected", "is_connected"),
    ("bridgeless", "is_bridgeless"),
    ("triangle_free", "is_triangle_free"),
    ("bipartite", "is_bipartite"),
];

/// What only a query can say, as `name=value`: the name and the key in a request.
const SETTINGS: [(&str, &str, Option<u64>); 4] = [
    ("regular", "regular", None),
    ("steps", "max_iters", Some(DEFAULT_STEPS)),
    ("restarts", "restarts", Some(DEFAULT_RESTARTS)),
    ("seed", "seed", Some(DEFAULT_SEED)),
];

/// A requirement that no control shows.
#[derive(Clone, Debug, PartialEq)]
pub enum Other {
    /// A property compared with a number.
    Number { name: String, op: CmpOp, value: f64 },
    /// A property that must be true or must be false.
    Flag { name: String, value: bool },
    /// Anything else, as it was typed.
    Formula(String),
}

/// A query, sorted by where the page shows each part.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Query {
    /// Values of the controls and settings, by their key in a request. A checkbox has the value 1.
    pub controls: Vec<(&'static str, u64)>,
    pub others: Vec<Other>,
}

impl Query {
    pub fn control(&self, key: &str) -> Option<u64> {
        self.controls.iter().find(|(k, _)| *k == key).map(|(_, value)| *value)
    }

    /// Set a control, unless it already has another value.
    fn set(&mut self, key: &'static str, value: u64) -> bool {
        match self.control(key) {
            Some(before) => before == value,
            None => {
                self.controls.push((key, value));
                true
            }
        }
    }
}

/// The parts between separators that are not inside parentheses. `and` and `&&` separate only if
/// the text around them, up to the next commas, has no `or` outside parentheses.
fn split(input: &str) -> Vec<&str> {
    #[derive(PartialEq)]
    enum Mark {
        Comma,
        And,
        Or,
    }
    let bytes = input.as_bytes();
    let is_word = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'\'';
    let mut marks: Vec<(usize, usize, Mark)> = Vec::new();
    let (mut depth, mut i) = (0i64, 0);
    while i < bytes.len() {
        let start = i;
        i += 1;
        let mark = match bytes[start] {
            b'(' => {
                depth += 1;
                None
            }
            b')' => {
                depth -= 1;
                None
            }
            b',' | b';' => Some(Mark::Comma),
            b @ (b'&' | b'|') if bytes.get(i) == Some(&b) => {
                i += 1;
                Some(if b == b'&' { Mark::And } else { Mark::Or })
            }
            b if is_word(b) => {
                while bytes.get(i).is_some_and(|&b| is_word(b)) {
                    i += 1;
                }
                match &input[start..i] {
                    word if word.eq_ignore_ascii_case("and") => Some(Mark::And),
                    word if word.eq_ignore_ascii_case("or") => Some(Mark::Or),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(mark) = mark.filter(|_| depth <= 0) {
            marks.push((start, i, mark));
        }
    }
    marks.push((input.len(), input.len(), Mark::Comma));

    let mut parts = Vec::new();
    let mut from = 0;
    for group in marks.split_inclusive(|m| m.2 == Mark::Comma) {
        let whole = group.iter().any(|m| m.2 == Mark::Or);
        for (start, end, mark) in group {
            if *mark == Mark::Comma || !whole {
                parts.push(&input[from..*start]);
                from = *end;
            }
        }
    }
    parts
}

/// Read `name=123` or `name==123`.
fn setting(part: &str) -> Option<(&str, &str)> {
    let (name, value) = part.split_once('=')?;
    let value = value.strip_prefix('=').unwrap_or(value).trim();
    Some((name.trim(), value))
}

/// Sort the requirements of a query. The error says which one cannot be understood.
pub fn parse(input: &str) -> Result<Query, String> {
    let mut query = Query::default();
    for (i, part) in split(input).into_iter().enumerate() {
        let part = part.trim();
        if part.is_empty() {
            // A comma at the end is a query that is still being typed.
            continue;
        }
        add(&mut query, part).map_err(|error| {
            if i == 0 && !input.contains([',', '&']) && input.contains(' ') && error.contains("after the end") {
                format!("{error}; separate requirements with commas")
            } else {
                format!("'{part}': {error}")
            }
        })?;
    }
    Ok(query)
}

fn add(query: &mut Query, part: &str) -> Result<(), String> {
    if let Some((name, value)) = setting(part) {
        let name = if name == "is_regular" { "regular" } else { name };
        if let Some((_, key, _)) = SETTINGS.iter().find(|(n, _, _)| *n == name) {
            if value != "true" && value != "false" {
                let value: u64 = value.parse().map_err(|_| format!("{name} needs a whole number"))?;
                if query.set(key, value) {
                    return Ok(());
                }
                if *key != "regular" {
                    return Err(format!("{name} is given twice"));
                }
                // Two degrees at once: the contradiction is for the solver to explain.
                query.others.push(Other::Formula(format!("is_regular && max_degree == {value}")));
                return Ok(());
            }
        }
    }
    let part = if part.eq_ignore_ascii_case("triangle-free") { "triangle_free" } else { part };
    let expr = parse_formula(part)?;
    if let BoolExpr::BoolProp(name) = &expr {
        let flag = FLAGS.iter().find(|(_, property)| property == name);
        if flag.is_some_and(|(key, _)| query.set(key, 1)) || name == "is_cubic" && query.set("regular", 3) {
            return Ok(());
        }
    }
    if let BoolExpr::Cmp { op, lhs: NumExpr::Prop(name), rhs: NumExpr::Lit(value) } = &expr {
        let number = NUMBERS.iter().find(|(_, _, property, o)| property == name && o == op);
        // Beyond this a request cannot hold the number, except for `n`, where it says what is wrong.
        let fits = |key: &str| key == "n" || *value <= f64::from(u32::MAX);
        let whole = value.fract() == 0.0 && *value >= 0.0;
        if number.is_some_and(|(key, ..)| whole && fits(key) && query.set(key, *value as u64)) {
            return Ok(());
        }
    }
    query.others.push(match expr {
        BoolExpr::BoolProp(name) => Other::Flag { name, value: true },
        BoolExpr::Not(inner) if matches!(*inner, BoolExpr::BoolProp(_)) => {
            let BoolExpr::BoolProp(name) = *inner else { unreachable!() };
            Other::Flag { name, value: false }
        }
        BoolExpr::Cmp { op, lhs: NumExpr::Prop(name), rhs: NumExpr::Lit(value) } => Other::Number { name, op, value },
        _ => Other::Formula(part.split_whitespace().collect::<Vec<_>>().join(" ")),
    });
    Ok(())
}

/// The query that says the same as a search request, which has lines `key=value` as in
/// [`crate::wasm::wasm_synthesize`].
pub fn write(request: &str) -> String {
    let lines: Vec<(&str, &str)> = request.lines().filter_map(|line| line.split_once('=')).collect();
    let value = |key: &str| lines.iter().find(|(k, _)| *k == key).map(|(_, v)| v.trim()).filter(|v| !v.is_empty());
    let number = |key: &str| {
        let (_, text, ..) = NUMBERS.iter().find(|(k, ..)| *k == key)?;
        value(key).map(|v| format!("{text}{v}"))
    };
    let mut parts: Vec<String> = Vec::new();
    parts.extend(number("n"));
    parts.extend(number("m"));
    parts.extend(value("regular").map(|v| format!("regular={v}")));
    parts.extend(FLAGS.iter().filter(|(key, _)| value(key) == Some("1")).map(|(key, _)| key.to_string()));
    parts.extend(NUMBERS[2..].iter().filter_map(|(key, ..)| number(key)));
    parts.extend(lines.iter().filter(|(k, _)| *k == "formula").map(|(_, v)| v.trim().to_string()));
    for (name, key, default) in SETTINGS {
        let Some(default) = default else { continue };
        parts.extend(value(key).filter(|v| *v != default.to_string()).map(|v| format!("{name}={v}")));
    }
    parts.join(", ")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::props::info::FORMULA_PRESETS;

    fn formulas(input: &str) -> Vec<Other> {
        parse(input).unwrap().others
    }

    #[test]
    fn a_query_fills_the_controls() {
        let q = parse(
            "n = 10, m==15 && regular=3, connected and is_bridgeless, triangle-free, bipartite, girth >= 5, \
             diameter<=3, diam = 2, delta>=1, max_degree <= 4, steps=9000, restarts=2, seed=7,",
        )
        .unwrap();
        assert_eq!(q.others, []);
        let want = [
            ("n", 10), ("m", 15), ("regular", 3), ("connected", 1), ("bridgeless", 1), ("triangle_free", 1),
            ("bipartite", 1), ("girth_min", 5), ("diameter_max", 3), ("diameter_eq", 2), ("min_deg", 1),
            ("max_deg", 4), ("max_iters", 9000), ("restarts", 2), ("seed", 7),
        ];
        assert_eq!(q.controls, want);
        assert_eq!(parse("cubic, n=8").unwrap().control("regular"), Some(3));
        assert_eq!(parse(" , ").unwrap(), Query::default());
    }

    #[test]
    fn everything_else_is_kept_beside_the_controls() {
        let number = |name: &str, op, value| Other::Number { name: name.to_string(), op, value };
        assert_eq!(formulas("chi == 4 && girth == 5"), [
            number("chromatic_number", CmpOp::Eq, 4.0),
            number("girth", CmpOp::Eq, 5.0),
        ]);
        assert_eq!(formulas("num_colorings(3) > 10"), [number("num_colorings(3)", CmpOp::Gt, 10.0)]);
        assert_eq!(formulas("!planar"), [Other::Flag { name: "is_planar".to_string(), value: false }]);
        assert_eq!(formulas("regular"), [Other::Flag { name: "is_regular".to_string(), value: true }]);
        // Commas and connectives inside parentheses belong to the formula.
        let whole = "max(girth, 4) == 4 || (is_planar && cubic)";
        assert_eq!(formulas(&format!("{whole}, n=5")), [Other::Formula(whole.to_string())]);
        // `or` binds weaker than `and`, so nothing may be taken out of this one.
        let mixed = "connected && girth >= 5 or bipartite";
        assert_eq!(formulas(mixed), [Other::Formula(mixed.to_string())]);
        assert_eq!(parse(mixed).unwrap().controls, []);
    }

    #[test]
    fn a_second_value_is_not_lost() {
        let q = parse("n=10, girth>=5, girth>=7, n=12, regular=3, regular=4").unwrap();
        assert_eq!((q.control("n"), q.control("girth_min"), q.control("regular")), (Some(10), Some(5), Some(3)));
        assert_eq!(q.others.len(), 3);
        assert!(parse("seed=1, seed=2").is_err());
    }

    #[test]
    fn mistakes_name_the_part() {
        assert!(parse("n=10, gith >= 5").unwrap_err().starts_with("'gith >= 5': "));
        assert!(parse("n=10, girth").unwrap_err().contains("is a number, not a condition"));
        assert!(parse("n=10, regular=x").unwrap_err().contains("whole number"));
        assert!(parse("connected bipartite").unwrap_err().contains("commas"));
        assert!(parse("n=10, (girth >= 5").is_err());
        assert!(parse("n=10, é").is_err());
    }

    #[test]
    fn writing_and_reading_agree() {
        let request = "n=10\nm=15\nregular=3\nconnected=1\nbridgeless=0\ntriangle_free=1\nbipartite=0\ngirth_min=5\n\
                       diameter_eq=2\nmax_deg=4\nmax_iters=6000\nrestarts=3\nseed=7\nformula=size == 15 || is_planar";
        let text = write(request);
        assert_eq!(
            text,
            "n=10, m=15, regular=3, connected, triangle_free, girth>=5, diameter=2, max_degree<=4, \
             size == 15 || is_planar, seed=7"
        );
        let q = parse(&text).unwrap();
        for (key, value) in &q.controls {
            assert!(request.lines().any(|line| line == format!("{key}={value}")), "{key}={value}");
        }
        assert_eq!(q.controls.len(), 9);
        assert_eq!(q.others, [Other::Formula("size == 15 || is_planar".to_string())]);
        for preset in FORMULA_PRESETS {
            assert!(parse(preset.formula).is_ok(), "{}", preset.formula);
        }
    }
}
