//! Parameters as data: one table per module, and the names that apply them.

use super::functor::{named_graph, Functor};
use super::structure::{Kind, Structure};

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Value {
    Num(f64),
    Flag(bool),
    /// The parameter has no value on this structure, by its definition.
    Undefined,
    /// It has a value, but finding it needs more memory than there is.
    TooLarge,
}

impl From<super::fold::TooLarge> for Value {
    fn from(_: super::fold::TooLarge) -> Self {
        Value::TooLarge
    }
}

/// An argument of a parameter, such as the 3 in `num_colorings(3)`.
#[derive(Clone, Debug, PartialEq)]
pub enum Arg {
    Num(f64),
    /// Name and value of a pattern graph.
    Graph(String, Structure),
}

/// What a parameter accepts as one argument.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Accepts {
    /// A whole number in this range.
    Whole { name: &'static str, min: i64, max: i64 },
    /// A real number in this range.
    Real { name: &'static str, min: f64, max: f64 },
    /// A graph that [`named_graph`] knows.
    Pattern { name: &'static str },
}

/// Rough cost on a graph with 24 vertices, which decides how searches use the parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cost {
    /// Below about 1 ms. Evaluated at every step of a search.
    Low,
    /// Evaluated only once all cheaper requirements hold.
    High,
}

/// One parameter that the engine evaluates.
pub struct Parameter {
    pub name: &'static str,
    /// Number in `docs/graph-parameters.md`.
    pub number: u16,
    pub kind: Kind,
    pub label: &'static str,
    /// Heading that the parameter is listed under.
    pub group: &'static str,
    pub description: &'static str,
    pub accepts: &'static [Accepts],
    /// Arguments shown by default, in parentheses. Empty if there are no arguments.
    pub example: &'static str,
    pub boolean: bool,
    pub cost: Cost,
    pub eval: fn(&Structure, &[Arg]) -> Value,
}

/// A parameter applied to arguments and to a construction of the graph, such as
/// `num_colorings(square(G),3)`. `chromatic_number(line(G))` works for every simple-graph property.
#[derive(Clone, Debug, PartialEq)]
pub struct Applied {
    pub base: String,
    /// Constructions, innermost first.
    pub functors: Vec<Functor>,
    pub args: Vec<Arg>,
}

impl std::fmt::Display for Applied {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.base)?;
        let mut parts = Vec::new();
        if !self.functors.is_empty() {
            let graph = self.functors.iter().fold("G".to_string(), |g, f| format!("{}({g})", f.name()));
            parts.push(graph);
        }
        parts.extend(self.args.iter().map(|a| match a {
            Arg::Num(x) => x.to_string(),
            Arg::Graph(name, _) => name.clone(),
        }));
        if parts.is_empty() { Ok(()) } else { write!(f, "({})", parts.join(",")) }
    }
}

impl Applied {
    /// Parse `name`, `name(G)`, `name(3)`, `name(line(G),C5)`. Checks the form only; whether the
    /// parameter exists and accepts the arguments is [`check_args`]'s question.
    pub fn parse(text: &str) -> Result<Applied, String> {
        let text = text.trim();
        let Some((base, rest)) = text.split_once('(') else {
            return Ok(Applied { base: text.to_string(), functors: Vec::new(), args: Vec::new() });
        };
        let inner = rest.strip_suffix(')').ok_or_else(|| format!("expected ')' at the end of '{text}'"))?;
        let mut out = Applied { base: base.trim().to_string(), functors: Vec::new(), args: Vec::new() };
        for (i, part) in inner.split(',').map(str::trim).enumerate() {
            if let Ok(x) = part.parse::<f64>() {
                if !x.is_finite() || part.contains(|c: char| c.is_ascii_alphabetic() && !matches!(c, 'e' | 'E')) {
                    return Err(format!("'{part}' is not a number or a graph"));
                }
                out.args.push(Arg::Num(if x == 0.0 { 0.0 } else { x }));
            } else if let Some(g) = named_graph(part) {
                out.args.push(Arg::Graph(part.to_string(), g));
            } else if i == 0 {
                out.functors = parse_construction(part)?;
            } else {
                return Err(format!("'{part}' is not a number or a graph like C5, K4, P3, K3_3 or Petersen"));
            }
        }
        Ok(out)
    }

    /// The structure that the parameter is evaluated on.
    pub fn transform(&self, g: &Structure) -> Option<Structure> {
        self.functors.iter().try_fold(g.clone(), |g, f| f.apply(&g))
    }
}

/// `line(square(G))` as `[Square, Line]`.
fn parse_construction(text: &str) -> Result<Vec<Functor>, String> {
    let mut rest = text;
    let mut out = Vec::new();
    while rest != "G" {
        let (name, inner) = rest
            .split_once('(')
            .and_then(|(name, inner)| Some((name.trim(), inner.strip_suffix(')')?.trim())))
            .ok_or_else(|| format!("'{rest}' is not a number or a graph; G is the graph itself"))?;
        out.push(Functor::from_name(name).ok_or_else(|| {
            let known: Vec<&str> = super::functor::FUNCTORS.iter().map(|f| f.0).collect();
            format!("unknown graph construction '{name}'; use one of {}", known.join(", "))
        })?);
        rest = inner;
    }
    out.reverse();
    Ok(out)
}

/// Check arguments against what a parameter accepts.
pub fn check_args(name: &str, accepts: &[Accepts], args: &[Arg]) -> Result<(), String> {
    if accepts.len() != args.len() {
        return Err(match accepts.len() {
            0 => format!("'{name}' takes no arguments"),
            k => format!("'{name}' needs {k} argument(s), got {}", args.len()),
        });
    }
    for (want, arg) in accepts.iter().zip(args) {
        let error = match (*want, arg) {
            (Accepts::Whole { name: a, min, max }, Arg::Num(x)) => {
                (x.fract() != 0.0 || *x < min as f64 || *x > max as f64)
                    .then(|| format!("{a} must be a whole number from {min} to {max}"))
            }
            (Accepts::Real { name: a, min, max }, Arg::Num(x)) => {
                (*x < min || *x > max).then(|| format!("{a} must be from {min} to {max}"))
            }
            (Accepts::Pattern { .. }, Arg::Graph(..)) => None,
            (Accepts::Pattern { name: a }, Arg::Num(_)) => {
                Some(format!("{a} must be a graph like C5, K4, P3, K3_3 or Petersen"))
            }
            (Accepts::Whole { name: a, .. } | Accepts::Real { name: a, .. }, Arg::Graph(..)) => {
                Some(format!("{a} must be a number"))
            }
        };
        if let Some(e) = error {
            return Err(format!("in '{name}', {e}"));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn applied_names_round_trip() {
        for (text, canonical) in [
            ("order", "order"),
            ("order(G)", "order"),
            ("num_colorings( 3 )", "num_colorings(3)"),
            ("tutte(line(square( G )), 1, -2.50)", "tutte(line(square(G)),1,-2.5)"),
            ("homs_to(C5)", "homs_to(C5)"),
        ] {
            let a = Applied::parse(text).unwrap();
            assert_eq!(a.to_string(), canonical);
            assert_eq!(Applied::parse(canonical).unwrap(), a);
        }
        for bad in ["f(", "f(x)", "f(G,G)", "f(roots(G))", "f(line(G)", "f()", "f(inf)", "f(nan)"] {
            assert!(Applied::parse(bad).is_err(), "{bad}");
        }
    }
}
