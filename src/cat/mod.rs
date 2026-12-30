//! A compositional engine for graph parameters.
//!
//! A graph is a composite of three generators (open a vertex, attach a cell, close a vertex), a
//! parameter is an algebra that gives each generator a meaning, and a semiring says what is asked
//! of the solutions: how many, how good, or whether any. The three vary independently, so adding
//! one algebra adds a count, an optimum, a polynomial and a certificate for every kind of graph.
//! `docs/categorical-engine.md` explains the mathematics and what is proved about it.

pub mod cycle_closure;
pub mod exact;
pub mod fold;
pub mod functor;
pub mod kind_search;
pub mod kinds;
pub mod local;
pub mod minimum;
pub mod multipole;
pub mod multipole_closure;
pub mod multipole_reduce;
pub mod parameter;
pub mod partition;
pub mod paths;
pub mod relax;
pub mod semiring;
pub mod structure;
pub mod subsets;
pub mod term;
pub mod triangles;
pub mod width;

use crate::bits::Bits;
use crate::graph::Graph;
use crate::registry::{eval_bool, eval_num, module_properties, resolve, PropertyKind};
use crate::with_row_type;
use parameter::{check_args, Applied, Cost, Parameter, Value};
use std::sync::OnceLock;
use structure::{Kind, Structure};

/// The tables of all modules that define parameters.
const TABLES: &[&[Parameter]] = &[
    local::PARAMETERS,
    partition::PARAMETERS,
    paths::PARAMETERS,
    width::PARAMETERS,
    minimum::PARAMETERS,
    triangles::PARAMETERS,
    relax::PARAMETERS,
    kinds::PARAMETERS,
];

pub fn parameters() -> impl Iterator<Item = &'static Parameter> {
    TABLES.iter().copied().flatten()
}

pub fn find(kind: Kind, name: &str) -> Option<&'static Parameter> {
    parameters().find(|p| p.kind == kind && p.name == name)
}

/// The name under which a parameter is listed, with its example arguments.
pub fn listed_name(p: &Parameter) -> String {
    if p.example.is_empty() { p.name.to_string() } else { format!("{}({})", p.name, p.example) }
}

/// [`listed_name`] of every parameter of simple graphs, in table order.
pub fn simple_names() -> &'static [&'static str] {
    static NAMES: OnceLock<Vec<&'static str>> = OnceLock::new();
    NAMES.get_or_init(|| {
        parameters()
            .filter(|p| p.kind == Kind::Simple)
            .map(|p| if p.example.is_empty() { p.name } else { &*listed_name(p).leak() })
            .collect()
    })
}

/// Evaluate a parameter from the tables on a structure of its kind. `None` if there is no such
/// parameter or it does not accept the arguments.
pub fn evaluate(s: &Structure, applied: &Applied) -> Option<Value> {
    let p = find(s.kind, &applied.base)?;
    check_args(p.name, p.accepts, &applied.args).ok()?;
    evaluate_parameter(p, s, applied)
}

/// [`evaluate`] once the parameter is found and its arguments are checked.
pub(crate) fn evaluate_parameter(p: &Parameter, s: &Structure, applied: &Applied) -> Option<Value> {
    if applied.functors.is_empty() {
        return Some((p.eval)(s, &applied.args));
    }
    if s.kind != Kind::Simple {
        return None;
    }
    Some(match applied.transform(s) {
        Some(t) => (p.eval)(&t, &applied.args),
        None => Value::TooLarge,
    })
}

/// [`evaluate`] for a simple graph and a name such as `num_colorings(line(G),3)`.
pub fn evaluate_graph<B: Bits>(g: &Graph<B>, name: &str) -> Option<Value> {
    let applied = Applied::parse(name).ok()?;
    find(Kind::Simple, &applied.base)?;
    evaluate(&Structure::from_graph(g), &applied)
}

/// Whether `name`, without arguments, names a property of this kind of graph.
pub fn is_name(kind: Kind, name: &str) -> bool {
    find(kind, name).is_some() || find(Kind::Simple, name).is_some() || module_properties().any(|p| p == name)
}

/// Look up a property of a kind of graph: one of its own, or any property of simple graphs, which
/// then applies to the underlying simple graph.
pub fn resolve_for(kind: Kind, name: &str) -> Result<(String, PropertyKind), String> {
    if kind == Kind::Simple {
        return resolve(name);
    }
    let applied = Applied::parse(name)?;
    let Some(p) = find(kind, &applied.base) else {
        return resolve(name).map_err(|e| format!("{e} for {} graphs", kind.name()));
    };
    if !applied.functors.is_empty() {
        return Err(format!("'{}' of a {} graph cannot be applied to a construction", p.name, kind.name()));
    }
    check_args(p.name, p.accepts, &applied.args)?;
    Ok((applied.to_string(), if p.boolean { PropertyKind::Boolean } else { PropertyKind::Numeric }))
}

fn own_value(s: &Structure, name: &str) -> Option<Value> {
    let applied = Applied::parse(name).ok()?;
    find(s.kind, &applied.base)?;
    evaluate(s, &applied)
}

/// Value of a numeric property as [`resolve_for`] understands it.
pub fn structure_num(s: &Structure, name: &str) -> Option<f64> {
    match own_value(s, name) {
        Some(Value::Num(x)) => Some(x),
        Some(_) => None,
        None => with_row_type!(s.n, B => eval_num(&s.underlying().to_graph::<B>(), name)),
    }
}

/// Value of a true-or-false property as [`resolve_for`] understands it.
pub fn structure_flag(s: &Structure, name: &str) -> Option<bool> {
    match own_value(s, name) {
        Some(Value::Flag(x)) => Some(x),
        Some(_) => None,
        None => with_row_type!(s.n, B => eval_bool(&s.underlying().to_graph::<B>(), name)),
    }
}

/// Whether a search should evaluate this simple-graph parameter only once all else holds.
pub fn is_costly(name: &str) -> bool {
    let base = name.split_once('(').map_or(name, |(base, _)| base);
    find(Kind::Simple, base).is_some_and(|p| p.cost == Cost::High)
}
