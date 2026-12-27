//! Unified registry over the graph properties of `findagraph`.
//!
//! Each `props_*` module holds one category: its property names, and evaluators for them.

use crate::bits::Bits;
use crate::cat::functor::Functor;
use crate::cat::parameter::{check_args, Applied, Value};
use crate::cat::structure::{Kind, Structure};
use crate::cat;
use crate::graph::{BitGraph, Graph};
use crate::props_classes::{eval_classes_bool, eval_classes_num, CLASSES_PROPERTIES};
use crate::props_hard::{eval_hard_bool, eval_hard_num, HARD_PROPERTIES};
use crate::props_network::{eval_network_num, NETWORK_PROPERTIES};
use crate::props_optimization::{eval_optimization_num, OPTIMIZATION_PROPERTIES};
use crate::props_spectral_chem::{
    eval_spectral_chem_bool, eval_spectral_chem_num, SPECTRAL_CHEM_PROPERTIES,
};
use crate::props_structural::{
    eval_structural_bool, eval_structural_num, STRUCTURAL_PROPERTIES,
};
use crate::props_symmetry::{eval_symmetry_bool, eval_symmetry_num, SYMMETRY_PROPERTIES};
use crate::with_row_type;

/// Categories and their property names, in the order they are listed.
const CATEGORIES: &[(&str, &[&str])] = &[
    ("structural", STRUCTURAL_PROPERTIES),
    ("spectral_chem", SPECTRAL_CHEM_PROPERTIES),
    ("hard", HARD_PROPERTIES),
    ("network", NETWORK_PROPERTIES),
    ("symmetry", SYMMETRY_PROPERTIES),
    ("optimization", OPTIMIZATION_PROPERTIES),
    ("classes", CLASSES_PROPERTIES),
];

/// Whether a registered property produces a numeric (`f64`) or boolean (`bool`) value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PropertyKind {
    Numeric,
    Boolean,
}

/// Returns all unique property names in deterministic category order.
pub fn all_properties() -> Vec<&'static str> {
    list_by_category().iter().flat_map(|(_, names)| names.iter().copied()).collect()
}

/// The properties of the `props_*` modules, without those of the compositional engine.
pub fn module_properties() -> impl Iterator<Item = &'static str> {
    CATEGORIES.iter().flat_map(|(_, names)| names.iter().copied())
}

/// Returns all registered properties grouped by category.
pub fn list_by_category() -> Vec<(&'static str, &'static [&'static str])> {
    CATEGORIES.iter().copied().chain([("compositional", cat::simple_names())]).collect()
}

/// Returns `true` if `name` is a property, possibly applied to arguments or to a construction.
pub fn is_known(name: &str) -> bool {
    property_kind(name).is_some()
}

/// Returns the [`PropertyKind`] of a property, or `None` if unknown.
pub fn property_kind(name: &str) -> Option<PropertyKind> {
    Some(resolve(name).ok()?.1)
}

/// The kind of a property that one of the `props_*` modules evaluates.
fn module_kind(name: &str) -> Option<PropertyKind> {
    if !CATEGORIES.iter().any(|(_, names)| names.contains(&name)) {
        return None;
    }
    let probe = BitGraph::empty(1);
    Some(if module_bool(&probe, name).is_some() { PropertyKind::Boolean } else { PropertyKind::Numeric })
}

/// Look up a property by name, or by name with arguments such as `num_colorings(3)` or
/// `chromatic_number(line(G))`. Returns its canonical spelling and kind.
pub fn resolve(name: &str) -> Result<(String, PropertyKind), String> {
    let applied = Applied::parse(name)?;
    let kind = if let Some(kind) = module_kind(&applied.base) {
        check_args(&applied.base, &[], &applied.args)?;
        kind
    } else if let Some(p) = cat::find(Kind::Simple, &applied.base) {
        check_args(p.name, p.accepts, &applied.args)?;
        if p.boolean { PropertyKind::Boolean } else { PropertyKind::Numeric }
    } else {
        return Err(format!("unknown property '{}'", applied.base));
    };
    Ok((applied.to_string(), kind))
}

/// Call `f` on `g` after applying `functors`. `None` if the result has too many vertices or edges.
fn on_construction<B: Bits, T>(
    g: &Graph<B>,
    functors: &[Functor],
    f: impl Fn(&dyn PropertySource) -> Option<T>,
) -> Option<T> {
    let mut s = Structure::from_graph(g);
    for functor in functors {
        s = functor.apply(&s)?;
    }
    crate::graph::check_vertex_count(s.n).ok()?;
    with_row_type!(s.n, C => f(&s.to_graph::<C>()))
}

/// The `props_*` modules on a graph of any row width.
trait PropertySource {
    fn num(&self, name: &str) -> Option<f64>;
    fn flag(&self, name: &str) -> Option<bool>;
}

impl<B: Bits> PropertySource for Graph<B> {
    fn num(&self, name: &str) -> Option<f64> {
        module_num(self, name)
    }
    fn flag(&self, name: &str) -> Option<bool> {
        module_bool(self, name)
    }
}

/// Evaluate a numeric property by name. `None` if it is unknown, not numeric, undefined on `g`, or
/// too large to compute.
pub fn eval_num<B: Bits>(g: &Graph<B>, name: &str) -> Option<f64> {
    if let Some(x) = module_num(g, name) {
        return Some(x);
    }
    match cat::evaluate_graph(g, name) {
        Some(Value::Num(x)) => return Some(x),
        Some(_) => return None,
        None => {}
    }
    let applied = Applied::parse(name).ok().filter(|a| !a.functors.is_empty() && a.args.is_empty())?;
    on_construction(g, &applied.functors, |h| h.num(&applied.base))
}

/// Evaluate a boolean property by name. `None` as for [`eval_num`].
pub fn eval_bool<B: Bits>(g: &Graph<B>, name: &str) -> Option<bool> {
    if let Some(x) = module_bool(g, name) {
        return Some(x);
    }
    match cat::evaluate_graph(g, name) {
        Some(Value::Flag(x)) => return Some(x),
        Some(_) => return None,
        None => {}
    }
    let applied = Applied::parse(name).ok().filter(|a| !a.functors.is_empty() && a.args.is_empty())?;
    on_construction(g, &applied.functors, |h| h.flag(&applied.base))
}

fn module_num<B: Bits>(g: &Graph<B>, name: &str) -> Option<f64> {
    eval_structural_num(g, name)
        .or_else(|| eval_spectral_chem_num(g, name))
        .or_else(|| eval_hard_num(g, name))
        .or_else(|| eval_network_num(g, name))
        .or_else(|| eval_symmetry_num(g, name))
        .or_else(|| eval_optimization_num(g, name))
        .or_else(|| eval_classes_num(g, name))
}

fn module_bool<B: Bits>(g: &Graph<B>, name: &str) -> Option<bool> {
    eval_structural_bool(g, name)
        .or_else(|| eval_spectral_chem_bool(g, name))
        .or_else(|| eval_hard_bool(g, name))
        .or_else(|| eval_symmetry_bool(g, name))
        .or_else(|| eval_classes_bool(g, name))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::property_info::property_info;
    use std::collections::HashSet;

    fn k4() -> BitGraph {
        let mut g = BitGraph::empty(4);
        for u in 0..4 {
            for v in (u + 1)..4 {
                g.add_edge(u, v);
            }
        }
        g
    }

    fn c5() -> BitGraph {
        let mut g = BitGraph::empty(5);
        for u in 0..5 {
            g.add_edge(u, (u + 1) % 5);
        }
        g
    }

    fn petersen() -> BitGraph {
        let mut g = BitGraph::empty(10);
        for i in 0..5 {
            g.add_edge(i, (i + 1) % 5);
            g.add_edge(5 + i, 5 + (i + 2) % 5);
            g.add_edge(i, 5 + i);
        }
        g
    }

    #[test]
    fn registry_has_unique_known_properties() {
        let all = all_properties();
        let uniq: HashSet<&str> = all.iter().copied().collect();
        assert_eq!(uniq.len(), all.len(), "duplicate property names in registry");

        assert!(is_known("wiener_index"));
        assert!(is_known("spectral_gap"));
        assert!(is_known("is_snark"));
        assert!(!is_known("does_not_exist"));
        assert_eq!(property_kind("wiener_index"), Some(PropertyKind::Numeric));
        assert_eq!(property_kind("is_snark"), Some(PropertyKind::Boolean));
        assert_eq!(property_kind("does_not_exist"), None);
        assert_eq!(resolve("chromatic_number( line(G) )").unwrap().0, "chromatic_number(line(G))");
        assert!(resolve("chromatic_number(3)").is_err());
    }

    #[test]
    fn properties_apply_to_constructions() {
        assert_eq!(eval_num(&petersen(), "chromatic_number(line(G))"), eval_num(&petersen(), "chromatic_index"));
        assert_eq!(eval_num(&c5(), "clique_number(square(G))"), Some(5.0));
        assert_eq!(eval_bool(&c5(), "is_bipartite(double_cover(G))"), Some(true));
        assert_eq!(eval_num(&c5(), "num_independent_sets(complement(G))"), Some(11.0));
    }

    #[test]
    fn every_property_is_described_once() {
        let mut described: Vec<&str> = property_info().map(|info| info.name).collect();
        let mut registered = all_properties();
        described.sort_unstable();
        registered.sort_unstable();
        assert_eq!(described, registered);
    }

    #[test]
    fn every_property_dispatches_exclusively_on_standard_graphs() {
        let all = all_properties();
        for (label, g) in [("K4", k4()), ("C5", c5()), ("Petersen", petersen())] {
            for &prop in &all {
                let n = eval_num(&g, prop);
                let b = eval_bool(&g, prop);
                // Undefined on some of these graphs: they are regular, or complete, or small.
                if n.is_none() && b.is_none() {
                    assert!(
                        prop == "assortativity" || cat::evaluate_graph(&g, prop) == Some(Value::Undefined),
                        "{label}: property '{prop}' has no value"
                    );
                    continue;
                }
                assert!(
                    n.is_some() ^ b.is_some(),
                    "{label}: property '{prop}' returned num={n:?}, bool={b:?}"
                );
                let expected_kind = if n.is_some() {
                    PropertyKind::Numeric
                } else {
                    PropertyKind::Boolean
                };
                assert_eq!(
                    property_kind(prop),
                    Some(expected_kind),
                    "{label}: property_kind mismatch for '{prop}'"
                );
            }
        }
    }
}
