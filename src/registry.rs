//! Unified registry over the graph properties of `findagraph`.
//!
//! Each `props_*` module holds one category: its property names, and evaluators for them.

use crate::bits::Bits;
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
    CATEGORIES.iter().flat_map(|(_, names)| names.iter().copied()).collect()
}

/// Returns all registered properties grouped by category.
pub fn list_by_category() -> Vec<(&'static str, &'static [&'static str])> {
    CATEGORIES.to_vec()
}

/// Returns `true` if `name` is registered in any property module.
pub fn is_known(name: &str) -> bool {
    CATEGORIES.iter().any(|(_, names)| names.contains(&name))
}

/// Returns the [`PropertyKind`] of a registered property, or `None` if unknown.
pub fn property_kind(name: &str) -> Option<PropertyKind> {
    if !is_known(name) {
        return None;
    }
    let probe = BitGraph::empty(1);
    if eval_bool(&probe, name).is_some() {
        Some(PropertyKind::Boolean)
    } else {
        Some(PropertyKind::Numeric)
    }
}

/// Evaluate a numeric property by name across all registered modules.
pub fn eval_num<B: Bits>(g: &Graph<B>, name: &str) -> Option<f64> {
    eval_structural_num(g, name)
        .or_else(|| eval_spectral_chem_num(g, name))
        .or_else(|| eval_hard_num(g, name))
        .or_else(|| eval_network_num(g, name))
        .or_else(|| eval_symmetry_num(g, name))
        .or_else(|| eval_optimization_num(g, name))
        .or_else(|| eval_classes_num(g, name))
}

/// Evaluate a boolean property by name across all registered modules.
pub fn eval_bool<B: Bits>(g: &Graph<B>, name: &str) -> Option<bool> {
    eval_structural_bool(g, name)
        .or_else(|| eval_spectral_chem_bool(g, name))
        .or_else(|| eval_hard_bool(g, name))
        .or_else(|| eval_symmetry_bool(g, name))
        .or_else(|| eval_classes_bool(g, name))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::property_info::PROPERTY_INFO;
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
    }

    #[test]
    fn every_property_is_described_once() {
        let mut described: Vec<&str> = PROPERTY_INFO.iter().map(|info| info.name).collect();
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
                // These graphs are regular, so the correlation of degrees is undefined.
                if prop == "assortativity" {
                    assert_eq!((n, b), (None, None), "{label}");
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
