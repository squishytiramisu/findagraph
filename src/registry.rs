//! Unified registry over all 121 graph properties in `findagraph`.
//!
//! Combines:
//! - `props_structural` (`STRUCTURAL_PROPERTIES`, 51 properties)
//! - `props_spectral_chem` (`SPECTRAL_CHEM_PROPERTIES`, 36 properties)
//! - `props_hard` (`HARD_PROPERTIES`, 34 properties)

use crate::bits::Bits;
use crate::graph::{BitGraph, Graph};
use crate::props_hard::{eval_hard_bool, eval_hard_num, HARD_PROPERTIES};
use crate::props_spectral_chem::{
    eval_spectral_chem_bool, eval_spectral_chem_num, SPECTRAL_CHEM_PROPERTIES,
};
use crate::props_structural::{
    eval_structural_bool, eval_structural_num, STRUCTURAL_PROPERTIES,
};

/// Whether a registered property produces a numeric (`f64`) or boolean (`bool`) value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PropertyKind {
    Numeric,
    Boolean,
}

/// Returns all 121 unique property names in deterministic category order.
pub fn all_properties() -> Vec<&'static str> {
    let mut out = Vec::with_capacity(
        STRUCTURAL_PROPERTIES.len() + SPECTRAL_CHEM_PROPERTIES.len() + HARD_PROPERTIES.len(),
    );
    out.extend_from_slice(STRUCTURAL_PROPERTIES);
    out.extend_from_slice(SPECTRAL_CHEM_PROPERTIES);
    out.extend_from_slice(HARD_PROPERTIES);
    out
}

/// Returns all registered properties grouped by category.
pub fn list_by_category() -> Vec<(&'static str, &'static [&'static str])> {
    vec![
        ("structural", STRUCTURAL_PROPERTIES),
        ("spectral_chem", SPECTRAL_CHEM_PROPERTIES),
        ("hard", HARD_PROPERTIES),
    ]
}

/// Returns `true` if `name` is registered in any property module.
pub fn is_known(name: &str) -> bool {
    STRUCTURAL_PROPERTIES.contains(&name)
        || SPECTRAL_CHEM_PROPERTIES.contains(&name)
        || HARD_PROPERTIES.contains(&name)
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
}

/// Evaluate a boolean property by name across all registered modules.
pub fn eval_bool<B: Bits>(g: &Graph<B>, name: &str) -> Option<bool> {
    eval_structural_bool(g, name)
        .or_else(|| eval_spectral_chem_bool(g, name))
        .or_else(|| eval_hard_bool(g, name))
}

#[cfg(test)]
mod tests {
    use super::*;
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
    fn registry_has_121_unique_properties() {
        let all = all_properties();
        assert_eq!(all.len(), 121);
        let uniq: HashSet<&str> = all.iter().copied().collect();
        assert_eq!(uniq.len(), 121, "duplicate property names in registry");

        let cats = list_by_category();
        assert_eq!(cats.len(), 3);
        let cat_total: usize = cats.iter().map(|(_, ps)| ps.len()).sum();
        assert_eq!(cat_total, 121);

        assert!(is_known("wiener_index"));
        assert!(is_known("spectral_gap"));
        assert!(is_known("is_snark"));
        assert!(!is_known("does_not_exist"));
        assert_eq!(property_kind("wiener_index"), Some(PropertyKind::Numeric));
        assert_eq!(property_kind("is_snark"), Some(PropertyKind::Boolean));
        assert_eq!(property_kind("does_not_exist"), None);
    }

    #[test]
    fn every_property_dispatches_exclusively_on_standard_graphs() {
        let all = all_properties();
        for (label, g) in [("K4", k4()), ("C5", c5()), ("Petersen", petersen())] {
            for &prop in &all {
                let n = eval_num(&g, prop);
                let b = eval_bool(&g, prop);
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
