//! Symmetry: automorphism group order, orbits, transitivity and the fixing number.
//!
//! Twins are collapsed first ([`twins`]), then the group of the remaining core is found by
//! individualisation and refinement ([`partition`], [`group`]). Orbits of pairs are counted as
//! orbits of the group that fixes one vertex, which needs no table of all pairs.

mod fixing;
mod group;
mod partition;
mod twins;

use crate::graph::bits::Bits;
use crate::graph::Graph;
use group::{Goal, Group, Orbits};
use partition::{Partition, Trace};
use twins::{collapse, Core};

/// Index of a vertex or position, or a number of vertices. Large graphs need long lists of these.
type V = u16;
const _: () = assert!(crate::graph::bits::MAX_CAPACITY < V::MAX as usize);

/// Names of the properties in this module.
pub const SYMMETRY_PROPERTIES: &[&str] = &[
    "automorphism_group_order",
    "num_vertex_orbits",
    "num_edge_orbits",
    "fixing_number",
    "is_asymmetric",
    "is_vertex_transitive",
    "is_edge_transitive",
    "is_arc_transitive",
    "is_distance_transitive",
];

/// Evaluate a numeric property of this module. `None` if the name is unknown.
pub fn eval_symmetry_num<B: Bits>(g: &Graph<B>, name: &str) -> Option<f64> {
    match name {
        "automorphism_group_order" => Some(group_order(g)),
        "num_vertex_orbits" => Some(num_vertex_orbits(g) as f64),
        "num_edge_orbits" => Some(num_edge_orbits(g) as f64),
        "fixing_number" => Some(fixing::fixing_number(&collapse(g)) as f64),
        _ => None,
    }
}

/// Evaluate a yes/no property of this module. `None` if the name is unknown.
pub fn eval_symmetry_bool<B: Bits>(g: &Graph<B>, name: &str) -> Option<bool> {
    match name {
        "is_asymmetric" => Some(is_asymmetric(g)),
        "is_vertex_transitive" => Some(is_vertex_transitive(g)),
        "is_edge_transitive" => Some(is_edge_transitive(g)),
        "is_arc_transitive" => Some(is_arc_transitive(g)),
        "is_distance_transitive" => Some(is_distance_transitive(g)),
        _ => None,
    }
}

/// The coarsest equitable partition of the core that respects the units.
fn partition_of(core: &Core) -> Partition<'_> {
    Partition::new(core, |v| core.units[v].colour)
}

fn whole_group(part: &mut Partition, goal: Goal) -> Group {
    Group::new(part, &[(0, part.order.len() as V)], goal)
}

fn group_order<B: Bits>(g: &Graph<B>) -> f64 {
    let core = collapse(g);
    let group = whole_group(&mut partition_of(&core), Goal::Group);
    rounded_product(core.factors.iter().chain(&group.factors).copied())
}

/// Exact product of positive factors, rounded once to the nearest `f64`; infinite if too large.
fn rounded_product(factors: impl Iterator<Item = usize>) -> f64 {
    // Little-endian. Past the range of `f64` further factors make no difference.
    let mut limbs = vec![1u32];
    for f in factors {
        let mut carry = 0u64;
        for limb in &mut limbs {
            carry += u64::from(*limb) * f as u64;
            *limb = carry as u32;
            carry >>= 32;
        }
        if carry > 0 {
            limbs.push(carry as u32);
        }
        if limbs.len() > 33 {
            return f64::INFINITY;
        }
    }
    let (low, top) = limbs.split_at(limbs.len().saturating_sub(4));
    let mut lead = top.iter().rev().fold(0u128, |x, &limb| x << 32 | u128::from(limb));
    // With four full limbs the last bit is far below the rounding position, so it can stand for
    // everything that was cut off.
    lead |= u128::from(low.iter().any(|&limb| limb != 0));
    lead as f64 * 2f64.powi(32 * low.len() as i32)
}

fn num_vertex_orbits<B: Bits>(g: &Graph<B>) -> usize {
    let core = collapse(g);
    let mut group = whole_group(&mut partition_of(&core), Goal::Group);
    (0..core.n()).filter(|&v| group.orbits.find(v) == v).count()
}

fn num_edge_orbits<B: Bits>(g: &Graph<B>) -> usize {
    let core = collapse(g);
    let mut group = whole_group(&mut partition_of(&core), Goal::Generators);
    let inside: usize = (0..core.n())
        .filter(|&v| group.orbits.find(v) == v)
        .map(|v| core.units[v].edge_orbits)
        .sum();

    let mut count = core.slots() / 2;
    if !group.generators.is_empty() {
        let mut edges = Orbits::new(core.slots());
        let mut image: Vec<V> = (0..core.n()).map(|v| v as V).collect();
        for generator in &group.generators {
            for &(x, y) in generator {
                image[x as usize] = y;
            }
            for &(x, y) in generator {
                for &w in core.nbrs(x as usize) {
                    let to = core.edge_slot(y as usize, image[w as usize] as usize);
                    if edges.union(core.edge_slot(x as usize, w as usize), to).is_some() {
                        count -= 1;
                    }
                }
            }
            for &(x, _) in generator {
                image[x as usize] = x;
            }
        }
    }
    inside + count
}

fn is_asymmetric<B: Bits>(g: &Graph<B>) -> bool {
    let core = collapse(g);
    core.factors.is_empty()
        && !whole_group(&mut partition_of(&core), Goal::AnyAutomorphism).stopped
}

fn is_vertex_transitive<B: Bits>(g: &Graph<B>) -> bool {
    is_regular(g) && {
        let core = collapse(g);
        core.n() == 0 || is_single_orbit(&core)
    }
}

fn is_regular<B: Bits>(g: &Graph<B>) -> bool {
    (1..g.n()).all(|v| g.degree(v) == g.degree(0))
}

/// Whether the core vertices form one orbit.
fn is_single_orbit(core: &Core) -> bool {
    let mut part = partition_of(core);
    part.num_cells() == 1 && !whole_group(&mut part, Goal::CellsAreOrbits).stopped
}

fn is_edge_transitive<B: Bits>(g: &Graph<B>) -> bool {
    let degrees = g.degrees();
    let mut ends = None;
    for (u, &degree) in degrees.iter().enumerate() {
        let mut rest = g.row(u);
        while rest != B::ZERO {
            let other = degrees[rest.trailing_zeros() as usize];
            let pair = (degree.min(other), degree.max(other));
            if *ends.get_or_insert(pair) != pair {
                return false;
            }
            rest.clear_lowest();
        }
    }
    num_edge_orbits(g) <= 1
}

fn is_arc_transitive<B: Bits>(g: &Graph<B>) -> bool {
    let mut ends = (0..g.n()).map(|v| g.degree(v)).filter(|&d| d > 0);
    let Some(degree) = ends.next() else { return true };
    if ends.any(|d| d != degree) {
        return false;
    }
    let core = collapse(g);
    let inside: usize = core.units.iter().map(|u| u.edge_orbits).sum();
    let Some(v) = (0..core.n()).find(|&v| !core.nbrs(v).is_empty()) else {
        // Units that are not joined to each other all differ, so no two share an orbit.
        return inside == 1;
    };
    if inside > 0 {
        return false;
    }
    // All arcs are alike if all their first ends are, and for one of these all its neighbors.
    let ends = (0..core.n()).filter(|&v| !core.nbrs(v).is_empty()).count();
    let mut part = partition_of(&core);
    let cell = part.cell[v];
    if part.members(cell).len() != ends {
        return false;
    }
    let start = part.cuts.len();
    part.individualize(v, Trace::Ignore);
    // Cells and orbits hold only neighbors of `v` or none, so sizes tell.
    let near = core.nbrs(v)[0] as usize;
    if part.members(part.cell[near]).len() != core.nbrs(v).len() {
        return false;
    }
    let mut fixing_v = whole_group(&mut part, Goal::Group);
    if fixing_v.orbits.size(near) != core.nbrs(v).len() {
        return false;
    }
    part.undo(start);
    !whole_group(&mut part, Goal::CellsAreOrbits).stopped
}

fn is_distance_transitive<B: Bits>(g: &Graph<B>) -> bool {
    if g.n() <= 1 {
        return true;
    }
    if !is_regular(g) {
        return false;
    }
    let Some(radius) = eccentricity(g, 0) else { return false };
    let core = collapse(g);
    // Seen from a fixed vertex, every distance must be one orbit, so at most one cell.
    let mut part = partition_of(&core);
    if part.num_cells() != 1 {
        return false;
    }
    part.individualize(0, Trace::Ignore);
    core.units[0].pair_orbits + part.num_cells() - 1 == radius + 1
        && !whole_group(&mut part, Goal::CellsAreOrbits).stopped
        && is_single_orbit(&core)
}

/// Largest distance from `v`, or `None` if some vertex cannot be reached.
fn eccentricity<B: Bits>(g: &Graph<B>, v: usize) -> Option<usize> {
    let mut left = B::first(g.n()) & !B::bit(v);
    let mut frontier = B::bit(v);
    let mut steps = 0;
    while left != B::ZERO {
        let mut next = B::ZERO;
        while frontier != B::ZERO {
            next |= g.row(frontier.trailing_zeros() as usize);
            frontier.clear_lowest();
        }
        frontier = next & left;
        if frontier == B::ZERO {
            return None;
        }
        left &= !next;
        steps += 1;
    }
    Some(steps)
}

#[cfg(test)]
mod tests;
