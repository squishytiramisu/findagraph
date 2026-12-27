//! The cheapest way to build a graph: width parameters.
//!
//! A construction adds the vertices one by one, or it joins parts along a tree. Each vertex set
//! that occurs on the way pays a price, and the width is the least possible largest price. What
//! remains to be built after a set depends only on the set, not on how it was built, so there is
//! one recurrence per shape, and a parameter is only a choice of price.
//!
//! **Lines.** `best(S + v) = min over v of max(best(S), price(S, v))`, in `width_line.rs`:
//!
//! | width | price of placing `v` after `S` |
//! |---|---|
//! | pathwidth | vertices outside `S + v` with a neighbor in it |
//! | cutwidth | edges leaving `S + v` |
//! | linear rank-width | rank over GF(2) of the adjacency matrix between `S + v` and the rest |
//! | treewidth | vertices outside `S + v` that `v` reaches through `S` |
//! | tree-length, tree-independence number | diameter, independence number of `v` and those |
//!
//! With a sum in place of the maximum, the same recurrence gives [`cheapest_order`].
//!
//! **Trees.** `best(A + B) = max(price(A + B), best(A), best(B))`, minimized over all splits, in
//! `width_split.rs`: with the number of leaving edges this is the carving width, with the rank it
//! is the rank-width. Branchwidth is the same for edge sets, and `width_branch.rs` states it for
//! vertex sets. A tree can also be grown from connected pieces that forget all but their border
//! (`width_grow.rs`). That is a second way to the bag prices, and gives treedepth:
//! `height(C) = 1 + min over v of max height(D)`, over the components `D` of `C - v`.
//!
//! All searches ask whether a limit can be kept. Sets above the limit are never entered, and each
//! other set is visited once. The first three prices are submodular, so a vertex that does not
//! raise the price can be placed at once. Bandwidth and twin-width remember more than a vertex
//! set (deadlines, and a partition), but are searched in the same way (`width_shrink.rs`).
//!
//! Every width of a graph is the largest over its components.

use super::parameter::{Arg, Cost, Parameter, Value};
use super::structure::{Kind, Structure};

#[path = "width_branch.rs"]
mod branch;
#[path = "width_decomposition.rs"]
mod decomposition;
#[path = "width_forest.rs"]
mod forest;
#[path = "width_grow.rs"]
mod grow;
#[path = "width_line.rs"]
mod line;
#[path = "width_set.rs"]
mod set;
#[path = "width_shrink.rs"]
mod shrink;
#[path = "width_split.rs"]
mod split;

pub use line::cheapest_order;
use line::{linear_width, Border, Crossing, CutRank, Stop};
use set::{rows_of, with_words, Set};

/// Most vertices of a component that the sets here can hold.
const MAX_VERTICES: usize = 16_384;

/// A width and the order or layout that has it.
type Attained = Result<(u32, Vec<usize>), Stop>;

/// Largest width of a component, and the layouts of the components one after another. The function
/// gets the neighbor lists of a connected graph with at least 2 vertices.
fn over_components(
    s: &Structure,
    least: u32,
    width: impl Fn(&[Vec<usize>]) -> Attained,
) -> Option<(u32, Vec<usize>)> {
    let nbrs = s.neighbors();
    let mut new = vec![0; s.n];
    let mut best = least;
    let mut order = Vec::with_capacity(s.n);
    for part in s.components() {
        if part.len() == 1 {
            order.push(part[0]);
            continue;
        }
        if part.len() > MAX_VERTICES {
            return None;
        }
        part.iter().enumerate().for_each(|(i, &v)| new[v] = i);
        let inner: Vec<Vec<usize>> =
            part.iter().map(|&v| nbrs[v].iter().map(|&u| new[u]).collect()).collect();
        let (width, layout) = width(&inner).ok()?;
        best = best.max(width);
        order.extend(layout.into_iter().map(|i| part[i]));
    }
    Some((best, order))
}

fn is_tree(nbrs: &[Vec<usize>]) -> bool {
    nbrs.iter().map(Vec::len).sum::<usize>() == 2 * (nbrs.len() - 1)
}

/// The treewidth, and an elimination order in which no vertex has more later neighbors than that
/// when it is eliminated. `None` if finding them takes too much memory.
pub fn treewidth_order(s: &Structure) -> Option<(u32, Vec<usize>)> {
    over_components(
        s,
        0,
        |nbrs| with_words!(nbrs.len(), W => decomposition::decompose(&rows_of::<W>(nbrs), &mut decomposition::Size, 0)),
    )
}

/// The pathwidth, and a vertex order in which at most that many vertices before any gap have a
/// neighbor after it. `None` if finding them takes too much memory.
pub fn pathwidth_order(s: &Structure) -> Option<(u32, Vec<usize>)> {
    over_components(s, 0, |nbrs| {
        if is_tree(nbrs) {
            return Ok(forest::pathwidth(nbrs, 0));
        }
        with_words!(nbrs.len(), W => {
            let rows = rows_of::<W>(nbrs);
            let (lower, _) = decomposition::decompose(&rows, &mut decomposition::Size, 0)?;
            let (width, mut order) = linear_width(&rows, &mut Border::new(&rows), lower)?;
            // The search counts outside vertices with a neighbor inside.
            order.reverse();
            Ok((width, order))
        })
    })
}

fn value(s: &Structure, found: impl FnOnce() -> Option<(u32, Vec<usize>)>) -> Value {
    if s.n == 0 {
        return Value::Undefined;
    }
    found().map_or(Value::TooLarge, |(width, _)| Value::Num(f64::from(width)))
}

fn treewidth(s: &Structure, _: &[Arg]) -> Value {
    value(s, || treewidth_order(s))
}

fn pathwidth(s: &Structure, _: &[Arg]) -> Value {
    value(s, || pathwidth_order(s))
}

fn cutwidth(s: &Structure, _: &[Arg]) -> Value {
    value(s, || {
        over_components(s, 0, |nbrs| {
            with_words!(nbrs.len(), W => {
                let rows = rows_of::<W>(nbrs);
                // Around the vertex placed at any time, and over each gap.
                let mut degrees: Vec<usize> = rows.iter().map(Set::len).collect();
                degrees.sort_unstable();
                let mut lower = degrees[rows.len() - 1].div_ceil(2);
                let mut sum = 0;
                for (i, d) in degrees.iter().enumerate().take(rows.len() / 2) {
                    sum += d;
                    lower = lower.max(sum.saturating_sub(i * (i + 1)));
                }
                linear_width(&rows, &mut Crossing::new(&rows), lower as u32)
            })
        })
    })
}

fn linear_rank_width(s: &Structure, _: &[Arg]) -> Value {
    value(s, || {
        over_components(s, 0, |nbrs| {
            if is_tree(nbrs) {
                return Ok(forest::pathwidth(nbrs, 0));
            }
            with_words!(nbrs.len(), W => {
                let rows = rows_of::<W>(nbrs);
                linear_width(&rows, &mut CutRank::new(&rows), 1)
            })
        })
    })
}

fn treedepth(s: &Structure, _: &[Arg]) -> Value {
    value(s, || {
        over_components(s, 1, |nbrs| {
            if is_tree(nbrs) {
                return Ok((forest::treedepth(nbrs, 0), Vec::new()));
            }
            with_words!(nbrs.len(), W => {
                let rows = rows_of::<W>(nbrs);
                let (width, _) = decomposition::decompose(&rows, &mut decomposition::Size, 0)?;
                Ok((shrink::treedepth(&rows, width + 1)?, Vec::new()))
            })
        })
    })
}

fn carving_width(s: &Structure, _: &[Arg]) -> Value {
    value(s, || {
        over_components(s, 0, |nbrs| {
            with_words!(nbrs.len(), W => {
                let rows = rows_of::<W>(nbrs);
                Ok((split::tree_width::<W, _>(split::Edges::new(&rows))?, Vec::new()))
            })
        })
    })
}

fn rank_width(s: &Structure, _: &[Arg]) -> Value {
    value(s, || {
        over_components(
            s,
            0,
            |nbrs| {
                if is_tree(nbrs) {
                    return Ok((1, Vec::new()));
                }
                with_words!(nbrs.len(), W => Ok((split::tree_width(split::Rank::new(&rows_of::<W>(nbrs)))?, Vec::new())))
            },
        )
    })
}

fn bandwidth(s: &Structure, _: &[Arg]) -> Value {
    value(s, || {
        over_components(
            s,
            0,
            |nbrs| with_words!(nbrs.len(), W => Ok((shrink::bandwidth(&rows_of::<W>(nbrs))?, Vec::new()))),
        )
    })
}

fn twin_width(s: &Structure, _: &[Arg]) -> Value {
    value(s, || {
        over_components(
            s,
            0,
            |nbrs| with_words!(nbrs.len(), W => Ok((shrink::twin_width(&rows_of::<W>(nbrs))?, Vec::new()))),
        )
    })
}

fn branchwidth(s: &Structure, _: &[Arg]) -> Value {
    // Only paths of three edges, which stars do not have, and cycles need two shared vertices.
    let nbrs = s.neighbors();
    let leaf = |v: u32| nbrs[v as usize].len() == 1;
    let small = if s.cells.iter().any(|c| !leaf(c.ends[0]) && !leaf(c.ends[1])) {
        2
    } else {
        u32::from(nbrs.iter().any(|row| row.len() > 1))
    };
    value(s, || {
        over_components(s, small, |nbrs| {
            if is_tree(nbrs) {
                return Ok((small, Vec::new()));
            }
            with_words!(nbrs.len(), W => {
                let mut rows = rows_of::<W>(nbrs);
                // A vertex on two edges can be replaced by an edge between its neighbors.
                while let Some(v) = (0..rows.len()).find(|&v| rows[v].len() == 2 || rows[v].len() == 1) {
                    decomposition::eliminate(&mut rows, v);
                }
                let mut width = small;
                for part in decomposition::blocks(&rows) {
                    let (block, _) = set::restrict(&rows, &part);
                    let (tree, _) = decomposition::decompose(&block, &mut decomposition::Size, 0)?;
                    if tree >= 3 {
                        width = width.max(branch::branchwidth(&block, tree)?);
                    }
                }
                Ok((width, Vec::new()))
            })
        })
    })
}

fn tree_length(s: &Structure, _: &[Arg]) -> Value {
    value(s, || {
        over_components(s, 0, |nbrs| {
            with_words!(nbrs.len(), W => {
                let rows = rows_of::<W>(nbrs);
                decomposition::decompose(&rows, &mut decomposition::Diameter::new(&rows), 1)
            })
        })
    })
}

fn tree_independence_number(s: &Structure, _: &[Arg]) -> Value {
    value(s, || {
        over_components(s, 1, |nbrs| {
            with_words!(nbrs.len(), W => {
                let rows = rows_of::<W>(nbrs);
                decomposition::decompose(&rows, &mut decomposition::Independence::new(&rows), 1)
            })
        })
    })
}

macro_rules! width_parameter {
    ($name:literal, $number:literal, $label:literal, $cost:ident, $eval:expr, $description:literal) => {
        Parameter {
            name: $name,
            number: $number,
            kind: Kind::Simple,
            label: $label,
            group: "Widths",
            description: $description,
            accepts: &[],
            example: "",
            boolean: false,
            cost: Cost::$cost,
            eval: $eval,
        }
    };
}

pub const PARAMETERS: &[Parameter] = &[
    width_parameter!(
        "treewidth", 115, "Treewidth", Low, treewidth,
        "Least over tree decompositions of the largest bag size minus 1; 1 for a tree with an edge."
    ),
    width_parameter!(
        "pathwidth", 116, "Pathwidth", Low, pathwidth,
        "Treewidth with the tree restricted to a path."
    ),
    width_parameter!(
        "treedepth", 117, "Treedepth", High, treedepth,
        "Least height, in vertices, of a rooted forest in which every edge joins a vertex to one above it."
    ),
    width_parameter!(
        "branchwidth", 118, "Branchwidth", High, branchwidth,
        "Least over tree-like splits of the edges of the most vertices shared by both sides of a split."
    ),
    width_parameter!(
        "carving_width", 119, "Carving Width", High, carving_width,
        "Least over tree-like splits of the vertices of the most edges that cross a split."
    ),
    width_parameter!(
        "cutwidth", 120, "Cutwidth", High, cutwidth,
        "Least over vertex orders of the most edges that cross a gap."
    ),
    width_parameter!(
        "bandwidth", 121, "Bandwidth", High, bandwidth,
        "Least over numberings of the vertices of the largest difference along an edge."
    ),
    width_parameter!(
        "rank_width", 123, "Rank-Width", High, rank_width,
        "Least over tree-like splits of the vertices of the largest rank over GF(2) of the edges across."
    ),
    width_parameter!(
        "linear_rank_width", 124, "Linear Rank-Width", High, linear_rank_width,
        "Rank-width with the splits taken along a vertex order."
    ),
    width_parameter!(
        "twin_width", 125, "Twin-Width", High, twin_width,
        "Least number of red (partial) edges at any part while the vertices are merged pairwise down to one."
    ),
    width_parameter!(
        "tree_length", 127, "Tree-Length", Low, tree_length,
        "Least over tree decompositions of the largest distance in G within a bag; 1 for a chordal graph with an edge."
    ),
    width_parameter!(
        "tree_independence_number", 128, "Tree-Independence Number", Low, tree_independence_number,
        "Least over tree decompositions of the largest independent set in a bag; 1 for a chordal graph."
    ),
];

#[cfg(test)]
#[path = "width_tests.rs"]
mod tests;
