//! One representation for every kind of graph.
//!
//! A [`Structure`] is an instance of a schema: vertices, cells that each point to some vertices,
//! and one integer attribute per cell. A schema (a [`Kind`]) says how many ends a cell has, whether
//! their order matters, and what the attribute means. Simple, directed, signed, weighted,
//! edge-colored, multi-, hyper- and temporal graphs are all instances, so an algorithm written for
//! structures works for each of them.

use crate::graph::bits::Bits;
use crate::graph::Graph;

/// The schema that a structure is an instance of.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    Simple,
    /// `ends[0] -> ends[1]`, at most one arc in each direction, no loops.
    Directed,
    /// The label is +1 or -1.
    Signed,
    /// The label is an integer weight.
    Weighted,
    /// The label is a color, from 0.
    Colored,
    /// Repeated cells and loops (`[v, v]`) are allowed.
    Multi,
    /// Cells are vertex sets of any size from 1, without repeats.
    Hyper,
    /// The label is the time (from 1) at which the edge exists. An edge can exist at several times.
    Temporal,
}

impl Kind {
    pub const ALL: [Kind; 8] = [
        Kind::Simple,
        Kind::Directed,
        Kind::Signed,
        Kind::Weighted,
        Kind::Colored,
        Kind::Multi,
        Kind::Hyper,
        Kind::Temporal,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Kind::Simple => "simple",
            Kind::Directed => "directed",
            Kind::Signed => "signed",
            Kind::Weighted => "weighted",
            Kind::Colored => "edge-colored",
            Kind::Multi => "multigraph",
            Kind::Hyper => "hypergraph",
            Kind::Temporal => "temporal",
        }
    }

    pub fn from_name(name: &str) -> Option<Kind> {
        Kind::ALL.into_iter().find(|k| k.name() == name)
    }

    /// Whether cells carry a label that means something.
    pub fn labeled(self) -> bool {
        matches!(self, Kind::Signed | Kind::Weighted | Kind::Colored | Kind::Temporal)
    }

    /// What one cell is called.
    pub fn cell_name(self) -> &'static str {
        match self {
            Kind::Directed => "arc",
            Kind::Hyper => "hyperedge",
            _ => "edge",
        }
    }

    /// Smallest and largest label a cell can have.
    pub fn label_range(self) -> (i64, i64) {
        match self {
            Kind::Signed => (-1, 1),
            Kind::Weighted => (-MAX_LABEL, MAX_LABEL),
            Kind::Colored => (0, MAX_LABEL),
            Kind::Temporal => (1, MAX_LABEL),
            Kind::Simple | Kind::Directed | Kind::Multi | Kind::Hyper => (1, 1),
        }
    }

    /// Whether swapping the ends of a cell gives a different structure.
    pub fn oriented(self) -> bool {
        self == Kind::Directed
    }
}

/// Largest label. The sum over a path through every vertex still fits an `f64` exactly.
pub const MAX_LABEL: i64 = 100_000_000_000;

/// An edge, arc or hyperedge.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Cell {
    /// Sorted, unless the kind is oriented.
    pub ends: Vec<u32>,
    pub label: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Structure {
    pub kind: Kind,
    pub n: usize,
    pub cells: Vec<Cell>,
}

impl Structure {
    pub fn empty(kind: Kind, n: usize) -> Self {
        Structure { kind, n, cells: Vec::new() }
    }

    /// A simple graph from its edges, given once each.
    pub fn simple(n: usize, edges: impl IntoIterator<Item = (usize, usize)>) -> Self {
        let cells = edges
            .into_iter()
            .map(|(u, v)| Cell { ends: vec![u.min(v) as u32, u.max(v) as u32], label: 1 })
            .collect();
        Structure { kind: Kind::Simple, n, cells }
    }

    pub fn from_graph<B: Bits>(g: &Graph<B>) -> Self {
        Self::simple(g.n(), g.edge_list())
    }

    /// The forgetful functor to simple graphs: drops labels, directions, loops and repeats, and
    /// joins every two vertices that share a cell.
    pub fn underlying(&self) -> Structure {
        if self.kind == Kind::Simple {
            return self.clone();
        }
        let mut pairs = std::collections::BTreeSet::new();
        for c in &self.cells {
            for (i, &u) in c.ends.iter().enumerate() {
                for &v in c.ends[i + 1..].iter().filter(|&&v| v != u) {
                    pairs.insert((u.min(v) as usize, u.max(v) as usize));
                }
            }
        }
        Structure::simple(self.n, pairs)
    }

    /// The same edges as a [`Graph`]. Only for simple structures.
    pub fn to_graph<B: Bits>(&self) -> Graph<B> {
        debug_assert_eq!(self.kind, Kind::Simple);
        let mut g = Graph::empty(self.n);
        for c in &self.cells {
            g.add_edge(c.ends[0] as usize, c.ends[1] as usize);
        }
        g
    }

    /// Neighbors in the underlying simple graph, sorted.
    pub fn neighbors(&self) -> Vec<Vec<usize>> {
        let mut out = vec![Vec::new(); self.n];
        for c in &self.cells {
            for &u in &c.ends {
                out[u as usize].extend(c.ends.iter().filter(|&&v| v != u).map(|&v| v as usize));
            }
        }
        if self.kind == Kind::Simple {
            out.iter_mut().for_each(|row| row.sort_unstable());
        } else {
            for row in &mut out {
                row.sort_unstable();
                row.dedup();
            }
        }
        out
    }

    /// [`neighbors`](Self::neighbors) as bit masks, if there are at most 64 vertices.
    pub fn masks(&self) -> Option<Vec<u64>> {
        if self.n > 64 {
            return None;
        }
        let mut out = vec![0u64; self.n];
        for c in &self.cells {
            for &u in &c.ends {
                for &v in c.ends.iter().filter(|&&v| v != u) {
                    out[u as usize] |= 1 << v;
                }
            }
        }
        Some(out)
    }

    /// Vertex sets of the connected components.
    pub fn components(&self) -> Vec<Vec<usize>> {
        let nbrs = self.neighbors();
        let mut seen = vec![false; self.n];
        let mut out = Vec::new();
        for s in 0..self.n {
            if std::mem::replace(&mut seen[s], true) {
                continue;
            }
            let mut comp = vec![s];
            let mut i = 0;
            while i < comp.len() {
                for &v in &nbrs[comp[i]] {
                    if !std::mem::replace(&mut seen[v], true) {
                        comp.push(v);
                    }
                }
                i += 1;
            }
            comp.sort_unstable();
            out.push(comp);
        }
        out
    }

    /// The substructure on `vertices`, renumbered in that order, with the cells inside it.
    pub fn induced(&self, vertices: &[usize]) -> Structure {
        let mut new = vec![u32::MAX; self.n];
        for (i, &v) in vertices.iter().enumerate() {
            new[v] = i as u32;
        }
        let mut cells = Vec::new();
        for c in &self.cells {
            let mut ends: Vec<u32> = c.ends.iter().map(|&v| new[v as usize]).collect();
            if ends.contains(&u32::MAX) {
                continue;
            }
            if !self.kind.oriented() {
                ends.sort_unstable();
            }
            cells.push(Cell { ends, label: c.label });
        }
        Structure { kind: self.kind, n: vertices.len(), cells }
    }

    /// Check one cell against the kind, apart from repeats. Its ends must be sorted unless the
    /// kind is oriented.
    fn check_cell(&self, c: &Cell) -> Result<(), String> {
        let (kind, what) = (self.kind, self.kind.cell_name());
        let text = || self.cell_text(c);
        if let Some(v) = c.ends.iter().find(|&&v| v as usize >= self.n) {
            return Err(match self.n {
                0 => format!("{what} '{}': there are no vertices", text()),
                n => format!("{what} '{}': vertex {v} is not one of 0 to {}", text(), n - 1),
            });
        }
        if kind == Kind::Hyper {
            if c.ends.is_empty() {
                return Err("a hyperedge needs at least one vertex".to_string());
            }
        } else if c.ends.len() != 2 {
            return Err(format!("{what} '{}' has {} ends instead of 2", text(), c.ends.len()));
        }
        if kind != Kind::Multi && c.ends.windows(2).any(|w| w[0] == w[1]) {
            return Err(match kind {
                Kind::Hyper => format!("hyperedge '{}' repeats a vertex", text()),
                _ => format!("{what} '{}' is a loop, which {} graphs do not have", text(), kind.name()),
            });
        }
        let (lo, hi) = kind.label_range();
        if c.label < lo || c.label > hi || (kind == Kind::Signed && c.label == 0) {
            return Err(match kind {
                Kind::Signed => format!("edge '{}': the sign must be 1 or -1", text()),
                _ => format!("{what} '{}': the label must be from {lo} to {hi}", text()),
            });
        }
        Ok(())
    }

    /// Whether the kind forbids having both cells.
    pub fn clash(&self, a: &Cell, b: &Cell) -> bool {
        self.kind != Kind::Multi && a.ends == b.ends && (self.kind != Kind::Temporal || a.label == b.label)
    }

    /// The same structure in its canonical form, with ends and cells sorted, if it is a valid
    /// instance of its kind.
    pub fn canonical(mut self) -> Result<Structure, String> {
        crate::graph::check_vertex_count(self.n)?;
        for c in &mut self.cells {
            if !self.kind.oriented() {
                c.ends.sort_unstable();
            }
        }
        self.cells.sort_unstable();
        self.cells.iter().try_for_each(|c| self.check_cell(c))?;
        match self.cells.windows(2).find(|w| self.clash(&w[0], &w[1])) {
            Some(w) => Err(format!("{} '{}' is given twice", self.kind.cell_name(), self.cell_text(&w[1]))),
            None => Ok(self),
        }
    }

    fn cell_text(&self, c: &Cell) -> String {
        let ends: Vec<String> = c.ends.iter().map(u32::to_string).collect();
        let ends = ends.join(if self.kind.oriented() { ">" } else { "-" });
        if self.kind.labeled() { format!("{ends}:{}", c.label) } else { ends }
    }

    /// Read the text that [`Display`](std::fmt::Display) writes, such as `signed 3: 0-1:-1 1-2:1`.
    /// Cells and the ends of an undirected cell may come in any order.
    pub fn parse(text: &str) -> Result<Structure, String> {
        const FORM: &str = "expected '<kind> <number of vertices>: <cells>', e.g. 'directed 3: 0>1 1>2'";
        let (head, body) = text.split_once(':').ok_or(FORM)?;
        let mut head = head.split_whitespace();
        let (Some(kind), Some(n), None) = (head.next(), head.next(), head.next()) else {
            return Err(FORM.to_string());
        };
        let kind = Kind::from_name(kind).ok_or_else(|| {
            format!("unknown kind of graph '{kind}'; use one of {}", Kind::ALL.map(Kind::name).join(", "))
        })?;
        let n = n.parse().map_err(|_| format!("'{n}' is not a number of vertices"))?;
        let mut out = Structure::empty(kind, n);
        out.cells = body.split_whitespace().map(|c| parse_cell(kind, c)).collect::<Result<_, _>>()?;
        out.canonical()
    }
}

fn parse_cell(kind: Kind, text: &str) -> Result<Cell, String> {
    let what = kind.cell_name();
    let (ends, label) = match (text.split_once(':'), kind.labeled()) {
        (None, false) => (text, 1),
        (Some((ends, label)), true) => {
            let label = label.parse().map_err(|_| format!("{what} '{text}': '{label}' is not a whole number"))?;
            (ends, label)
        }
        (None, true) => return Err(format!("{what} '{text}' needs a label, such as '{text}:1'")),
        (Some(_), false) => return Err(format!("{what} '{text}': {} graphs have no labels", kind.name())),
    };
    let (join, wrong) = if kind.oriented() { ('>', '-') } else { ('-', '>') };
    if ends.contains(wrong) {
        return Err(format!("{what} '{text}': join the ends of a {} graph with '{join}'", kind.name()));
    }
    let ends = ends
        .split(join)
        .map(|v| v.parse().map_err(|_| format!("{what} '{text}': '{v}' is not a vertex number")))
        .collect::<Result<_, _>>()?;
    Ok(Cell { ends, label })
}

impl std::fmt::Display for Structure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} {}:", self.kind.name(), self.n)?;
        self.cells.iter().try_for_each(|c| write!(f, " {}", self.cell_text(c)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn text_round_trips() {
        for text in [
            "simple 3: 0-1",
            "simple 0:",
            "directed 4: 0>1 1>0 1>2",
            "signed 3: 0-1:-1 1-2:1",
            "weighted 3: 0-1:-5 0-2:0",
            "edge-colored 3: 0-1:0 1-2:2",
            "multigraph 2: 0-1 0-1 1-1",
            "hypergraph 5: 0-1-2 2-3 4",
            "temporal 3: 0-1:1 0-1:4",
        ] {
            assert_eq!(Structure::parse(text).unwrap().to_string(), text);
        }
        let messy = Structure::parse("  hypergraph   4 :3-1-0   2  ").unwrap();
        assert_eq!(messy.to_string(), "hypergraph 4: 0-1-3 2");
        assert_eq!(Structure::parse("directed 3: 2>1 1>2").unwrap().to_string(), "directed 3: 1>2 2>1");
    }

    #[test]
    fn mistakes_are_named() {
        for (text, part) in [
            ("", "expected '<kind>"),
            ("simple: 0-1", "expected '<kind>"),
            ("mixed 3: 0-1", "unknown kind of graph 'mixed'"),
            ("simple x: 0-1", "'x' is not a number of vertices"),
            ("simple -1:", "'-1' is not a number of vertices"),
            ("simple 99999999: 0-1", "too large"),
            ("simple 3: 0-3", "vertex 3 is not one of 0 to 2"),
            ("simple 0: 0-1", "there are no vertices"),
            ("simple 3: 0-1:1", "simple graphs have no labels"),
            ("simple 3: 0-1 1-0", "edge '0-1' is given twice"),
            ("simple 3: 1-1", "'1-1' is a loop"),
            ("simple 3: 0-1-2", "has 3 ends"),
            ("simple 3: 0--1", "'' is not a vertex number"),
            ("simple 3: 0>1", "with '-'"),
            ("directed 3: 0-1", "with '>'"),
            ("directed 3: 0>1 0>1", "arc '0>1' is given twice"),
            ("signed 3: 0-1", "needs a label"),
            ("signed 3: 0-1:0", "sign must be 1 or -1"),
            ("signed 3: 0-1:1 0-1:-1", "is given twice"),
            ("weighted 3: 0-1:1.5", "'1.5' is not a whole number"),
            ("weighted 3: 0-1:999999999999", "label must be from"),
            ("edge-colored 3: 0-1:-1", "label must be from 0"),
            ("temporal 3: 0-1:0", "label must be from 1"),
            ("temporal 3: 0-1:2 1-0:2", "is given twice"),
            ("hypergraph 3: 0-1-0", "repeats a vertex"),
            ("hypergraph 3: 0-1 1-0", "is given twice"),
        ] {
            let e = Structure::parse(text).unwrap_err();
            assert!(e.contains(part), "{text}: {e}");
        }
    }
}
