//! Constructions that turn a simple graph into another one.
//!
//! Each is a functor on graphs and isomorphisms, so composing it with a parameter gives a
//! parameter again: `chromatic_number(square(G))` is as well defined as `chromatic_number(G)`.
//! Several named parameters are nothing else, such as the strong chromatic index, which is the
//! chromatic number of the square of the line graph.

use super::structure::{Kind, Structure};
use crate::graph::bits::Bits;
use crate::graph::Graph;
use crate::with_row_type;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Functor {
    Complement,
    Line,
    Square,
    Total,
    Subdivision,
    Prism,
    Mycielskian,
    Cone,
    DoubleCover,
}

/// Name in formulas, the construction, and what it does.
pub const FUNCTORS: [(&str, Functor, &str); 9] = [
    ("complement", Functor::Complement, "joins exactly the pairs that are not joined in G"),
    ("line", Functor::Line, "one vertex per edge of G; joined if the edges share an end"),
    ("square", Functor::Square, "joins vertices at distance 1 or 2 in G"),
    ("total", Functor::Total, "one vertex per vertex and edge of G; joined if adjacent or incident"),
    ("subdivision", Functor::Subdivision, "puts a new vertex in the middle of every edge"),
    ("prism", Functor::Prism, "two copies of G with matching vertices joined"),
    ("mycielskian", Functor::Mycielskian, "raises the chromatic number by one without new triangles"),
    ("cone", Functor::Cone, "adds a vertex joined to all others"),
    ("double_cover", Functor::DoubleCover, "the bipartite double cover G × K2"),
];

/// Most edges a construction may produce.
const MAX_EDGES: u64 = 20_000_000;

impl Functor {
    pub fn from_name(name: &str) -> Option<Functor> {
        FUNCTORS.iter().find(|f| f.0 == name).map(|f| f.1)
    }

    pub fn name(self) -> &'static str {
        FUNCTORS.iter().find(|f| f.1 == self).map_or("", |f| f.0)
    }

    /// Apply to a simple graph. `None` if the result would be too large to build.
    pub fn apply(self, g: &Structure) -> Option<Structure> {
        debug_assert_eq!(g.kind, Kind::Simple);
        let n = g.n;
        let edges: Vec<(usize, usize)> =
            g.cells.iter().map(|c| (c.ends[0] as usize, c.ends[1] as usize)).collect();
        let m = edges.len();
        let nbrs = g.neighbors();
        // Pairs of edges that share an end, which is also a bound for the paths of length 2.
        let wedges: u64 = nbrs.iter().map(|row| (row.len() * row.len().saturating_sub(1) / 2) as u64).sum();
        let predicted = match self {
            Functor::Complement => (n * n.saturating_sub(1) / 2 - m) as u64,
            Functor::Line => wedges,
            Functor::Square => m as u64 + wedges.min((n * n / 2) as u64),
            Functor::Total => wedges + 3 * m as u64,
            _ => (4 * m + n) as u64,
        };
        if predicted > MAX_EDGES {
            return None;
        }
        let line = |shift: usize| {
            let mut at = vec![Vec::new(); n];
            for (i, &(u, v)) in edges.iter().enumerate() {
                at[u].push(i + shift);
                at[v].push(i + shift);
            }
            let mut out = Vec::with_capacity(wedges as usize);
            for list in at {
                for (i, &e) in list.iter().enumerate() {
                    out.extend(list[i + 1..].iter().map(|&f| (e, f)));
                }
            }
            out
        };
        let incidences = || edges.iter().enumerate().flat_map(|(i, &(u, v))| [(u, n + i), (v, n + i)]);
        let mut out = edges.clone();
        let order = match self {
            Functor::Complement => {
                out.clear();
                let mut joined = vec![false; n];
                for u in 0..n {
                    nbrs[u].iter().for_each(|&v| joined[v] = true);
                    out.extend((u + 1..n).filter(|&v| !joined[v]).map(|v| (u, v)));
                    nbrs[u].iter().for_each(|&v| joined[v] = false);
                }
                n
            }
            Functor::Line => {
                out = line(0);
                m
            }
            Functor::Square => {
                out = with_row_type!(n, B => square(&g.to_graph::<B>()).edge_list());
                n
            }
            Functor::Total => {
                out.extend(incidences());
                out.extend(line(n));
                n + m
            }
            Functor::Subdivision => {
                out = incidences().collect();
                n + m
            }
            Functor::Prism => {
                out.extend(edges.iter().map(|&(u, v)| (u + n, v + n)));
                out.extend((0..n).map(|v| (v, v + n)));
                2 * n
            }
            Functor::Mycielskian => {
                out.extend(edges.iter().flat_map(|&(u, v)| [(u, v + n), (v, u + n)]));
                out.extend((n..2 * n).map(|v| (v, 2 * n)));
                2 * n + 1
            }
            Functor::Cone => {
                out.extend((0..n).map(|v| (v, n)));
                n + 1
            }
            Functor::DoubleCover => {
                out = edges.iter().flat_map(|&(u, v)| [(u, v + n), (v, u + n)]).collect();
                2 * n
            }
        };
        Some(Structure::simple(order, out))
    }
}

/// Joins exactly the pairs that are not joined in `g`.
pub fn complement<B: Bits>(g: &Graph<B>) -> Graph<B> {
    let all = B::first(g.n());
    Graph::from_rows(g.rows().iter().enumerate().map(|(v, &row)| all & !row & !B::bit(v)).collect())
}

/// Joins the vertices at distance 1 or 2 in `g`.
pub fn square<B: Bits>(g: &Graph<B>) -> Graph<B> {
    let two_steps = |(v, &row): (usize, &B)| {
        let (mut out, mut rest) = (row, row);
        while rest != B::ZERO {
            out |= g.row(rest.trailing_zeros() as usize);
            rest.clear_lowest();
        }
        out & !B::bit(v)
    };
    Graph::from_rows(g.rows().iter().enumerate().map(two_steps).collect())
}

/// Graphs that formulas can name, such as `C5` in `homs_to(C5)`: `K4`, `C5`, `P4` (4 vertices),
/// `K3_3`, `Petersen`.
pub fn named_graph(name: &str) -> Option<Structure> {
    /// Patterns are meant to be small, and a typo should not build a huge graph.
    const MAX: usize = 64;
    if name == "Petersen" {
        let rim = (0..5).flat_map(|i| [(i, (i + 1) % 5), (i, i + 5), (5 + i, 5 + (i + 2) % 5)]);
        return Some(Structure::simple(10, rim));
    }
    let (family, rest) = name.split_at_checked(1)?;
    let mut sizes = Vec::new();
    for part in rest.split('_') {
        if part.is_empty() || part.starts_with('0') || !part.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        sizes.push(part.parse::<usize>().ok().filter(|&k| k <= MAX)?);
    }
    match (family, &sizes[..]) {
        ("K", &[n]) => Some(Structure::simple(n, (0..n).flat_map(|u| (u + 1..n).map(move |v| (u, v))))),
        ("K", &[a, b]) if a + b <= MAX => {
            Some(Structure::simple(a + b, (0..a).flat_map(|u| (a..a + b).map(move |v| (u, v)))))
        }
        ("C", &[n]) if n >= 3 => Some(Structure::simple(n, (0..n).map(|i| (i, (i + 1) % n)))),
        ("P", &[n]) => Some(Structure::simple(n, (1..n).map(|i| (i - 1, i)))),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn size(f: Functor, g: &str) -> (usize, usize) {
        let h = f.apply(&named_graph(g).unwrap()).unwrap();
        let mut cells = h.cells.clone();
        cells.sort();
        cells.dedup();
        assert_eq!(cells.len(), h.cells.len(), "repeated edge in {f:?}({g})");
        assert!(cells.iter().all(|c| c.ends[0] < c.ends[1] && (c.ends[1] as usize) < h.n));
        (h.n, cells.len())
    }

    #[test]
    fn constructions_have_the_right_size() {
        assert_eq!(size(Functor::Complement, "Petersen"), (10, 30));
        assert_eq!(size(Functor::Line, "Petersen"), (15, 30));
        assert_eq!(size(Functor::Square, "Petersen"), (10, 45));
        assert_eq!(size(Functor::Square, "C6"), (6, 12));
        assert_eq!(size(Functor::Total, "K3"), (6, 12));
        assert_eq!(size(Functor::Subdivision, "K4"), (10, 12));
        assert_eq!(size(Functor::Prism, "C4"), (8, 12));
        assert_eq!(size(Functor::Mycielskian, "C5"), (11, 20));
        assert_eq!(size(Functor::Cone, "C5"), (6, 10));
        assert_eq!(size(Functor::DoubleCover, "K4"), (8, 12));
    }

    #[test]
    fn only_well_formed_names_are_graphs() {
        assert_eq!(named_graph("K3_3").unwrap().cells.len(), 9);
        assert_eq!(named_graph("P1").unwrap().n, 1);
        for bad in ["", "K", "C2", "K0", "K_3", "Q3", "K999", "C3_3", "é5"] {
            assert!(named_graph(bad).is_none(), "{bad}");
        }
    }
}
