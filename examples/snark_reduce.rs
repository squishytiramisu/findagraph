//! Looks for reducible configurations of the Fan-Raspaud (#99) and Berge-Fulkerson (#98)
//! conjectures, and writes a table and one certificate for each reduction found.
//!
//! A piece `C` is reducible if every way the rest of a graph can connect the legs of `C` admits a
//! smaller piece `C'` that keeps the graph bridgeless and whose relation lies in the relation of
//! `C`, or misses the Kempe set of `C`. Then a smallest counterexample does not contain `C`.
//! "Not reduced" only means that no replacement below the listed order works.

use findagraph::cat::multipole::{BergeFulkerson, Edge, Endpoint, FanRaspaud, LabelSystem, Multipole};
use findagraph::cat::multipole::reduce::{
    enumerate_smaller_kpoles, prepare_candidates, try_reduce, two_cycles_sharing_2path,
    two_cycles_sharing_3path, two_cycles_sharing_edge, EnumerateOptions, ReductionCertificate,
};
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::time::Instant;
use std::{env, fs, thread};

const PETERSEN_G6: &str = "IheA@GUAo";
const FLOWER_J5_G6: &str = "Ss@HOo?@GD?K???C_@O?K??@?@G_@P??o";

type Pair = (usize, usize);

/// A configuration, and how many configurations of its parent graph are equivalent to it.
struct Piece {
    name: String,
    multipole: Multipole,
    copies: usize,
}

struct Row {
    piece: String,
    order: usize,
    copies: usize,
    relation: usize,
    kempe: usize,
    certificate: Option<ReductionCertificate>,
}

struct Batch {
    problem: &'static str,
    legs: usize,
    /// Replacements have fewer vertices than this, and fewer than the piece.
    below: usize,
    candidates: usize,
    rows: Vec<Row>,
}

fn edge_pairs(m: &Multipole) -> Vec<Pair> {
    m.edges()
        .iter()
        .filter_map(|e| match (e.a, e.b) {
            (Endpoint::Vertex(u), Endpoint::Vertex(v)) => Some((u.min(v), u.max(v))),
            _ => None,
        })
        .collect()
}

fn from_pairs(n: usize, pairs: &[Pair]) -> Result<Multipole, String> {
    let edges = pairs.iter().map(|&(u, v)| Edge { a: Endpoint::Vertex(u), b: Endpoint::Vertex(v) });
    Multipole::new(n, 0, edges.collect())
}

/// All automorphisms of a closed simple graph, by extending partial maps vertex by vertex.
fn automorphisms(m: &Multipole) -> Vec<Vec<usize>> {
    fn extend(adj: &[Vec<bool>], map: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        let v = map.len();
        if v == adj.len() {
            out.push(map.clone());
            return;
        }
        for w in 0..adj.len() {
            if !map.contains(&w) && (0..v).all(|u| adj[u][v] == adj[map[u]][w]) {
                map.push(w);
                extend(adj, map, out);
                map.pop();
            }
        }
    }
    let n = m.num_vertices();
    let mut adj = vec![vec![false; n]; n];
    for (u, v) in edge_pairs(m) {
        adj[u][v] = true;
        adj[v][u] = true;
    }
    let mut out = Vec::new();
    extend(&adj, &mut Vec::new(), &mut out);
    out
}

/// One set of `size` pairwise disjoint edges from each orbit of the automorphism group, with the
/// size of the orbit.
fn matchings_up_to_symmetry(m: &Multipole, size: usize) -> Vec<(Vec<Pair>, usize)> {
    fn extend(pairs: &[Pair], from: usize, size: usize, set: &mut Vec<Pair>, out: &mut Vec<Vec<Pair>>) {
        if set.len() == size {
            out.push(set.clone());
            return;
        }
        for i in from..pairs.len() {
            let (u, v) = pairs[i];
            if set.iter().all(|&(a, b)| a != u && a != v && b != u && b != v) {
                set.push((u, v));
                extend(pairs, i + 1, size, set, out);
                set.pop();
            }
        }
    }
    let mut pairs = edge_pairs(m);
    pairs.sort_unstable();
    let mut sets = Vec::new();
    extend(&pairs, 0, size, &mut Vec::new(), &mut sets);
    let group = automorphisms(m);
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for set in sets {
        if seen.contains(&set) {
            continue;
        }
        let orbit: BTreeSet<Vec<Pair>> = group
            .iter()
            .map(|g| {
                let mut image: Vec<Pair> =
                    set.iter().map(|&(u, v)| (g[u].min(g[v]), g[u].max(g[v]))).collect();
                image.sort_unstable();
                image
            })
            .collect();
        out.push((set, orbit.len()));
        seen.extend(orbit);
    }
    out
}

fn without_edges(m: &Multipole, cut: &[Pair]) -> Result<Multipole, String> {
    let pairs = edge_pairs(m);
    let find = |e: &Pair| pairs.iter().position(|p| p == e).ok_or(format!("no edge {e:?}"));
    m.remove_edges(&cut.iter().map(find).collect::<Result<Vec<_>, _>>()?)
}

fn named(name: &str, multipole: Multipole) -> Piece {
    Piece { name: name.to_string(), multipole, copies: 1 }
}

/// The graph without `size` disjoint edges, once for each class of such edge sets.
fn edge_deletions(name: &str, m: &Multipole, size: usize) -> Result<Vec<Piece>, String> {
    matchings_up_to_symmetry(m, size)
        .into_iter()
        .map(|(set, copies)| {
            let cut: Vec<String> = set.iter().map(|(u, v)| format!("{u}-{v}")).collect();
            Ok(Piece {
                name: format!("{name} minus edges {}", cut.join(", ")),
                multipole: without_edges(m, &set)?,
                copies,
            })
        })
        .collect()
}

fn pieces(legs: usize) -> Result<Vec<Piece>, String> {
    let petersen = Multipole::from_graph6(PETERSEN_G6)?;
    let k33_pairs: Vec<Pair> = (0..3).flat_map(|u| (3..6).map(move |v| (u, v))).collect();
    let k33 = from_pairs(6, &k33_pairs)?;
    let heawood_pairs: Vec<Pair> = (0..14)
        .map(|u| (u, (u + 1) % 14))
        .chain((0..14).step_by(2).map(|u| (u, (u + 5) % 14)))
        .collect();
    let heawood = from_pairs(14, &heawood_pairs)?;
    let first = edge_pairs(&petersen)[0];
    let next = |v: usize, not: usize| {
        edge_pairs(&petersen)
            .into_iter()
            .find_map(|(a, b)| match (a == v, b == v) {
                (true, _) if b != not => Some(b),
                (_, true) if a != not => Some(a),
                _ => None,
            })
            .expect("a cubic graph has another neighbour")
    };
    let third = next(first.1, first.0);
    let far = (0..10)
        .find(|&v| v != 0 && !edge_pairs(&petersen).contains(&(0, v)))
        .expect("the Petersen graph is not complete");
    let mut out = match legs {
        4 => vec![
            named("4-cycle", Multipole::cycle(4)?),
            named("Petersen minus an edge and its ends", petersen.remove_vertices(&[first.0, first.1])?),
            named("Heawood minus an edge and its ends", heawood.remove_vertices(&[0, 1])?),
        ],
        5 => vec![
            named("5-cycle", Multipole::cycle(5)?),
            named("K3,3 minus a 3-vertex path", k33.remove_vertices(&[0, 3, 1])?),
            named("5-cycles sharing a 2-path", two_cycles_sharing_2path(5, 5)?),
            named("5-cycle and 6-cycle sharing a 3-path", two_cycles_sharing_3path(5, 6)?),
            named("Petersen minus a 3-vertex path", petersen.remove_vertices(&[first.0, first.1, third])?),
        ],
        6 => vec![
            named("6-cycle", Multipole::cycle(6)?),
            named("5-cycles sharing an edge", two_cycles_sharing_edge(5, 5)?),
            named("5-cycle and 6-cycle sharing a 2-path", two_cycles_sharing_2path(5, 6)?),
            named("6-cycles sharing a 3-path", two_cycles_sharing_3path(6, 6)?),
            named("Petersen minus two vertices at distance 2", petersen.remove_vertices(&[0, far])?),
        ],
        _ => return Err(format!("no pieces with {legs} legs")),
    };
    if legs.is_multiple_of(2) {
        out.extend(edge_deletions("Petersen", &petersen, legs / 2)?);
    }
    if legs == 4 {
        let j5 = Multipole::from_graph6(FLOWER_J5_G6)?;
        out.extend(edge_deletions("Flower snark J5", &j5, 2)?);
    }
    Ok(out)
}

fn run<S: LabelSystem>(problem: &'static str, sys: &S, legs: usize, below: usize) -> Result<Batch, String> {
    let options = EnumerateOptions::all_loopless(below);
    let candidates = prepare_candidates(&enumerate_smaller_kpoles(legs, &options)?, sys)?;
    let mut rows = Vec::new();
    for p in pieces(legs)? {
        let relation = findagraph::cat::multipole::relation(&p.multipole, sys, false)?;
        let kempe = findagraph::cat::multipole::reduce::kempe_closure(&relation, sys)?;
        rows.push(Row {
            order: p.multipole.num_vertices(),
            copies: p.copies,
            relation: relation.len(),
            kempe: kempe.len(),
            certificate: try_reduce(&p.name, &p.multipole, sys, &candidates, true)?,
            piece: p.name,
        });
    }
    Ok(Batch { problem, legs, below, candidates: candidates.len(), rows })
}

fn report(batches: &[Batch]) -> String {
    let mut s = String::from("# Reducible configurations\n\nWritten by `cargo run --release --example snark_reduce`.\n");
    for b in batches {
        let _ = write!(
            s,
            "\n## {}, {} legs\n\n{} replacements with a nonempty relation and fewer than {} vertices.\n\n\
             | Piece | Copies | Order | Relation | Kempe set | Result |\n| --- | ---: | ---: | ---: | ---: | --- |\n",
            b.problem, b.legs, b.candidates, b.below
        );
        for r in &b.rows {
            let result = r.certificate.as_ref().map_or("not reduced", |c| match c.mode.as_str() {
                "direct_containment" => "reducible by containment",
                "kempe_empty" => "reducible, Kempe set empty",
                _ => "reducible by Kempe swaps",
            });
            let _ = writeln!(
                s,
                "| {} | {} | {} | {} | {} | {result} |",
                r.piece, r.copies, r.order, r.relation, r.kempe
            );
        }
    }
    s
}

fn main() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let mut out_dir = PathBuf::from("research/snark-cluster/reduce");
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--out-dir" => out_dir = args.next().ok_or("missing value for --out-dir")?.into(),
            _ => return Err("usage: snark_reduce [--out-dir DIR]".to_string()),
        }
    }
    let start = Instant::now();
    // A smallest counterexample to #98 is cyclically 5-edge-connected, so 4 legs only matter for #99.
    let jobs: Vec<Box<dyn FnOnce() -> Result<Batch, String> + Send>> = vec![
        Box::new(|| run("Fan-Raspaud (#99)", &FanRaspaud, 4, 7)),
        Box::new(|| run("Fan-Raspaud (#99)", &FanRaspaud, 5, 7)),
        Box::new(|| run("Fan-Raspaud (#99)", &FanRaspaud, 6, 6)),
        Box::new(|| run("Berge-Fulkerson (#98)", &BergeFulkerson, 5, 7)),
        Box::new(|| run("Berge-Fulkerson (#98)", &BergeFulkerson, 6, 6)),
    ];
    let batches: Vec<Batch> = thread::scope(|scope| {
        let handles: Vec<_> = jobs.into_iter().map(|job| scope.spawn(job)).collect();
        handles.into_iter().map(|h| h.join().map_err(|_| "a batch panicked".to_string())?).collect::<Result<_, _>>()
    })?;
    let table = report(&batches);
    let certificates: Vec<String> = batches
        .iter()
        .flat_map(|b| &b.rows)
        .filter_map(|r| r.certificate.as_ref().map(ReductionCertificate::to_json))
        .collect();
    let write = |name: &str, text: String| {
        fs::write(out_dir.join(name), text).map_err(|e| format!("cannot write {name}: {e}"))
    };
    fs::create_dir_all(&out_dir).map_err(|e| format!("cannot make {}: {e}", out_dir.display()))?;
    write("results.md", table.clone())?;
    write("certificates.json", format!("[{}]\n", certificates.join(",\n")))?;
    print!("{table}");
    eprintln!("{} certificates in {:.1} s", certificates.len(), start.elapsed().as_secs_f64());
    Ok(())
}
