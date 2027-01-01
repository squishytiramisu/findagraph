//! Laws of the algebras, and folds against searches.

use super::super::fold::check_laws;
use super::super::local::{optimum_on, Matching, Unmatched};
use super::super::semiring::{Maximize, Minimize};
use super::directed::{feedback_table, Ranking};
use super::hyper::{colors_by_fold, most_disjoint, weak_colors, Transversal};
use super::signs::{balancing, conflicts_of_signs, frustration_by_fold, least_frustration};
use super::tour::{Tour, TourSearch};
use super::*;
use crate::graph::builders::Rng;
use crate::props::cliques::independence_number;

const MATCHING: Matching = Matching(Unmatched::Any);

fn orders(n: usize) -> [Vec<usize>; 3] {
    [(0..n).collect(), (0..n).rev().collect(), (0..n).map(|i| i / 2 + i % 2 * n.div_ceil(2)).collect()]
}

fn random(kind: Kind, n: usize, p: f64, rng: &mut Rng, label: impl Fn(&mut Rng) -> i64) -> Structure {
    let mut s = Structure::empty(kind, n);
    for u in 0..n as u32 {
        for v in u + 1..n as u32 {
            if rng.next_f64() < p {
                let label = label(rng);
                s.cells.push(Cell { ends: vec![u, v], label });
            }
        }
    }
    s
}

fn sign(rng: &mut Rng) -> i64 {
    1 - 2 * rng.next_usize(2) as i64
}

#[test]
fn values_do_not_depend_on_the_order() {
    let mut rng = Rng::new(5);
    let signed = random(Kind::Signed, 7, 0.6, &mut rng, sign);
    check_laws(&balancing(), &signed, &orders(7));
    let weighted = random(Kind::Weighted, 6, 0.7, &mut rng, |rng| rng.next_usize(4) as i64);
    check_laws(&MATCHING, &weighted, &orders(6));
    check_laws(&Tour, &weighted, &orders(6));
    let fano = Structure::parse("hypergraph 7: 0-1-2 0-3-4 0-5-6 1-3-5 1-4-6 2-3-6 2-4-5").unwrap();
    check_laws(&Transversal, &fano, &orders(7));
    check_laws(&MATCHING, &fano, &orders(7));
    // The other two do not count, but what they find must not depend on the order either.
    let digraph = random(Kind::Directed, 7, 0.8, &mut rng, |_| 1);
    for order in orders(7) {
        let term = Term::with_order(&digraph, &order).unwrap();
        assert_eq!(optimum_on(&Ranking, &Minimize, &digraph, &term, |x| x.0), feedback_arc_number(&digraph, &[]));
        let term = Term::with_order(&fano, &order).unwrap();
        assert_eq!(colors_by_fold(&fano, &term), num(3));
    }
}

// Folds and searches are independent of each other, so each checks the other.

#[test]
fn hypergraph_folds_agree_with_searches() {
    let mut rng = Rng::new(3);
    for round in 0..60 {
        let mut h = Structure::empty(Kind::Hyper, 9);
        for _ in 0..6 + round % 12 {
            let ends: BTreeSet<u32> = (0..2 + rng.next_usize(3)).map(|_| rng.next_usize(9) as u32).collect();
            h.cells.push(Cell { ends: ends.into_iter().collect(), label: 1 });
        }
        h.cells.sort();
        h.cells.dedup();
        let term = Term::new(&h).unwrap();
        let met = optimum_on(&Transversal, &Minimize, &h, &term, |x| x.0);
        assert_eq!(met, transversal_number(&h, &[]), "{h}");
        let packed = optimum_on(&MATCHING, &Maximize, &h, &term, |x| x.0);
        assert_eq!(packed, num(most_disjoint::<u128>(&h, h.n)), "{h}");
        h.cells.retain(|c| c.ends.len() > 1);
        assert_eq!(colors_by_fold(&h, &Term::new(&h).unwrap()), num(weak_colors::<u128>(&h)), "{h}");
    }
}

#[test]
fn folds_agree_with_searches() {
    let mut rng = Rng::new(9);
    for round in 0..60 {
        let p = [0.3, 0.5, 0.9][round % 3];
        let s = random(Kind::Signed, 10, p, &mut rng, sign);
        let term = Term::new(&s).unwrap();
        assert_eq!(frustration_by_fold(&s, &term), num(least_frustration(&s)), "{s}");
        let independent = independence_number(&conflicts_of_signs(&s).to_graph::<u128>());
        assert_eq!(optimum_on(&balancing(), &Minimize, &s, &term, |x| x.0), num(s.n - independent), "{s}");

        let w = random(Kind::Weighted, 9, p, &mut rng, |rng| rng.next_usize(40) as i64 - 8);
        let term = Term::new(&w).unwrap();
        let packed = optimum_on(&MATCHING, &Maximize, &w, &term, |x| x.0);
        assert_eq!(max_weight_matching(&w, &[]), packed, "{w}");
        let toured = optimum_on(&Tour, &Minimize, &w, &term, |x| x.0);
        let searched = TourSearch::new(&w).solve().map_or(Value::Undefined, |x| Value::Num(x as f64));
        assert_eq!(searched, toured, "{w}");

        let mut d = random(Kind::Directed, 8, p, &mut rng, |_| 1);
        d.cells.iter_mut().filter(|_| rng.next_usize(2) == 0).for_each(|c| c.ends.reverse());
        let term = Term::new(&d).unwrap();
        assert_eq!(optimum_on(&Ranking, &Minimize, &d, &term, |x| x.0), num(feedback_table(&d).into()), "{d}");
    }
}
