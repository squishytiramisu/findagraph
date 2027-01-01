//! Branchwidth: tree layouts of the edges, solved over vertex sets.
//!
//! In a tree whose leaves are the edges, each tree edge `e` splits the graph edges in two parts
//! that share the vertices `M(e)`, and pays `|M(e)|`. There can be many edges, but only the
//! vertices matter. An edge with both ends in some `M(e)` can be hung there for free, so one side
//! of `e` is described by the vertices `C` that occur only on that side, and each component of
//! `C` can be built on its own. A connected set `C` with border `S` is good if `|S| <= p` and
//! there is a nonempty `F` in `C` (the vertices completed by the last join) such that
//!
//! - all components of `C - F` are good, and
//! - `S` has disjoint subsets `A` and `B` with at least `|F| + |S| - p` vertices each, where no
//!   component borders on both. The join is then between `M = F + S - A` and `M = F + S - B`.
//!
//! The graph has branchwidth at most `p >= 2` if some set `X` leaves only good components and has
//! three disjoint subsets of at least `|X| - p` vertices, one of which each component avoids.
//! Any clique can be assumed to be in `X`, and no good set needs to be considered whose closed
//! neighborhood is the whole graph: the join at the end of a tree edge with vertices strictly on
//! both sides has only such sets around it, and one can walk from it to the clique.

use super::line::Stop;
use super::set::{components, earlier_twins, largest_clique, neighborhood, Set, SetMap, MAX_BYTES};
use std::rc::Rc;

/// Up to this many vertices, sets may be checked when they are first needed. The recursion is as deep
/// as the number of vertices, so in larger graphs all sets are checked beforehand, small ones first.
const MAX_ON_DEMAND: usize = 64;

/// Number of cuts tried on demand before all sets are checked, small ones first.
const FIRST_TRIES: u64 = 20_000;

/// If more sets than this are good, listing them all takes longer than checking on demand.
const MAX_LISTED: usize = 500;

struct Branches<'a, const W: usize> {
    rows: &'a [Set<W>],
    /// Each vertex with all others that it can be swapped with.
    twins: Vec<Set<W>>,
    limit: usize,
    /// Connected sets with a small border, and whether they are good.
    good: SetMap<Set<W>, bool>,
    /// Whether to check a set that is not in the table, or else to take it as not good.
    on_demand: bool,
    /// Number of cuts that may still be tried.
    tries: u64,
}

/// Whether disjoint sets of `need` vertices each can be picked from the `free` sets so that each
/// trace avoids one of them.
fn picks<const W: usize, const K: usize>(free: [Set<W>; K], traces: &[Set<W>], need: usize) -> bool {
    // By Hall's theorem, any few of the sets must have enough vertices together.
    let enough = (1..1usize << K).all(|some| {
        let union = (0..K).filter(|i| some >> i & 1 == 1).fold(Set::EMPTY, |acc, i| acc | free[i]);
        union.len() >= need * some.count_ones() as usize
    });
    if !enough {
        return false;
    }
    let Some(at) = traces.iter().position(|trace| free.iter().all(|f| f.meets(trace))) else { return true };
    let (trace, others) = (&traces[at], &traces[at + 1..]);
    (0..K).any(|i| {
        // Sets that are still the same can be exchanged.
        if free[..i].contains(&free[i]) {
            return false;
        }
        let mut next = free;
        next[i] = next[i] - *trace;
        picks(next, others, need)
    })
}

impl<const W: usize> Branches<'_, W> {
    /// List all connected sets outside the clique with at most `limit` neighbors and some vertex
    /// that is neither in the set nor next to it.
    fn candidates(&self, clique: &Set<W>) -> Result<Vec<Set<W>>, Stop> {
        let all = Set::first(self.rows.len());
        let mut out = Vec::new();
        for start in (all - *clique).iter() {
            let barred = *clique | Set::first(start);
            let mut stack = vec![(Set::one(start), self.rows[start], barred)];
            while let Some((set, around, barred)) = stack.pop() {
                let border = around - set;
                if (border & barred).len() > self.limit || (set | border) == all {
                    continue;
                }
                let Some(v) = (border - barred).min() else {
                    out.push(set);
                    if out.len() * (16 * W + 8) > MAX_BYTES {
                        return Err(Stop::Memory);
                    }
                    continue;
                };
                stack.push((set, around, barred.with(v)));
                stack.push((set.with(v), around | self.rows[v], barred));
            }
        }
        out.sort_by_cached_key(Set::len);
        Ok(out)
    }

    fn is_known_good(&mut self, set: &Set<W>) -> bool {
        if let Some(&good) = self.good.get(set) {
            return good;
        }
        if !self.on_demand {
            return false;
        }
        // Not good until shown: it has to be cut into smaller sets first.
        self.good.insert(*set, false);
        let border = neighborhood(self.rows, set) - *set;
        let good = border.len() <= self.limit
            && (*set | border) != Set::first(self.rows.len())
            && self.is_good(set, &border, None);
        self.good.insert(*set, good);
        good
    }

    /// Whether some set of at most `most` vertices with `cut` in it, and otherwise from `open`,
    /// leaves only good components of `inside` and passes the test `joins(cut, borders)`.
    fn separates(
        &mut self,
        inside: &Set<W>,
        cut: Set<W>,
        mut open: Set<W>,
        most: usize,
        joins: &impl Fn(&Set<W>, &[Set<W>]) -> bool,
    ) -> bool {
        if self.tries == 0 {
            return false;
        }
        self.tries -= 1;
        let mut borders: Vec<Set<W>> = Vec::new();
        let mut bad: Option<Set<W>> = None;
        for part in components(self.rows, *inside - cut) {
            if self.is_known_good(&part) {
                borders.push(neighborhood(self.rows, &part) - part);
            } else {
                // The cut must hit this component, so the fewest choices are in the smallest.
                let choices = part & open;
                if bad.is_none_or(|b| choices.len() < b.len()) {
                    bad = Some(choices);
                }
            }
        }
        if bad.is_none() && !cut.is_empty() && joins(&cut, &borders) {
            return true;
        }
        if cut.len() >= most {
            return false;
        }
        for v in bad.unwrap_or(open & (*inside - cut)).iter() {
            if !open.has(v) {
                continue;
            }
            // A cut with a twin of v but without v is like one with v, and those come now.
            let others = open - self.twins[v];
            if self.separates(inside, cut.with(v), open.without(v), most, joins) {
                return true;
            }
            open = others;
        }
        false
    }

    /// The same question if all good sets inside `rest` are listed, each with its border: every
    /// vertex is in the cut or in one of them, and the border of that is in the cut.
    fn divides(
        &self,
        rest: Set<W>,
        cut: Set<W>,
        listed: &[(Set<W>, Set<W>)],
        most: usize,
        joins: &impl Fn(&Set<W>, &[Set<W>]) -> bool,
    ) -> bool {
        let usable = |listed: &[(Set<W>, Set<W>)], rest: &Set<W>, cut: &Set<W>| {
            // Neighbors in `rest` go to the cut; sets chosen earlier have theirs there already.
            let fits = |(set, border): &&(Set<W>, Set<W>)| {
                set.within(rest) && (*cut | (*border & *rest)).len() <= most
            };
            Rc::new(listed.iter().filter(fits).copied().collect::<Vec<_>>())
        };
        // What is still to be divided, the cut, the borders of the sets chosen, and the usable sets.
        let mut stack = vec![(rest, cut, Vec::new(), usable(listed, &rest, &cut))];
        while let Some((rest, cut, borders, listed)) = stack.pop() {
            let listed = usable(&listed, &rest, &cut);
            let mut covered = [Set::<W>::EMPTY; 2];
            for (set, _) in listed.iter() {
                covered[1] = covered[1] | (covered[0] & *set);
                covered[0] = covered[0] | *set;
            }
            let forced = rest - covered[0];
            let (cut, rest) = (cut | forced, rest - forced);
            if cut.len() > most {
                continue;
            }
            if !forced.is_empty() {
                stack.push((rest, cut, borders, listed));
                continue;
            }
            // Prefer a vertex that is in one good set only.
            let Some(v) = (rest - covered[1]).min().or(rest.min()) else {
                if !cut.is_empty() && joins(&cut, &borders) {
                    return true;
                }
                continue;
            };
            if cut.len() < most {
                stack.push((rest.without(v), cut.with(v), borders.clone(), Rc::clone(&listed)));
            }
            for (set, border) in listed.iter().filter(|(set, _)| set.has(v)) {
                let mut borders = borders.clone();
                if !borders.contains(border) {
                    borders.push(*border);
                }
                stack.push((rest - *set - *border, cut | (*border & rest), borders, Rc::clone(&listed)));
            }
        }
        false
    }

    /// Answer with one of the two searches.
    fn falls_apart(
        &mut self,
        inside: &Set<W>,
        cut: Set<W>,
        most: usize,
        listed: Option<&[(Set<W>, Set<W>)]>,
        joins: &impl Fn(&Set<W>, &[Set<W>]) -> bool,
    ) -> bool {
        match listed {
            Some(list) => self.divides(*inside - cut, cut, list, most, joins),
            None => self.separates(inside, cut, *inside - cut, most, joins),
        }
    }

    fn is_good(&mut self, set: &Set<W>, border: &Set<W>, listed: Option<&[(Set<W>, Set<W>)]>) -> bool {
        let most = self.limit - border.len().div_ceil(2);
        if set.len() <= most {
            return true;
        }
        // If the whole border fits next to F, a single vertex will do for F: take one at a time.
        if border.len() < self.limit
            && set.iter().any(|v| components(self.rows, set.without(v)).all(|part| self.is_known_good(&part)))
        {
            return true;
        }
        let (border, limit) = (*border, self.limit);
        self.falls_apart(set, Set::EMPTY, most, listed, &|cut, borders| {
            let need = (cut.len() + border.len()).saturating_sub(limit);
            let traces: Vec<Set<W>> = borders.iter().map(|b| *b & border).collect();
            need > 0 && picks([border; 2], &traces, need)
        })
    }

    /// Whether the graph falls apart into good sets.
    fn is_done(&mut self, clique: &Set<W>, listed: Option<&[(Set<W>, Set<W>)]>) -> bool {
        let (all, limit) = (Set::first(self.rows.len()), self.limit);
        self.falls_apart(&all, *clique, 3 * limit / 2, listed, &|cut, borders| {
            let need = cut.len().saturating_sub(limit);
            need == 0 || picks([*cut; 3], borders, need)
        })
    }
}

/// Whether the branchwidth is at most `limit`, which must be at least 2.
fn branches_within<const W: usize>(rows: &[Set<W>], limit: usize, clique: &Set<W>) -> Result<bool, Stop> {
    let mut twins: Vec<Set<W>> = (0..rows.len()).map(Set::one).collect();
    for (v, earlier) in earlier_twins(rows).into_iter().enumerate() {
        for u in earlier.iter() {
            twins[u] = twins[u].with(v);
            twins[v] = twins[v].with(u);
        }
    }
    let on_demand = rows.len() <= MAX_ON_DEMAND;
    let mut search = Branches { rows, twins, limit, good: SetMap::default(), on_demand, tries: FIRST_TRIES };
    // If the limit is not tight, there are many good sets, and checking few of them is enough.
    if on_demand {
        let done = search.is_done(clique, None);
        if done || search.tries > 0 {
            return Ok(done);
        }
        search.good.clear();
    }
    // If it is tight, few sets are good, and the list of them shows soon what cannot be.
    search.on_demand = false;
    search.tries = u64::MAX;
    let mut listed: Vec<(Set<W>, Set<W>)> = Vec::new();
    for set in search.candidates(clique)? {
        let border = neighborhood(rows, &set) - set;
        let good = search.is_good(&set, &border, Some(&listed));
        search.good.insert(set, good);
        if good {
            listed.push((set, border));
        }
        if on_demand && listed.len() > MAX_LISTED {
            search.on_demand = true;
            return Ok(search.is_done(clique, None));
        }
    }
    Ok(search.is_done(clique, Some(&listed)))
}

/// Branchwidth of a graph that no single vertex separates, if it has treewidth `width >= 3`.
pub fn branchwidth<const W: usize>(rows: &[Set<W>], width: u32) -> Result<u32, Stop> {
    // width + 1 <= 3/2 branchwidth, and branchwidth <= width + 1.
    let clique = largest_clique(rows);
    for limit in (2 * (width + 1)).div_ceil(3)..=width {
        if branches_within(rows, limit as usize, &clique)? {
            return Ok(limit);
        }
    }
    Ok(width + 1)
}
