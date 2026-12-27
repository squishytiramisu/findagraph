//! Tree-shaped constructions, grown from the leaves.
//!
//! A piece is a connected vertex set that is finished: it only still matters through its border,
//! the vertices outside with a neighbor in it. Pieces that do not touch are put side by side in a
//! union, and a union is closed into a larger piece by the next node of the tree. Only sets that
//! can be built within the limit are ever looked at, which are few when the graph is sparse or
//! the limit is tight.

use super::line::Stop;
use super::set::{neighborhood, Set, SetOf, MAX_BYTES};

pub const NONE: u32 = u32::MAX;

pub struct Union<const W: usize> {
    pub set: Set<W>,
    pub border: Set<W>,
    /// Vertices in the border of every piece.
    pub shared: Set<W>,
    /// Largest grade of a piece.
    pub grade: u32,
    /// The union without its last piece, and that piece.
    pub before: u32,
    pub piece: u32,
}

pub struct Piece<const W: usize> {
    pub set: Set<W>,
    pub border: Set<W>,
    pub grade: u32,
    /// The union it was closed from, and the vertex that closed it (or `NONE`).
    pub union: u32,
    pub closer: u32,
}

pub trait Growth<const W: usize> {
    /// Whether a union or piece with this border can be part of a construction.
    fn fits(&mut self, border: &Set<W>, grade: u32) -> bool;

    /// Whether one last node can hold all vertices outside a union.
    fn finishes(&mut self, rest: &Set<W>, grade: u32) -> bool;

    /// Emit the sets that one node makes of a union, with the vertex that closes it.
    fn close(&mut self, union: &Union<W>, emit: &mut impl FnMut(Set<W>, u32));

    /// Whether a new set can be a piece.
    fn accepts(&mut self, set: &Set<W>, border: &Set<W>) -> bool;

    /// How much the grade of a piece exceeds that of its union.
    const STEP: u32;

    /// Fewest vertices that the borders of two pieces of a union share.
    const SHARED: usize;

    /// Size above which no border fits at this grade.
    fn room(&self, grade: u32) -> usize;
}

/// All pieces and unions of a successful construction.
pub struct Grown<const W: usize> {
    pub pieces: Vec<Piece<W>>,
    pub unions: Vec<Union<W>>,
    /// The union that the last node completes.
    pub last: u32,
}

/// Unions by the size of their border and the vertices in it. Two borders of size `a` and `b` that
/// fit together in `room` vertices share at least `a + b - room`, so to find the partners of a
/// border it is enough to look at a few of its vertices.
struct Index {
    room: usize,
    /// Lists for `size * n + vertex`.
    lists: Vec<Vec<u32>>,
    /// Lists of all unions, by size.
    sizes: Vec<Vec<u32>>,
    n: usize,
}

impl Index {
    fn new(n: usize, room: usize) -> Self {
        let room = room.min(n);
        Index { room, n, lists: vec![Vec::new(); (room + 1) * n], sizes: vec![Vec::new(); room + 1] }
    }

    fn insert<const W: usize>(&mut self, border: &Set<W>, at: u32) {
        let size = border.len();
        self.sizes[size].push(at);
        border.iter().for_each(|v| self.lists[size * self.n + v].push(at));
    }

    /// Collect the unions that may fit together with this border, and return how many were read.
    fn partners<const W: usize>(
        &self,
        border: &Set<W>,
        room: usize,
        shared: usize,
        unions: &[Union<W>],
        out: &mut Vec<u32>,
    ) -> u64 {
        out.clear();
        out.push(0);
        let own = border.len();
        let mut read = 0;
        for size in 1..=room.min(self.room) {
            if self.sizes[size].is_empty() {
                continue;
            }
            let need = (own + size).saturating_sub(room).max(shared);
            if need > own.min(size) {
                continue;
            }
            let list = |v: usize| &self.lists[size * self.n + v];
            let mut probes: Vec<usize> = border.iter().collect();
            probes.sort_by_key(|&v| list(v).len());
            probes.truncate((own + 1).saturating_sub(need));
            let total: usize = probes.iter().map(|&v| list(v).len()).sum();
            if need == 0 || total >= self.sizes[size].len() {
                read += self.sizes[size].len();
                out.extend(&self.sizes[size]);
                continue;
            }
            read += total;
            let mut before = Set::<W>::EMPTY;
            for v in probes {
                out.extend(list(v).iter().filter(|&&at| !unions[at as usize].border.meets(&before)));
                before = before.with(v);
            }
        }
        read as u64
    }
}

/// Build the graph from single vertices, or return `None` if the rule does not allow it.
pub fn grow<const W: usize, G: Growth<W>>(
    rows: &[Set<W>],
    rule: &mut G,
    budget: &mut u64,
) -> Result<Option<Grown<W>>, Stop> {
    let all = Set::first(rows.len());
    let mut known = SetOf::default();
    let mut pieces: Vec<Piece<W>> = Vec::new();
    let empty =
        Union { set: Set::EMPTY, border: Set::EMPTY, shared: all, grade: 0, before: NONE, piece: NONE };
    let mut unions = vec![empty];
    for v in 0..rows.len() {
        let set = Set::one(v);
        if rule.fits(&rows[v], 1) && rule.accepts(&set, &rows[v]) {
            known.insert(set);
            pieces.push(Piece { set, border: rows[v], grade: 1, union: 0, closer: v as u32 });
        }
    }
    let mut index = Index::new(rows.len(), rule.room(0));
    let mut partners = Vec::new();
    let mut at = 0;
    let mut work = 0u64;
    while at < pieces.len() {
        let (set, border, grade) = (pieces[at].set, pieces[at].border, pieces[at].grade);
        work += index.partners(&border, rule.room(grade), G::SHARED, &unions, &mut partners);
        for &before in &partners {
            let u = &unions[before as usize];
            if set.meets(&(u.set | u.border)) {
                continue;
            }
            let joined = Union {
                set: u.set | set,
                border: u.border | border,
                shared: u.shared & border,
                grade: u.grade.max(grade),
                before,
                piece: at as u32,
            };
            if !rule.fits(&joined.border, joined.grade) {
                continue;
            }
            let last = unions.len() as u32;
            if rule.finishes(&(all - joined.set), joined.grade) {
                unions.push(joined);
                return Ok(Some(Grown { pieces, unions, last }));
            }
            rule.close(&joined, &mut |set, closer| {
                if known.contains(&set) {
                    return;
                }
                known.insert(set);
                pieces.push(Piece {
                    set,
                    border: Set::EMPTY,
                    grade: joined.grade + G::STEP,
                    union: last,
                    closer,
                });
            });
            // Sets that turn out not to be pieces stay known, so that they are checked once.
            let mut i = pieces.len();
            while i > at + 1 && pieces[i - 1].union == last {
                i -= 1;
                let border = neighborhood(rows, &pieces[i].set) - pieces[i].set;
                pieces[i].border = border;
                if !(rule.fits(&border, pieces[i].grade) && rule.accepts(&pieces[i].set, &border)) {
                    pieces.swap_remove(i);
                }
            }
            index.insert(&joined.border, last);
            unions.push(joined);
            work += 256;
        }
        if work >= 256 {
            if *budget < work / 256 {
                return Err(Stop::Budget);
            }
            *budget -= work / 256;
            work %= 256;
        }
        let entry = std::mem::size_of::<Union<W>>() + 4 * index.room;
        if unions.capacity() * entry > MAX_BYTES {
            return Err(Stop::Memory);
        }
        at += 1;
    }
    Ok(None)
}
