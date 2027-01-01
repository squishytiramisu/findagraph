//! Decides for all graphs of small carving width at once whether one avoids chosen cycle lengths.
//!
//! As in [`super::multipole_closure`], pieces with open edges are joined in every possible way as
//! long as at most `width` edges stay open, starting from single vertices. Here a piece is described
//! by its *signature*. A cycle that enters a piece crosses it in a few disjoint paths between open
//! edges. For each way to pair up some of the open edges, the signature has the set of total lengths
//! of such paths. Half of an open edge counts as length 1/2, so a path through `a` edges of the piece
//! has length `a + 1`, and lengths add up when pieces are joined. Lengths that are too long for a
//! forbidden cycle are left out.
//!
//! **Smaller signatures are better.** If one piece has all its lengths among those of another, up to
//! the order of the open edges, and no more vertices, then it can replace the other piece in every
//! graph. No cycle length appears that was not there before, and the degrees stay in their range. So
//! the other piece is dropped.
//!
//! **Connected pieces are enough.** A 2-connected graph has a carving of smallest width in which both
//! sides of every cut are connected (Seymour and Thomas, Call routing and the ratcatcher,
//! Combinatorica 14, 1994). For another connected graph, choose a vertex `r` as the root. Let `v` be a
//! vertex, and take the blocks at `v` that lead away from `r`. The carving of such a block, cut open
//! at the leaf `v`, puts together the block without `v`, where every other vertex brings along what
//! hangs from it. Then `v` is joined to these pieces one after the other. All pieces are connected,
//! and at most as many edges are open as in the carving of the block or at `v`.
//!
//! **No graph of any size.** Pieces are made in order of size. Let `s` be the size of the largest
//! piece that was kept. If no piece was kept among those with `s + 1` to `2s` vertices, then none will
//! ever be: by induction, both parts of a larger one can be replaced by pieces of size at most `s`.
//!
//! **A smallest graph.** Let `G` be a smallest graph, with `n >= 3` vertices, and suppose first that
//! it is 2-connected. Some edge of its carving has at least `n / 3` vertices on both sides, so `G` is
//! made of two pieces with at most `2n / 3` vertices each. The same works for other graphs unless the
//! edge separates the branches at a cut vertex `v`. Then join the largest branch last. If it has at
//! least `n / 3` vertices, both pieces are small enough. Otherwise there are at least three branches.
//! None of them hangs from a single edge, since two copies of it, joined at that edge, would be a
//! smaller graph. So `v` has degree at least 6, and exactly three branches if the width is at most 7.
//! The largest has at least `(n - 1) / 3` vertices. In all cases, both pieces have at most
//! `(2n + 1) / 3` vertices.

use std::collections::HashMap;

/// Largest width that is supported.
pub const WIDEST: usize = 7;
/// Longest cycles that can be forbidden: lengths are bits of a `u64`.
pub const LONGEST: usize = 62;
/// Memory that a search may use if nothing else is said, in bytes.
pub const DEFAULT_MEMORY: usize = 1 << 30;

/// Which graphs to look for: all degrees between `min_degree` and `max_degree`, no cycle with a
/// length in `lengths`, and carving width at most `width`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Question {
    pub lengths: Vec<usize>,
    pub min_degree: usize,
    /// Without a limit if `None`. A vertex of degree above the width does not fit in any case.
    pub max_degree: Option<usize>,
    pub width: usize,
}

impl Question {
    /// The degrees that are allowed, in words.
    pub fn degrees(&self) -> String {
        match self.max_degree {
            Some(d) if d == self.min_degree => format!("all degrees {d}"),
            Some(d) => format!("all degrees from {} to {d}", self.min_degree),
            None => format!("minimum degree at least {}", self.min_degree),
        }
    }

    /// The lengths as in "4, 8 or 16".
    pub fn any_length(&self) -> String {
        let lengths: Vec<String> = self.lengths.iter().map(usize::to_string).collect();
        match lengths.split_last() {
            Some((last, rest)) if !rest.is_empty() => format!("{} or {last}", rest.join(", ")),
            _ => lengths.concat(),
        }
    }
}

/// When to give up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Pairs of pieces that are looked at, once for each number of open edges to join.
    pub joins: u64,
    /// Memory for pieces and tables, in bytes.
    pub memory: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Limits { joins: u64::MAX, memory: DEFAULT_MEMORY }
    }
}

/// Result of [`decide`].
#[derive(Clone, Debug, PartialEq)]
pub enum Decision {
    /// The edges of a graph with the fewest vertices, and their number `n`.
    Smallest { n: usize, edges: Vec<(usize, usize)> },
    /// No graph of any size. The largest piece that was kept has `largest` vertices.
    None { largest: usize },
    /// A limit was reached. No graph has at most `none_up_to` vertices.
    Undecided { none_up_to: usize, reason: &'static str },
}

/// A [`Decision`] and what it took. `pieces[k]` is the number of pieces kept with `k` open edges.
#[derive(Clone, Debug, PartialEq)]
pub struct Report {
    pub decision: Decision,
    pub pieces: Vec<usize>,
    pub joins: u64,
}

/// An open edge without a partner.
const FREE: u8 = u8::MAX;

/// The members of a set of small numbers.
fn members(mut set: u64) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        (set != 0).then(|| {
            let i = set.trailing_zeros() as usize;
            set &= set - 1;
            i
        })
    })
}

fn sums(a: u64, b: u64) -> u64 {
    let (few, many) = if a.count_ones() < b.count_ones() { (a, b) } else { (b, a) };
    members(few).fold(0, |out, i| out | many << i)
}

/// The ways to pair up some of `points` open edges, and how orders of the open edges move them.
struct Pairings {
    points: usize,
    /// Partner of each open edge. The first pairing has no pairs.
    partners: Vec<Vec<u8>>,
    place: HashMap<Vec<u8>, usize>,
    /// Number of pairs in each pairing.
    pairs: Vec<usize>,
    /// The pairings with one pair.
    single: Vec<usize>,
    /// Position in `single` of the pair of two open edges.
    single_of: Vec<Vec<usize>>,
    /// All orders of the open edges, lexicographically. Place `x` holds the open edge `order[x]`.
    orders: Vec<Vec<u8>>,
    /// Row `o` says for each pairing which one it was before the order `o` was applied.
    before: Vec<Vec<u16>>,
}

impl Pairings {
    fn new(points: usize) -> Self {
        fn extend(at: usize, partners: &mut Vec<u8>, out: &mut Vec<Vec<u8>>) {
            if at == partners.len() {
                out.push(partners.clone());
                return;
            }
            extend(at + 1, partners, out);
            if partners[at] != FREE {
                return;
            }
            for other in at + 1..partners.len() {
                if partners[other] == FREE {
                    (partners[at], partners[other]) = (other as u8, at as u8);
                    extend(at + 1, partners, out);
                    (partners[at], partners[other]) = (FREE, FREE);
                }
            }
        }
        let mut partners = Vec::new();
        extend(0, &mut vec![FREE; points], &mut partners);
        let count = |p: &Vec<u8>| p.iter().filter(|&&x| x != FREE).count() / 2;
        partners.sort_by_key(count);
        let place: HashMap<Vec<u8>, usize> = partners.iter().cloned().zip(0..).collect();
        let pairs: Vec<usize> = partners.iter().map(count).collect();
        let single: Vec<usize> = (0..pairs.len()).filter(|&i| pairs[i] == 1).collect();
        let mut single_of = vec![vec![0; points]; points];
        for (at, &i) in single.iter().enumerate() {
            for x in (0..points).filter(|&x| partners[i][x] != FREE) {
                single_of[x][partners[i][x] as usize] = at;
            }
        }
        let mut orders = vec![Vec::new()];
        for _ in 0..points {
            let longer = |o: &Vec<u8>| -> Vec<Vec<u8>> {
                (0..points as u8).filter(|x| !o.contains(x)).map(|x| [&o[..], &[x]].concat()).collect()
            };
            orders = orders.iter().flat_map(longer).collect();
        }
        let origin = |order: &Vec<u8>, p: &Vec<u8>| {
            let mut old = vec![FREE; points];
            for x in (0..points).filter(|&x| p[x] != FREE) {
                old[order[x] as usize] = order[p[x] as usize];
            }
            place[&old] as u16
        };
        let before = orders.iter().map(|o| partners.iter().map(|p| origin(o, p)).collect()).collect();
        Pairings { points, partners, place, pairs, single, single_of, orders, before }
    }

    /// Position in `orders` of the order that starts with `first` and goes on increasingly.
    fn order_from(&self, first: &[u8]) -> usize {
        let mut left: Vec<u8> = (0..self.points as u8).collect();
        let mut rank = 0;
        for x in first {
            let at = left.iter().position(|y| y == x).expect("different open edges");
            rank = rank * left.len() + at;
            left.remove(at);
        }
        (1..=left.len()).fold(rank, |rank, k| rank * k)
    }

    /// The signature in the order that makes it smallest, with the position of that order.
    ///
    /// Open edges are first sorted by a number that does not depend on the order, and only those
    /// with equal numbers are tried in all orders.
    fn canonical(&self, signature: &[u64]) -> (Vec<u64>, usize) {
        let mut key = vec![0u64; self.points];
        for (i, partners) in self.partners.iter().enumerate().skip(1) {
            let mixed = (signature[i] ^ (self.pairs[i] as u64) << 60).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            let mixed = (mixed ^ mixed >> 29).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            for x in (0..self.points).filter(|&x| partners[x] != FREE) {
                key[x] = key[x].wrapping_add(mixed ^ mixed >> 31);
            }
        }
        fn visit(at: usize, order: &mut Vec<u8>, key: &[u64], f: &mut impl FnMut(&[u8])) {
            if at == order.len() {
                return f(order);
            }
            for i in at..order.len() {
                if key[order[i] as usize] != key[order[at] as usize] {
                    break;
                }
                order.swap(at, i);
                visit(at + 1, order, key, f);
                order.swap(at, i);
            }
        }
        let mut order: Vec<u8> = (0..self.points as u8).collect();
        order.sort_by_key(|&x| (key[x as usize], x));
        let mut best: Option<(Vec<u64>, usize)> = None;
        visit(0, &mut order, &key, &mut |order| {
            let o = self.order_from(order);
            let moved = || self.before[o].iter().map(|&i| signature[i as usize]);
            if best.as_ref().is_none_or(|(b, _)| moved().lt(b.iter().copied())) {
                best = Some((moved().collect(), o));
            }
        });
        best.expect("there is an order")
    }
}

/// What happens when the first `glued` open edges of two pieces are joined in this order. The other
/// open edges of the first piece come before those of the second one.
struct JoinTable {
    /// Pairings of the two pieces whose paths form one cycle, except for those with one pair each.
    cycles: Vec<(u16, u16)>,
    /// Pairings of the two pieces that give a pairing of the whole.
    paths: Vec<(u16, u16, u16)>,
}

impl JoinTable {
    fn new(a: &Pairings, b: &Pairings, whole: &Pairings, glued: usize) -> Self {
        let mut table = JoinTable { cycles: Vec::new(), paths: Vec::new() };
        let free_a = a.points - glued;
        for (i, first) in a.partners.iter().enumerate() {
            for (j, second) in b.partners.iter().enumerate() {
                if i + j == 0 || (0..glued).any(|x| (first[x] == FREE) != (second[x] == FREE)) {
                    continue;
                }
                let sides = [first, second];
                let mut passed = vec![false; glued];
                let mut ends = vec![FREE; whole.points];
                for (start, end) in ends.iter_mut().enumerate() {
                    let (mut side, mut x) =
                        if start < free_a { (0, start + glued) } else { (1, start - free_a + glued) };
                    if sides[side][x] == FREE {
                        continue;
                    }
                    loop {
                        x = sides[side][x] as usize;
                        if x >= glued {
                            break;
                        }
                        passed[x] = true;
                        side = 1 - side;
                    }
                    *end = (x - glued + if side == 0 { 0 } else { free_a }) as u8;
                }
                let on_cycles: Vec<usize> = (0..glued).filter(|&x| first[x] != FREE && !passed[x]).collect();
                let Some(&start) = on_cycles.first() else {
                    table.paths.push((i as u16, j as u16, whole.place[&ends] as u16));
                    continue;
                };
                let (mut x, mut length) = (start, 0);
                loop {
                    x = second[first[x] as usize] as usize;
                    length += 2;
                    if x == start {
                        break;
                    }
                }
                let is_one_cycle = length == on_cycles.len() && ends.iter().all(|&x| x == FREE);
                if is_one_cycle && a.pairs[i] + b.pairs[j] > 2 {
                    table.cycles.push((i as u16, j as u16));
                }
            }
        }
        table
    }
}

/// How a piece was made: two pieces, given by open edges and position, and the orders of their open
/// edges in which the first `glued` were joined. Then the open edges were put in the order `last`.
#[derive(Clone, Copy)]
struct Origin {
    parts: [(u8, u32); 2],
    orders: [u16; 2],
    glued: u8,
    last: u16,
}

/// Rows of numbers with a fixed length, in blocks, so that growing needs no copy.
struct Rows {
    length: usize,
    blocks: Vec<Vec<u64>>,
    count: usize,
}

impl Rows {
    const PER_BLOCK: usize = 256;

    fn new(length: usize) -> Self {
        Rows { length, blocks: Vec::new(), count: 0 }
    }

    fn push(&mut self, row: &[u64]) {
        if self.count == self.blocks.len() * Self::PER_BLOCK {
            self.blocks.push(Vec::with_capacity(self.length * Self::PER_BLOCK));
        }
        self.blocks[self.count / Self::PER_BLOCK].extend_from_slice(row);
        self.count += 1;
    }

    fn row(&self, i: usize) -> &[u64] {
        let at = i % Self::PER_BLOCK * self.length;
        &self.blocks[i / Self::PER_BLOCK][at..at + self.length]
    }

    fn bytes(&self) -> usize {
        self.blocks.len() * Self::PER_BLOCK * self.length * 8
    }
}

/// Pieces with the same number of open edges, by size.
struct List {
    signatures: Rows,
    /// `None` for a single vertex.
    origins: Vec<Option<Origin>>,
    /// The pieces with `n` vertices are at `starts[n]..starts[n + 1]`. Starts are multiples of 64, and
    /// unused places are filled with empty rows.
    starts: Vec<usize>,
    /// Places in use, as bits.
    used: Vec<u64>,
    /// Bits of the pieces whose paths between a pair of open edges can have a length:
    /// `having[pair * (LONGEST + 1) + length]`.
    having: Vec<Vec<u64>>,
    /// All lengths of paths between two open edges in the list, as bits.
    lengths: u64,
}

impl List {
    fn new(pairings: &Pairings) -> Self {
        List {
            signatures: Rows::new(pairings.partners.len()),
            origins: Vec::new(),
            starts: vec![0, 0],
            used: Vec::new(),
            having: vec![Vec::new(); pairings.single.len() * (LONGEST + 1)],
            lengths: 0,
        }
    }

    fn push(&mut self, pairings: &Pairings, signature: &[u64], origin: Option<Origin>) {
        let at = self.signatures.count;
        if at.is_multiple_of(64) {
            self.used.push(0);
            self.having.iter_mut().for_each(|bits| bits.push(0));
        }
        self.used[at / 64] |= 1 << (at % 64);
        for (pair, &i) in pairings.single.iter().enumerate() {
            self.lengths |= signature[i];
            for length in members(signature[i]) {
                self.having[pair * (LONGEST + 1) + length][at / 64] |= 1 << (at % 64);
            }
        }
        self.signatures.push(signature);
        self.origins.push(origin);
    }

    /// All pieces of one more size are there.
    fn finish_size(&mut self) {
        let empty = vec![0; self.signatures.length];
        while !self.signatures.count.is_multiple_of(64) {
            self.signatures.push(&empty);
            self.origins.push(None);
        }
        self.starts.push(self.signatures.count);
    }

    /// Words of `used` with the pieces on `n` vertices.
    fn words(&self, n: usize) -> std::ops::Range<usize> {
        self.starts[n] / 64..self.starts[n + 1] / 64
    }

    fn count(&self) -> usize {
        self.used.iter().map(|w| w.count_ones() as usize).sum()
    }

    fn bytes(&self) -> usize {
        self.signatures.bytes()
            + self.origins.capacity() * std::mem::size_of::<Option<Origin>>()
            + (self.having.len() + 1) * self.used.capacity() * 8
    }
}

/// Finds the pieces of a list, in a range of words, that fit a row of open edges: `limits[p]` has the
/// lengths that the paths between the pair of open edges put in place of pair `p` must not have.
///
/// All pieces of the range are looked at together, 64 in a word, and one open edge after the other
/// is chosen. Most choices end after two or three open edges.
struct Fitting<'a> {
    list: &'a List,
    pairings: &'a Pairings,
    words: std::ops::Range<usize>,
    limits: &'a [u64],
    /// For each pair of places and pair of open edges: whether it is known, and the pieces that fit.
    known: Vec<bool>,
    fits: Vec<u64>,
}

impl<'a> Fitting<'a> {
    fn new(list: &'a List, pairings: &'a Pairings, words: std::ops::Range<usize>, limits: &'a [u64]) -> Self {
        let entries = limits.len() * pairings.single.len();
        let fits = vec![0; entries * words.len()];
        Fitting { list, pairings, words, limits, known: vec![false; entries], fits }
    }

    /// Calls `found` with each choice of open edges for the places and the bits of the pieces that fit,
    /// until it returns true. `pair_of(x, y)` is the pair of the places `x < y`.
    fn search(
        &mut self,
        places: usize,
        pair_of: &impl Fn(usize, usize) -> usize,
        found: &mut impl FnMut(&[u8], &[u64]) -> bool,
    ) -> bool {
        let start = self.list.used[self.words.clone()].to_vec();
        self.choose(places, pair_of, &mut Vec::with_capacity(places), &start, found)
    }

    fn choose(
        &mut self,
        places: usize,
        pair_of: &impl Fn(usize, usize) -> usize,
        chosen: &mut Vec<u8>,
        pieces: &[u64],
        found: &mut impl FnMut(&[u8], &[u64]) -> bool,
    ) -> bool {
        if chosen.len() == places {
            return found(chosen, pieces);
        }
        let width = self.words.len();
        let mut left = pieces.to_vec();
        for next in 0..self.pairings.points as u8 {
            if chosen.contains(&next) {
                continue;
            }
            left.copy_from_slice(pieces);
            let mut any = true;
            for (x, &y) in chosen.iter().enumerate() {
                let entry = self.entry(pair_of(x, chosen.len()), self.pairings.single_of[y as usize][next as usize]);
                let fits = &self.fits[entry * width..(entry + 1) * width];
                any = left.iter_mut().zip(fits).fold(0, |any, (l, f)| {
                    *l &= f;
                    any | *l
                }) != 0;
                if !any {
                    break;
                }
            }
            if any {
                chosen.push(next);
                if self.choose(places, pair_of, chosen, &left, found) {
                    return true;
                }
                chosen.pop();
            }
        }
        false
    }

    /// Position of the pieces that fit if a pair of open edges takes a pair of places.
    fn entry(&mut self, limit: usize, pair: usize) -> usize {
        let entry = limit * self.pairings.single.len() + pair;
        if !self.known[entry] {
            self.known[entry] = true;
            let fits = &mut self.fits[entry * self.words.len()..][..self.words.len()];
            for length in members(self.limits[limit] & self.list.lengths) {
                let having = &self.list.having[pair * (LONGEST + 1) + length][self.words.clone()];
                fits.iter_mut().zip(having).for_each(|(f, h)| *f |= h);
            }
            fits.iter_mut().for_each(|f| *f = !*f);
        }
        entry
    }
}

/// New pieces of one size with the same number of open edges, each once.
struct Fresh {
    signatures: Rows,
    origins: Vec<Origin>,
    /// Positions by hash value. Equal hash values are chained through `next`.
    first: HashMap<u64, u32>,
    next: Vec<u32>,
}

impl Fresh {
    const END: u32 = u32::MAX;

    fn new(pairings: &Pairings) -> Self {
        let signatures = Rows::new(pairings.partners.len());
        Fresh { signatures, origins: Vec::new(), first: HashMap::new(), next: Vec::new() }
    }

    fn insert(&mut self, signature: &[u64], origin: Origin) {
        let hash = signature.iter().fold(0u64, |h, &x| (h.rotate_left(23) ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let new = self.origins.len() as u32;
        let first = self.first.insert(hash, new).unwrap_or(Self::END);
        let mut at = first;
        while at != Self::END {
            if self.signatures.row(at as usize) == signature {
                self.first.insert(hash, first);
                return;
            }
            at = self.next[at as usize];
        }
        self.next.push(first);
        self.signatures.push(signature);
        self.origins.push(origin);
    }

    fn bytes(&self) -> usize {
        // The hash table has a control byte for each place, and up to 8/7 as many places.
        self.signatures.bytes()
            + self.origins.capacity() * std::mem::size_of::<Origin>()
            + self.next.capacity() * 4
            + self.first.capacity() * 20
    }
}

struct Search {
    width: usize,
    /// Forbidden lengths of cycles, as bits. The lengths 0 to 2 stand for loops and parallel edges.
    forbidden: u64,
    longest: usize,
    pairings: Vec<Pairings>,
    tables: HashMap<(usize, usize, usize), JoinTable>,
    lists: Vec<List>,
    limits: Limits,
    joins: u64,
}

/// Why [`Search`] ended early.
enum Stop {
    Closed(Vec<(usize, usize)>),
    Limit(&'static str),
}

impl Search {
    fn new(question: &Question, limits: Limits) -> Self {
        let width = question.width;
        let pairings: Vec<Pairings> = (0..=width).map(Pairings::new).collect();
        let mut tables = HashMap::new();
        for a in 1..=width {
            for b in 1..=width {
                for glued in 1..=a.min(b) {
                    let open = a + b - 2 * glued;
                    if open <= width {
                        let table = JoinTable::new(&pairings[a], &pairings[b], &pairings[open], glued);
                        tables.insert((a, b, glued), table);
                    }
                }
            }
        }
        let mut lists: Vec<List> = pairings.iter().map(List::new).collect();
        for degree in question.min_degree..=question.max_degree.unwrap_or(width).min(width) {
            // Between two open edges at a vertex there is a path of length 1.
            let signature: Vec<u64> = pairings[degree].pairs.iter().map(|&p| if p == 1 { 2 } else { 0 }).collect();
            lists[degree].push(&pairings[degree], &signature, None);
        }
        lists.iter_mut().for_each(List::finish_size);
        let forbidden = question.lengths.iter().fold(0b111, |bits, &k| bits | 1 << k);
        let longest = question.lengths.iter().copied().max().unwrap_or(0);
        Search { width, forbidden, longest, pairings, tables, lists, limits, joins: 0 }
    }

    /// Lengths that make a forbidden cycle together with one of these.
    fn bad_with(&self, lengths: u64) -> u64 {
        members(lengths).fold(0, |bad, k| bad | self.forbidden >> k)
    }

    /// Joins all pieces of sizes `sizes` at `glued` open edges, and calls `made` with the origin and
    /// the signature of each result. The lists stay as they are.
    fn join_all(
        &self,
        sizes: (usize, usize),
        legs: (usize, usize),
        glued: usize,
        joins: &mut u64,
        made: &mut impl FnMut(Origin, &[u64]) -> Result<(), Stop>,
    ) -> Result<(), Stop> {
        let (a, b) = (&self.pairings[legs.0], &self.pairings[legs.1]);
        let (list_a, list_b) = (&self.lists[legs.0], &self.lists[legs.1]);
        let table = &self.tables[&(legs.0, legs.1, glued)];
        let whole = &self.pairings[legs.0 + legs.1 - 2 * glued];
        let words = list_b.words(sizes.1);
        // A total length is of use only if each path still has room for an edge outside.
        let useful: Vec<u64> = whole.pairs.iter().map(|&p| (2 << (self.longest.saturating_sub(p))) - 1).collect();
        // Only which open edges are joined matters, so those of the first piece are in increasing order.
        let subsets: Vec<Vec<u8>> = (0u32..1 << legs.0)
            .filter(|s| s.count_ones() as usize == glued)
            .map(|s| members(u64::from(s)).map(|x| x as u8).collect())
            .collect();
        let mut signature = vec![0; whole.partners.len()];
        let partners: u64 = list_b.used[words.clone()].iter().map(|w| u64::from(w.count_ones())).sum();
        for i in list_a.words(sizes.0).flat_map(|w| members(list_a.used[w]).map(move |bit| 64 * w + bit)) {
            let first = list_a.signatures.row(i);
            let limits: Vec<u64> = a.single.iter().map(|&p| self.bad_with(first[p])).collect();
            *joins += partners;
            if *joins > self.limits.joins {
                return Err(Stop::Limit("the limit on joins"));
            }
            let mut fitting = Fitting::new(list_b, b, words.clone(), &limits);
            for subset in &subsets {
                let order_a = a.order_from(subset);
                let mut first: Vec<u64> = a.before[order_a].iter().map(|&p| first[p as usize]).collect();
                first[0] = 1;
                let cycles: Vec<(u64, u16)> =
                    table.cycles.iter().map(|&(p, q)| (self.bad_with(first[p as usize]), q)).filter(|c| c.0 != 0).collect();
                let mut stop = Ok(());
                let pair_of = |x: usize, y: usize| a.single_of[subset[x] as usize][subset[y] as usize];
                fitting.search(glued, &pair_of, &mut |chosen, pieces| {
                    let order_b = b.order_from(chosen);
                    let before = &b.before[order_b];
                    for (w, &bits) in pieces.iter().enumerate() {
                        for j in members(bits).map(|bit| 64 * (words.start + w) + bit) {
                            // Two pieces from the same list are joined once.
                            if sizes.0 == sizes.1 && legs.0 == legs.1 && j < i {
                                continue;
                            }
                            let second = list_b.signatures.row(j);
                            let at = |q: u16| if q == 0 { 1 } else { second[before[q as usize] as usize] };
                            if cycles.iter().any(|&(bad, q)| at(q) & bad != 0) {
                                continue;
                            }
                            signature.fill(0);
                            for &(p, q, r) in &table.paths {
                                let (x, y) = (first[p as usize], at(q));
                                if x != 0 && y != 0 {
                                    signature[r as usize] |= sums(x, y);
                                }
                            }
                            signature.iter_mut().zip(&useful).for_each(|(s, u)| *s &= u);
                            let origin = Origin {
                                parts: [(legs.0 as u8, i as u32), (legs.1 as u8, j as u32)],
                                orders: [order_a as u16, order_b as u16],
                                glued: glued as u8,
                                last: 0,
                            };
                            stop = made(origin, &signature);
                            if stop.is_err() {
                                return true;
                            }
                        }
                    }
                    false
                });
                stop?;
            }
        }
        Ok(())
    }

    /// All pairs of numbers of open edges for pieces of these sizes, each pair of lists once.
    fn pairs_of_lists(&self, n: usize, largest: usize) -> Vec<((usize, usize), (usize, usize))> {
        let mut out = Vec::new();
        for small in n.saturating_sub(largest).max(1)..=n / 2 {
            for a in 1..=self.width {
                for b in 1..=self.width {
                    if small == n - small && a > b {
                        continue;
                    }
                    let (sizes, legs) = ((small, n - small), (a, b));
                    let lengths = (self.lists[a].words(sizes.0).len(), self.lists[b].words(sizes.1).len());
                    if lengths.0 == 0 || lengths.1 == 0 {
                        continue;
                    }
                    // The longer list is the one that is looked at 64 pieces at a time.
                    let turn = lengths.0 > lengths.1;
                    out.push(if turn { ((sizes.1, sizes.0), (b, a)) } else { (sizes, legs) });
                }
            }
        }
        out
    }

    fn bytes(&self) -> usize {
        self.lists.iter().map(List::bytes).sum()
    }

    /// Adds the pieces with `n` vertices. Those with fewer are there.
    fn grow(&mut self, n: usize) -> Result<(), Stop> {
        let mut fresh: Vec<Fresh> = self.pairings.iter().map(Fresh::new).collect();
        let mut joins = self.joins;
        let kept = self.bytes();
        let room = self.limits.memory.saturating_sub(kept);
        let mut result = Ok(());
        'lists: for (sizes, legs) in self.pairs_of_lists(n, n) {
            for glued in 1..=legs.0.min(legs.1) {
                let open = legs.0 + legs.1 - 2 * glued;
                if open == 0 || open > self.width {
                    continue;
                }
                let others: usize = fresh.iter().enumerate().filter(|(k, _)| *k != open).map(|(_, f)| f.bytes()).sum();
                let (pairings, out) = (&self.pairings[open], &mut fresh[open]);
                result = self.join_all(sizes, legs, glued, &mut joins, &mut |mut origin, signature| {
                    let (canonical, last) = pairings.canonical(signature);
                    origin.last = last as u16;
                    out.insert(&canonical, origin);
                    // Keeping all of them needs about as much again.
                    if others + 2 * out.bytes() > room { Err(Stop::Limit("the limit on memory")) } else { Ok(()) }
                });
                if result.is_err() {
                    break 'lists;
                }
            }
        }
        self.joins = joins;
        result?;
        for (open, fresh) in fresh.iter().enumerate() {
            self.keep_smallest(open, fresh);
        }
        if self.bytes() > self.limits.memory { Err(Stop::Limit("the limit on memory")) } else { Ok(()) }
    }

    /// Adds the new pieces that no other piece can replace.
    fn keep_smallest(&mut self, open: usize, fresh: &Fresh) {
        let (pairings, list) = (&self.pairings[open], &mut self.lists[open]);
        // A piece that can replace another one has fewer lengths, so it comes first.
        let weight = |i: usize| fresh.signatures.row(i).iter().map(|x| x.count_ones()).sum::<u32>();
        let mut order: Vec<(u32, usize)> = (0..fresh.origins.len()).map(|i| (weight(i), i)).collect();
        order.sort_unstable();
        for (_, i) in order {
            let signature = fresh.signatures.row(i);
            if !can_be_replaced(list, pairings, signature) {
                list.push(pairings, signature, Some(fresh.origins[i]));
            }
        }
        list.finish_size();
    }

    /// Looks for a graph on `n` vertices made of two pieces with at most `largest` vertices.
    fn close(&mut self, n: usize, largest: usize) -> Result<(), Stop> {
        let mut joins = self.joins;
        let mut result = Ok(());
        for (sizes, legs) in self.pairs_of_lists(n, largest) {
            if legs.0 == legs.1 {
                result = self.join_all(sizes, legs, legs.0, &mut joins, &mut |origin, _| {
                    Err(Stop::Closed(self.edges(&origin)))
                });
            }
            if result.is_err() {
                break;
            }
        }
        self.joins = joins;
        result
    }

    /// The edges of the graph that two pieces make.
    fn edges(&self, origin: &Origin) -> Vec<(usize, usize)> {
        let (mut edges, mut vertices) = (Vec::new(), 0);
        self.build(Some(origin), 0, &mut edges, &mut vertices);
        edges
    }

    /// Adds a piece with `open` open edges to the graph and returns the vertices at them.
    fn build(
        &self,
        origin: Option<&Origin>,
        open: usize,
        edges: &mut Vec<(usize, usize)>,
        vertices: &mut usize,
    ) -> Vec<usize> {
        let Some(origin) = origin else {
            *vertices += 1;
            return vec![*vertices - 1; open];
        };
        let glued = origin.glued as usize;
        let mut part = |side: usize| -> Vec<usize> {
            let (legs, i) = (origin.parts[side].0 as usize, origin.parts[side].1 as usize);
            let at = self.build(self.lists[legs].origins[i].as_ref(), legs, edges, vertices);
            self.pairings[legs].orders[origin.orders[side] as usize].iter().map(|&x| at[x as usize]).collect()
        };
        let (a, b) = (part(0), part(1));
        edges.extend(a[..glued].iter().copied().zip(b[..glued].iter().copied()));
        let rest = [&a[glued..], &b[glued..]].concat();
        self.pairings[open].orders[origin.last as usize].iter().map(|&x| rest[x as usize]).collect()
    }

    fn pieces(&self) -> Vec<usize> {
        self.lists.iter().map(List::count).collect()
    }

    fn run(&mut self) -> Decision {
        // Sizes of pieces that are finished, sizes of graphs that are excluded, and the largest piece.
        let (mut size, mut none_up_to, mut largest) = (1, 1, 1);
        loop {
            while (2 * (none_up_to + 1) + 1) / 3 <= size {
                match self.close(none_up_to + 1, size) {
                    Ok(()) => none_up_to += 1,
                    Err(Stop::Closed(edges)) => return Decision::Smallest { n: none_up_to + 1, edges },
                    Err(Stop::Limit(reason)) => return Decision::Undecided { none_up_to, reason },
                }
            }
            if size >= 2 * largest {
                return Decision::None { largest };
            }
            size += 1;
            if let Err(Stop::Limit(reason)) = self.grow(size) {
                return Decision::Undecided { none_up_to, reason };
            }
            if self.lists.iter().any(|list| !list.words(size).is_empty()) {
                largest = size;
            }
        }
    }
}

/// Whether some piece in the list has, in some order of its open edges, no other lengths than these.
fn can_be_replaced(list: &List, pairings: &Pairings, signature: &[u64]) -> bool {
    /// Pieces are looked at in parts of this many words, since one of the first often works.
    const PART: usize = 32;
    let limits: Vec<u64> = pairings.single.iter().map(|&i| !signature[i]).collect();
    (0..list.used.len()).step_by(PART).any(|start| {
        let words = start..(start + PART).min(list.used.len());
        let pair_of = |x: usize, y: usize| pairings.single_of[x][y];
        Fitting::new(list, pairings, words, &limits).search(pairings.points, &pair_of, &mut |chosen, pieces| {
            let before = &pairings.before[pairings.order_from(chosen)];
            pieces.iter().enumerate().any(|(w, &bits)| {
                members(bits).any(|bit| {
                    let other = list.signatures.row(64 * (start + w) + bit);
                    before.iter().zip(signature).all(|(&i, s)| other[i as usize] & !s == 0)
                })
            })
        })
    })
}

/// Decides whether a graph as in the question exists. The answer is about graphs of every size,
/// unless a limit is reached first.
pub fn decide(question: &Question, limits: Limits) -> Result<Report, String> {
    let Question { lengths, min_degree, max_degree, width } = question;
    if !(1..=WIDEST).contains(width) {
        return Err(format!("the width must be between 1 and {WIDEST}"));
    }
    if lengths.is_empty() || lengths.iter().any(|k| !(3..=LONGEST).contains(k)) {
        return Err(format!("the lengths of cycles must be between 3 and {LONGEST}"));
    }
    if *min_degree == 0 {
        return Err("the smallest degree must be at least 1".to_string());
    }
    if max_degree.is_some_and(|d| d < *min_degree) {
        return Err("the largest degree is below the smallest one".to_string());
    }
    if min_degree > width {
        // One vertex alone already has too many open edges.
        return Ok(Report { decision: Decision::None { largest: 0 }, pieces: vec![0; width + 1], joins: 0 });
    }
    let mut search = Search::new(question, limits);
    let decision = search.run();
    Ok(Report { decision, pieces: search.pieces(), joins: search.joins })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::{BitGraph, Graph};
    use crate::props::registry::{eval_bool, eval_num};

    fn question(lengths: &[usize], width: usize, min_degree: usize, max_degree: Option<usize>) -> Question {
        Question { lengths: lengths.to_vec(), min_degree, max_degree, width }
    }

    fn decision(question: &Question) -> Decision {
        decide(question, Limits::default()).unwrap().decision
    }

    /// The number of vertices of a smallest graph, once the graph is checked from scratch.
    fn smallest(question: &Question) -> usize {
        let Decision::Smallest { n, edges } = decision(question) else { panic!("{question:?}") };
        let mut g: BitGraph = Graph::empty(n);
        edges.iter().for_each(|&(u, v)| assert!(u != v && g.add_edge(u, v), "{edges:?}"));
        let most = question.max_degree.unwrap_or(question.width);
        assert!(g.degrees().iter().all(|d| (question.min_degree..=most).contains(d)), "{edges:?}");
        for k in &question.lengths {
            assert_eq!(eval_bool(&g, &format!("has_cycle_length({k})")), Some(false), "{k}: {edges:?}");
        }
        if n <= 24 {
            assert!(eval_num(&g, "carving_width").unwrap() <= question.width as f64, "{edges:?}");
        }
        n
    }

    #[test]
    fn known_smallest_graphs_are_found() {
        // Known values for cubic graphs without cycles of length 4, and of length 4 and 8.
        assert_eq!(smallest(&question(&[4], 5, 3, Some(3))), 10);
        assert_eq!(smallest(&question(&[4, 8], 5, 3, Some(3))), 24);
        // K4, K3,3 and the Petersen graph.
        assert_eq!(smallest(&question(&[5], 4, 3, None)), 4);
        assert_eq!(smallest(&question(&[3], 4, 3, None)), 6);
        assert_eq!(smallest(&question(&[3, 4], 5, 3, Some(3))), 10);
        // A single edge, and cycles.
        assert_eq!(smallest(&question(&[3], 1, 1, None)), 2);
        assert_eq!(smallest(&question(&[3, 4, 5, 7], 2, 2, None)), 6);
    }

    #[test]
    fn graphs_of_every_size_are_excluded() {
        let none = |q: &Question| match decision(q) {
            Decision::None { largest } => largest,
            other => panic!("{q:?}: {other:?}"),
        };
        assert_eq!(none(&question(&[4, 8, 16, 32], 4, 3, None)), 30);
        assert_eq!(none(&question(&[4, 8, 16, 32], 5, 3, Some(3))), 45);
        // A vertex does not fit if its degree is above the width.
        assert_eq!(none(&question(&[5], 3, 4, None)), 0);
    }

    /// Slow without optimisation: `cargo test --release -- --ignored closure`.
    #[test]
    #[ignore]
    fn larger_closures_are_complete() {
        assert_eq!(decision(&question(&[4, 8, 16, 32], 5, 3, None)), Decision::None { largest: 45 });
        // As many vertices as the smallest known graph, by Exoo, <https://arxiv.org/abs/1403.5636>.
        assert_eq!(smallest(&question(&[4, 8, 16], 5, 3, Some(3))), 78);
    }

    #[test]
    fn limits_and_wrong_questions_are_reported() {
        let hard = question(&[4, 8, 16], 5, 3, None);
        let limited = |joins, memory| decide(&hard, Limits { joins, memory }).unwrap().decision;
        for (limits, word) in [((50_000, DEFAULT_MEMORY), "joins"), ((u64::MAX, 1 << 20), "memory")] {
            let Decision::Undecided { none_up_to, reason } = limited(limits.0, limits.1) else { panic!("{word}") };
            assert!((4..72).contains(&none_up_to) && reason.contains(word), "{none_up_to} {reason}");
        }
        for wrong in [
            question(&[4], 0, 3, None),
            question(&[4], WIDEST + 1, 3, None),
            question(&[], 5, 3, None),
            question(&[2], 5, 3, None),
            question(&[63], 5, 3, None),
            question(&[4], 5, 0, None),
            question(&[4], 5, 4, Some(3)),
        ] {
            assert!(decide(&wrong, Limits::default()).is_err(), "{wrong:?}");
        }
    }

    #[test]
    fn orders_and_canonical_signatures_agree() {
        for points in 0..=5 {
            let pairings = Pairings::new(points);
            for (i, order) in pairings.orders.iter().enumerate() {
                assert_eq!(pairings.order_from(order), i);
            }
            let mut rng = crate::graph::builders::Rng::new(points as u64);
            for _ in 0..20 {
                // Few different values, so that ties occur.
                let mut signature: Vec<u64> = pairings.pairs.iter().map(|_| 1 << rng.next_usize(2)).collect();
                signature[0] = 0;
                let (canonical, order) = pairings.canonical(&signature);
                let moved = |o: usize, s: &[u64]| -> Vec<u64> { pairings.before[o].iter().map(|&i| s[i as usize]).collect() };
                assert_eq!(moved(order, &signature), canonical);
                for o in 0..pairings.orders.len() {
                    assert_eq!(pairings.canonical(&moved(o, &signature)).0, canonical);
                }
            }
        }
    }
}
