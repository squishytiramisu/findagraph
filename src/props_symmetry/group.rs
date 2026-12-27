//! Automorphisms of an equitable partition, by individualisation and refinement.
//!
//! Fixing one vertex after the other gives a chain of subgroups; the group order is the product of
//! the orbit sizes along that chain, found from its deepest level up.

use super::partition::{Partition, Span, Trace};
use super::V;

const NONE: usize = usize::MAX;

/// Union-find over `0..n` with class sizes.
pub struct Orbits {
    parent: Vec<u32>,
    size: Vec<u32>,
}

impl Orbits {
    pub fn new(n: usize) -> Self {
        Orbits { parent: (0..n as u32).collect(), size: vec![1; n] }
    }

    pub fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] as usize != x {
            self.parent[x] = self.parent[self.parent[x] as usize];
            x = self.parent[x] as usize;
        }
        x
    }

    /// Size of the orbit of `x`.
    pub fn size(&mut self, x: usize) -> usize {
        let root = self.find(x);
        self.size[root] as usize
    }

    /// Join two orbits. Returns the root kept and the one given up, if they were different.
    pub fn union(&mut self, a: usize, b: usize) -> Option<(usize, usize)> {
        let (a, b) = (self.find(a), self.find(b));
        if a == b {
            return None;
        }
        let (keep, drop) = if self.size[a] >= self.size[b] { (a, b) } else { (b, a) };
        self.parent[drop] = keep as u32;
        self.size[keep] += self.size[drop];
        Some((keep, drop))
    }
}

/// What the caller needs, so that the search can stop early.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Goal {
    /// Order and vertex orbits.
    Group,
    /// Also the generators.
    Generators,
    /// Only whether the group is trivial.
    AnyAutomorphism,
    /// Only whether every cell is an orbit.
    CellsAreOrbits,
}

/// An automorphism as the pairs `(v, image of v)` with `v` moved.
pub type Generator = Vec<(V, V)>;

/// Group of all automorphisms that keep every cell and fix every vertex outside the given spans.
pub struct Group {
    pub orbits: Orbits,
    /// The group order is the product of these.
    pub factors: Vec<usize>,
    pub generators: Vec<Generator>,
    /// Whether the search met a nontrivial automorphism (for [`Goal::AnyAutomorphism`]) or a cell
    /// with several orbits (for [`Goal::CellsAreOrbits`]) and gave up on the rest.
    pub stopped: bool,
}

/// One fixed vertex of the chain.
struct Level {
    cell: V,
    base: V,
    /// Number of cuts before the vertex was fixed.
    cuts: usize,
    trace_from: usize,
    trace_to: usize,
    /// The level that split off the block of this one, or `NONE`.
    parent: usize,
    /// Levels `i + 1..end` take care of the rest of the block of level `i`.
    end: usize,
}

/// Cells `block_from..` on the block stack that do not interact with the other ones.
struct Block {
    from: usize,
    parent: usize,
    target: V,
    /// A single cell without inner structure: its vertices can be permuted at will.
    free: bool,
}

enum Task {
    Block(Block),
    Close(usize),
}

/// Vertices still to try at a level, as a range of the shared option stack.
struct Options {
    next: usize,
    end: usize,
}

struct Search<'p, 'a> {
    part: &'p mut Partition<'a>,
    levels: Vec<Level>,
    traces: Vec<V>,
    /// Order and cell lengths once every level is fixed.
    leaf: Vec<V>,
    leaf_len: Vec<V>,
    /// The automorphism being built and its inverse; the identity between attempts.
    image: Vec<V>,
    preimage: Vec<V>,
    /// For each vertex the last `(vertex + 1)` whose neighborhood it was in.
    seen: Vec<V>,
}

/// Split the union of `spans` into blocks of cells. Two cells interact unless they are joined
/// completely or not at all; vertices of different blocks can be moved independently. Pushes cells
/// to `cells` and blocks to `tasks`, those with the largest cells first.
fn push_blocks(
    part: &mut Partition,
    spans: &[Span],
    parent: usize,
    cells: &mut Vec<Span>,
    tasks: &mut Vec<Task>,
) {
    let mut seeds: Vec<(V, V)> =
        cells_in(part, spans).filter(|&(_, len)| len > 1).map(|(cell, len)| (len, cell)).collect();
    seeds.sort_unstable_by(|a, b| b.cmp(a));
    let mut reached = vec![false; if seeds.is_empty() { 0 } else { part.order.len() }];
    let mut near: Vec<V> = Vec::new();
    for (_, seed) in seeds {
        if std::mem::replace(&mut reached[seed as usize], true) {
            continue;
        }
        let from = cells.len();
        cells.push((seed, part.len[seed as usize]));
        // Fixing a vertex of the cell that interacts with most others splits the most.
        let mut best = (0, 0, seed);
        let mut head = from;
        while head < cells.len() {
            let (cell, size) = cells[head];
            head += 1;
            let v = part.order[cell as usize] as usize;
            for &w in part.core.nbrs(v) {
                let c = part.cell[w as usize];
                if part.len[c as usize] > 1 {
                    if part.hits[c as usize] == 0 {
                        near.push(c);
                    }
                    part.hits[c as usize] += 1;
                }
            }
            let mut joins = 0;
            for c in near.drain(..) {
                let hits = std::mem::take(&mut part.hits[c as usize]);
                let full = part.len[c as usize] - V::from(c == cell);
                if hits < full {
                    joins += 1;
                    if !std::mem::replace(&mut reached[c as usize], true) {
                        cells.push((c, part.len[c as usize]));
                    }
                }
            }
            best = best.max((joins, V::MAX - size, cell));
        }
        let free = best.0 == 0;
        tasks.push(Task::Block(Block { from, parent, target: best.2, free }));
    }
}

impl Group {
    /// The partition must be equitable; it has the same cells afterwards.
    pub fn new(part: &mut Partition, spans: &[Span], goal: Goal) -> Group {
        let n = part.order.len();
        let cuts = part.cuts.len();
        let mut group = Group {
            orbits: Orbits::new(n),
            factors: Vec::new(),
            generators: Vec::new(),
            stopped: false,
        };
        let mut cells = Vec::new();
        let mut tasks = Vec::new();
        push_blocks(part, spans, NONE, &mut cells, &mut tasks);
        if tasks.is_empty() {
            return group;
        }
        let mut search = Search {
            part,
            levels: Vec::new(),
            traces: Vec::new(),
            leaf: Vec::new(),
            leaf_len: Vec::new(),
            image: Vec::new(),
            preimage: Vec::new(),
            seen: Vec::new(),
        };
        if !search.fix_everything(&mut cells, &mut tasks, &mut group, goal) {
            group.stopped = true;
        } else if !search.levels.is_empty() {
            search.leaf = search.part.order.clone();
            search.leaf_len = search.part.len.clone();
            search.image = (0..n).map(|v| v as V).collect();
            search.preimage = search.image.clone();
            search.seen = vec![0; n];
            search.find_orbits(&mut group, goal);
        }
        part.undo(cuts);
        // The search only looked at cells it fixed a vertex of.
        if goal == Goal::CellsAreOrbits && !group.stopped {
            group.stopped = cells_in(part, spans).any(|(cell, len)| {
                group.orbits.size(part.members(cell)[0] as usize) != len as usize
            });
        }
        group
    }
}

/// The cells that make up `spans`.
fn cells_in<'s>(part: &'s Partition, spans: &'s [Span]) -> impl Iterator<Item = Span> + 's {
    spans.iter().flat_map(move |&(from, len)| {
        let mut cell = from;
        std::iter::from_fn(move || {
            (cell < from + len).then(|| {
                let found = (cell, part.len[cell as usize]);
                cell += found.1;
                found
            })
        })
    })
}

impl Search<'_, '_> {
    /// Fix one vertex after the other until only free cells are left. Blocks are finished one by
    /// one, so the levels of a block follow each other. Returns `false` if a free cell already
    /// settles [`Goal::AnyAutomorphism`].
    fn fix_everything(
        &mut self,
        cells: &mut Vec<Span>,
        tasks: &mut Vec<Task>,
        group: &mut Group,
        goal: Goal,
    ) -> bool {
        while let Some(task) = tasks.pop() {
            let block = match task {
                Task::Block(block) => block,
                Task::Close(level) => {
                    self.levels[level].end = self.levels.len();
                    continue;
                }
            };
            let spans = cells.split_off(block.from);
            if block.free {
                if goal == Goal::AnyAutomorphism {
                    return false;
                }
                self.permute_freely(block.target, group, goal);
                continue;
            }
            let level = self.levels.len();
            let base = self.part.members(block.target)[0];
            let cuts = self.part.cuts.len();
            let trace_from = self.traces.len();
            self.part.individualize(base as usize, Trace::Record(&mut self.traces));
            self.levels.push(Level {
                cell: block.target,
                base,
                cuts,
                trace_from,
                trace_to: self.traces.len(),
                parent: block.parent,
                end: 0,
            });
            tasks.push(Task::Close(level));
            push_blocks(self.part, &spans, level, cells, tasks);
        }
        true
    }

    /// Add the symmetric group on a free cell, generated by a swap and a rotation.
    fn permute_freely(&mut self, cell: V, group: &mut Group, goal: Goal) {
        let members = self.part.members(cell);
        group.factors.extend(2..=members.len());
        for w in members.windows(2) {
            group.orbits.union(w[0] as usize, w[1] as usize);
        }
        if goal == Goal::Generators {
            let k = members.len();
            group.generators.push(vec![(members[0], members[1]), (members[1], members[0])]);
            if k > 2 {
                group.generators.push((0..k).map(|i| (members[i], members[(i + 1) % k])).collect());
            }
        }
    }

    /// Find the orbit of every base vertex among the automorphisms that fix the earlier ones.
    fn find_orbits(&mut self, group: &mut Group, goal: Goal) {
        // For each orbit the last level (counted from the end) at which it was ruled out.
        let mut ruled_out = vec![0u32; self.part.order.len()];
        for i in (0..self.levels.len()).rev() {
            let round = (self.levels.len() - i) as u32;
            self.part.undo(self.levels[i].cuts);
            let base = self.levels[i].base as usize;
            for v in self.part.members(self.levels[i].cell).to_vec() {
                let orbit = group.orbits.find(v as usize);
                if orbit == group.orbits.find(base) || ruled_out[orbit] == round {
                    continue;
                }
                match self.automorphism(i, v) {
                    Some(generator) => {
                        if goal == Goal::AnyAutomorphism {
                            group.stopped = true;
                            return;
                        }
                        for &(x, y) in &generator {
                            if let Some((keep, drop)) = group.orbits.union(x as usize, y as usize) {
                                ruled_out[keep] = ruled_out[keep].max(ruled_out[drop]);
                            }
                        }
                        if goal == Goal::Generators {
                            group.generators.push(generator);
                        }
                    }
                    None => {
                        if goal == Goal::CellsAreOrbits && self.levels[i].parent == NONE {
                            group.stopped = true;
                            return;
                        }
                        ruled_out[orbit] = round;
                    }
                }
            }
            group.factors.push(group.orbits.size(base));
        }
    }

    fn fix_like_level(&mut self, level: usize, v: V) -> bool {
        let Level { trace_from, trace_to, .. } = self.levels[level];
        self.part.individualize(v as usize, Trace::Match(&self.traces[trace_from..trace_to]))
    }

    /// Search an automorphism that fixes the bases before level `i` and maps the one of level `i`
    /// to `v`. The partition must be as it was before that level, and is so again afterwards.
    fn automorphism(&mut self, i: usize, v: V) -> Option<Generator> {
        let (cuts, end) = (self.levels[i].cuts, self.levels[i].end);
        let found = self.search_images(i, v, end);
        self.part.undo(cuts);
        found
    }

    fn search_images(&mut self, i: usize, v: V, end: usize) -> Option<Generator> {
        if !self.fix_like_level(i, v) {
            return None;
        }
        // `open[k]` belongs to level `i + 1 + k`.
        let mut open: Vec<Options> = Vec::new();
        let mut options: Vec<V> = Vec::new();
        let mut done = i;
        loop {
            // A finished block often is all that moves, as with copies of one piece.
            let next = done + 1;
            if next == end || done == i || self.levels[next].parent != done {
                if let Some(generator) = self.complete(self.levels[i].cuts) {
                    return Some(generator);
                }
                debug_assert!(next < end, "equal traces must give an automorphism");
            }
            let mut level = next;
            if next < end {
                let from = options.len();
                options.extend_from_slice(self.part.members(self.levels[next].cell));
                // Try the vertex itself first: most automorphisms move little.
                let base = self.levels[next].base;
                if let Some(at) = options[from..].iter().position(|&x| x == base) {
                    options.swap(from, from + at);
                }
                open.push(Options { next: from, end: options.len() });
            } else {
                level = done;
                self.part.undo(self.levels[done].cuts);
            }
            // Blocks do not interact, so a dead end is never the fault of a finished sibling:
            // go straight back to the level that split off the block.
            done = loop {
                if level == i {
                    return None;
                }
                let slot = &mut open[level - i - 1];
                if slot.next == slot.end {
                    level = self.levels[level].parent;
                    if level != i {
                        open.truncate(level - i);
                        options.truncate(open[level - i - 1].end);
                        self.part.undo(self.levels[level].cuts);
                    }
                    continue;
                }
                let w = options[slot.next];
                slot.next += 1;
                if self.fix_like_level(level, w) {
                    break level;
                }
                self.part.undo(self.levels[level].cuts);
            };
        }
    }

    /// Try to read an automorphism off the cells cut since `cuts`: map every cell that is final to
    /// its counterpart, and the vertices this leaves without an image back along the map.
    fn complete(&mut self, cuts: usize) -> Option<Generator> {
        let mut moved: Vec<V> = Vec::new();
        for &(new, parent) in &self.part.cuts[cuts..] {
            for cell in [new as usize, parent as usize] {
                let size = self.part.len[cell];
                if size != self.leaf_len[cell] {
                    continue;
                }
                for at in cell..cell + size as usize {
                    let (x, y) = (self.leaf[at], self.part.order[at]);
                    if x != y && self.image[x as usize] == x {
                        self.image[x as usize] = y;
                        self.preimage[y as usize] = x;
                        moved.push(x);
                    }
                }
            }
        }
        for k in 0..moved.len() {
            let y = self.image[moved[k] as usize];
            if self.image[y as usize] == y {
                let mut x = y;
                while self.preimage[x as usize] != x {
                    x = self.preimage[x as usize];
                }
                self.image[y as usize] = x;
                moved.push(y);
            }
        }

        let ok = !moved.is_empty() && moved.iter().all(|&x| self.keeps_edges_at(x));
        let generator = ok.then(|| moved.iter().map(|&x| (x, self.image[x as usize])).collect());
        for &x in &moved {
            let y = self.image[x as usize];
            self.preimage[y as usize] = y;
        }
        for &x in &moved {
            self.image[x as usize] = x;
        }
        generator
    }

    fn keeps_edges_at(&mut self, x: V) -> bool {
        let core = self.part.core;
        let y = self.image[x as usize];
        let (from, to) = (core.nbrs(x as usize), core.nbrs(y as usize));
        for &w in to {
            self.seen[w as usize] = y + 1;
        }
        from.len() == to.len()
            && from.iter().all(|&w| self.seen[self.image[w as usize] as usize] == y + 1)
    }
}
