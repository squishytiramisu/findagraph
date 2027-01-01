//! Ordered partition of the core vertices with colour refinement and undo.

use super::twins::Core;
use super::V;

/// What refinement does with the sequence of splits and neighbor counts it meets. Two refinements
/// of the same partition with equal traces lead to partitions that agree in every neighbor count
/// between cells, position by position.
pub enum Trace<'a> {
    Ignore,
    Record(&'a mut Vec<V>),
    /// Stop at the first difference from this trace.
    Match(&'a [V]),
}

impl Trace<'_> {
    #[inline]
    fn accepts(&mut self, x: V) -> bool {
        match self {
            Trace::Ignore => true,
            Trace::Record(out) => {
                out.push(x);
                true
            }
            Trace::Match(rest) => match rest.split_first() {
                Some((&first, tail)) if first == x => {
                    *rest = tail;
                    true
                }
                _ => false,
            },
        }
    }
}

/// Positions `from..from + len` of a partition, a union of whole cells.
pub type Span = (V, V);

/// A cell is a run of positions and is named by its first one.
pub struct Partition<'a> {
    pub core: &'a Core,
    /// Vertex at each position.
    pub order: Vec<V>,
    place: Vec<V>,
    /// Cell of each vertex.
    pub cell: Vec<V>,
    /// Length of the cell that starts at a position.
    pub len: Vec<V>,
    /// `(new cell, cell it was cut from)`; undoing them last to first always joins neighbors.
    pub cuts: Vec<(V, V)>,
    queue: Vec<V>,
    queued: Vec<bool>,
    /// Neighbors of each vertex in the splitting cell.
    count: Vec<V>,
    /// Vertices with a nonzero count in each cell; zero for all cells between calls.
    pub hits: Vec<V>,
    splitter: Vec<V>,
    touched: Vec<V>,
}

impl<'a> Partition<'a> {
    /// The coarsest equitable partition that separates vertices of different `colour`.
    pub fn new(core: &'a Core, colour: impl Fn(usize) -> u32) -> Self {
        let n = core.n();
        let mut p = Partition {
            core,
            order: (0..n).map(|v| v as V).collect(),
            place: vec![0; n],
            cell: vec![0; n],
            len: vec![0; n],
            cuts: Vec::with_capacity(n),
            queue: Vec::new(),
            queued: vec![false; n],
            count: vec![0; n],
            hits: vec![0; n],
            splitter: Vec::new(),
            touched: Vec::new(),
        };
        if n == 0 {
            return p;
        }
        p.order.sort_by_key(|&v| colour(v as usize));
        let mut ends = Vec::new();
        for i in 0..n {
            p.place[p.order[i] as usize] = i as V;
            if i + 1 == n || colour(p.order[i] as usize) != colour(p.order[i + 1] as usize) {
                ends.push(i + 1);
            }
        }
        p.len[0] = n as V;
        for w in (1..ends.len()).rev() {
            p.cut(ends[w - 1], 0, ends[w] - ends[w - 1]);
        }
        p.enqueue(0);
        for &end in &ends[..ends.len() - 1] {
            p.enqueue(end);
        }
        p.refine(Trace::Ignore);
        p
    }

    pub fn num_cells(&self) -> usize {
        self.cuts.len() + usize::from(!self.order.is_empty())
    }

    /// The vertices of a cell, in no particular order.
    pub fn members(&self, cell: V) -> &[V] {
        &self.order[cell as usize..][..self.len[cell as usize] as usize]
    }

    fn enqueue(&mut self, cell: usize) {
        self.queued[cell] = true;
        self.queue.push(cell as V);
    }

    /// Make the last `size` positions of `parent` the cell `new`.
    fn cut(&mut self, new: usize, parent: usize, size: usize) {
        self.len[parent] -= size as V;
        self.len[new] = size as V;
        for &v in &self.order[new..new + size] {
            self.cell[v as usize] = new as V;
        }
        self.cuts.push((new as V, parent as V));
    }

    fn move_to(&mut self, v: usize, to: usize) {
        let from = self.place[v] as usize;
        let other = self.order[to];
        self.order.swap(from, to);
        self.place[other as usize] = from as V;
        self.place[v] = to as V;
    }

    /// Return to the time when there were `cuts` cuts. The order inside cells may differ.
    pub fn undo(&mut self, cuts: usize) {
        while self.cuts.len() > cuts {
            let Some((new, parent)) = self.cuts.pop() else { return };
            let size = self.len[new as usize];
            for &v in &self.order[new as usize..][..size as usize] {
                self.cell[v as usize] = parent;
            }
            self.len[parent as usize] += size;
        }
    }

    /// Give `v` a cell of its own and refine. Returns whether the trace was accepted.
    pub fn individualize(&mut self, v: usize, trace: Trace) -> bool {
        let cell = self.cell[v] as usize;
        let last = cell + self.len[cell] as usize - 1;
        if last > cell {
            self.move_to(v, last);
            self.cut(last, cell, 1);
            self.enqueue(last);
        }
        self.refine(trace)
    }

    /// Cut the given vertices off the rest of their cells, without refining. Returns their cells.
    pub fn separate(&mut self, vertices: &[V]) -> Vec<Span> {
        let mut cells = Vec::new();
        for &v in vertices {
            let cell = self.cell[v as usize] as usize;
            if self.hits[cell] == 0 {
                cells.push(cell);
            }
            self.hits[cell] += 1;
            self.move_to(v as usize, cell + (self.len[cell] - self.hits[cell]) as usize);
        }
        let mut spans = Vec::with_capacity(cells.len());
        for cell in cells {
            let size = std::mem::take(&mut self.hits[cell]);
            let from = cell + (self.len[cell] - size) as usize;
            if from > cell {
                self.cut(from, cell, size as usize);
            }
            spans.push((from as V, size));
        }
        spans
    }

    /// Split cells until any two vertices of a cell have equally many neighbors in every cell.
    /// Every step depends on positions only, never on vertex names. Returns `false`, with the
    /// refinement unfinished, once the trace is not accepted.
    fn refine(&mut self, mut trace: Trace) -> bool {
        let mut ok = true;
        let mut head = 0;
        while ok && head < self.queue.len() {
            // Nothing left to split; only a trace needs the remaining counts.
            if matches!(trace, Trace::Ignore) && self.num_cells() == self.order.len() {
                break;
            }
            let splitter = self.queue[head];
            head += 1;
            self.queued[splitter as usize] = false;
            ok = self.split_by(splitter, &mut trace);
        }
        for &cell in &self.queue[head..] {
            self.queued[cell as usize] = false;
        }
        self.queue.clear();
        ok && !matches!(trace, Trace::Match([_, ..]))
    }

    fn split_by(&mut self, splitter: V, trace: &mut Trace) -> bool {
        let core = self.core;
        let from = splitter as usize;
        let mut members = std::mem::take(&mut self.splitter);
        let mut touched = std::mem::take(&mut self.touched);
        members.clear();
        members.extend_from_slice(&self.order[from..from + self.len[from] as usize]);
        // Collect the vertices with neighbors in the splitter at the end of their cells.
        for &w in &members {
            for &x in core.nbrs(w as usize) {
                let x = x as usize;
                self.count[x] += 1;
                if self.count[x] == 1 {
                    let cell = self.cell[x] as usize;
                    if self.hits[cell] == 0 {
                        touched.push(cell as V);
                    }
                    self.hits[cell] += 1;
                    if self.len[cell] > 1 {
                        self.move_to(x, cell + (self.len[cell] - self.hits[cell]) as usize);
                    }
                }
            }
        }
        touched.sort_unstable();
        let mut ok = trace.accepts(splitter) && trace.accepts(touched.len() as V);
        for &cell in &touched {
            let cell = cell as usize;
            let hits = std::mem::take(&mut self.hits[cell]) as usize;
            let end = cell + self.len[cell] as usize;
            ok = ok && trace.accepts(cell as V) && self.split_cell(cell, end - hits, end, trace);
            for &x in &self.order[end - hits..end] {
                self.count[x as usize] = 0;
            }
        }
        touched.clear();
        self.splitter = members;
        self.touched = touched;
        ok
    }

    /// Split the cell at `cell..end`, whose vertices from `hit` on have a nonzero count.
    fn split_cell(&mut self, cell: usize, hit: usize, end: usize, trace: &mut Trace) -> bool {
        let first = self.count[self.order[hit] as usize];
        let uniform =
            self.order[hit + 1..end].iter().all(|&x| self.count[x as usize] == first);
        if uniform {
            // The common cases: nothing to split, or only vertices without a neighbor to leave out.
            if !(trace.accepts(first) && trace.accepts((end - hit) as V)) {
                return false;
            }
            if hit > cell {
                self.cut(hit, cell, end - hit);
                let new_is_larger = end - hit > hit - cell;
                let split_by = if self.queued[cell] || !new_is_larger { hit } else { cell };
                self.enqueue(split_by);
            }
            return true;
        }

        let count = &self.count;
        self.order[hit..end].sort_unstable_by_key(|&x| count[x as usize]);
        for i in hit..end {
            self.place[self.order[i] as usize] = i as V;
        }
        // Cut from the right, so that undoing joins neighbors.
        let mut to = end;
        let mut largest = cell;
        let mut largest_size = 0;
        let cuts = self.cuts.len();
        while to > cell {
            let mut from = cell;
            if to > hit {
                let c = self.count[self.order[to - 1] as usize];
                from = hit
                    + self.order[hit..to].partition_point(|&x| self.count[x as usize] < c);
                if !(trace.accepts(c) && trace.accepts((to - from) as V)) {
                    return false;
                }
            }
            if to - from >= largest_size {
                (largest, largest_size) = (from, to - from);
            }
            if from > cell {
                self.cut(from, cell, to - from);
            }
            to = from;
        }
        // Counts into the parent cell are known, so one part can be left out: the largest.
        let was_queued = self.queued[cell];
        if !was_queued && largest != cell {
            self.enqueue(cell);
        }
        for i in cuts..self.cuts.len() {
            let part = self.cuts[i].0 as usize;
            if was_queued || part != largest {
                self.enqueue(part);
            }
        }
        true
    }
}
