//! Collapsing twins, so that thousands of leaves, isolated vertices or clones cost nothing.

use super::V;
use crate::graph::bits::Bits;
use crate::graph::Graph;

/// A core vertex together with the vertices collapsed into it. Swapping twins makes every unit a
/// single vertex orbit, so what happens inside it can be counted apart from the core.
#[derive(Clone, Copy)]
pub struct Unit {
    /// Equal exactly for units collapsed in the same way.
    pub colour: u32,
    /// Orbits of the edges inside the unit.
    pub edge_orbits: usize,
    /// Orbits of the ordered pairs inside the unit, a vertex with itself included.
    pub pair_orbits: usize,
    /// Vertices to fix so that nothing inside the unit can move.
    pub fixing: usize,
}

/// A graph without twins of equal colour, in compressed adjacency lists.
pub struct Core {
    starts: Vec<usize>,
    nbrs: Vec<V>,
    pub units: Vec<Unit>,
    /// Factors of the number of automorphisms that map every unit to itself.
    pub factors: Vec<usize>,
}

impl Core {
    pub fn n(&self) -> usize {
        self.units.len()
    }

    /// Neighbors of `v` in ascending order.
    #[inline]
    pub fn nbrs(&self, v: usize) -> &[V] {
        &self.nbrs[self.starts[v]..self.starts[v + 1]]
    }

    /// Position of the edge `{u, v}` among all adjacency lists, from the side of its smaller end.
    pub fn edge_slot(&self, u: usize, v: usize) -> usize {
        let (u, v) = (u.min(v), u.max(v) as V);
        self.starts[u] + self.nbrs(u).partition_point(|&w| w < v)
    }

    /// Length of all adjacency lists together.
    pub fn slots(&self) -> usize {
        self.nbrs.len()
    }
}

/// Scrambled value of a vertex (SplitMix64), summed over a neighborhood to find equal ones fast.
fn weight(v: usize) -> u64 {
    let mut z = (v as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Call `f` on every element in ascending order.
fn for_each<B: Bits>(mut set: B, mut f: impl FnMut(usize)) {
    // Finding the smallest element looks at up to `CAPACITY / 64` words, so testing every bit is
    // faster on wide rows with many elements.
    if set.count_ones() > 64 {
        (0..B::CAPACITY).filter(|&i| set.has(i)).for_each(f);
        return;
    }
    while set != B::ZERO {
        f(set.trailing_zeros() as usize);
        set.clear_lowest();
    }
}

/// Collapse classes of equally coloured twins, alternating between non-adjacent and adjacent ones,
/// until none are left. Units at least double in size when they are collapsed again, so there are
/// few rounds.
pub fn collapse<B: Bits>(g: &Graph<B>) -> Core {
    let n = g.n();
    let single = Unit { colour: 0, edge_orbits: 0, pair_orbits: 1, fixing: 0 };
    let mut units = vec![single; n];
    let mut factors = Vec::new();
    let mut live = B::first(n);
    let mut alive: Vec<usize> = (0..n).collect();
    let mut hash = vec![0u64; n];
    for (v, h) in hash.iter_mut().enumerate() {
        for_each(g.row(v), |w| *h = h.wrapping_add(weight(w)));
    }

    let mut colours = 1;
    let mut adjacent = false;
    let mut idle_rounds = 0;
    let mut keys: Vec<(u32, u64, usize)> = Vec::with_capacity(n);
    while idle_rounds < 2 {
        keys.clear();
        keys.extend(alive.iter().map(|&v| {
            let own = if adjacent { weight(v) } else { 0 };
            (units[v].colour, hash[v].wrapping_add(own), v)
        }));
        keys.sort_unstable();
        // Twins have equal sets; two different sets with one hash at worst hide some twins.
        let nbhd = |v: usize| (if adjacent { g.row(v) | B::bit(v) } else { g.row(v) }) & live;
        let mut classes = Vec::new();
        let mut removed = Vec::new();
        let mut from = 0;
        while from < keys.len() {
            let (colour, h, rep) = keys[from];
            let mut to = from + 1;
            while to < keys.len()
                && (keys[to].0, keys[to].1) == (colour, h)
                && nbhd(keys[to].2) == nbhd(rep)
            {
                removed.push(keys[to].2);
                to += 1;
            }
            if to - from > 1 {
                classes.push((colour, to - from, rep));
            }
            from = to;
        }

        idle_rounds = if classes.is_empty() { idle_rounds + 1 } else { 0 };
        classes.sort_unstable();
        for (i, &(colour, size, rep)) in classes.iter().enumerate() {
            if i == 0 || (classes[i - 1].0, classes[i - 1].1) != (colour, size) {
                colours += 1;
            }
            factors.extend(2..=size);
            let unit = &mut units[rep];
            unit.colour = colours;
            unit.edge_orbits += usize::from(adjacent);
            unit.pair_orbits += 1;
            unit.fixing = if unit.fixing == 0 { size - 1 } else { size * unit.fixing };
        }
        for &v in &removed {
            live &= !B::bit(v);
        }
        for &v in &removed {
            for_each(g.row(v) & live, |w| hash[w] = hash[w].wrapping_sub(weight(v)));
        }
        if !removed.is_empty() {
            alive.retain(|&v| live.has(v));
        }
        adjacent = !adjacent;
    }

    let mut index = vec![0 as V; n];
    for (i, &v) in alive.iter().enumerate() {
        index[v] = i as V;
    }
    let mut starts = Vec::with_capacity(alive.len() + 1);
    let mut nbrs = Vec::with_capacity(if alive.len() == n { 2 * g.m() } else { 0 });
    starts.push(0);
    for &v in &alive {
        for_each(g.row(v) & live, |w| nbrs.push(index[w]));
        starts.push(nbrs.len());
    }
    Core { starts, nbrs, units: alive.iter().map(|&v| units[v]).collect(), factors }
}
