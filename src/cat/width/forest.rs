//! Pathwidth and treedepth of trees, from the leaves to the root.
//!
//! What a rooted tree contributes to the rest is a short list of numbers, so trees of any size
//! take little time.

/// The vertices of a tree from the root on, each with the position of its parent.
fn from_root(nbrs: &[Vec<usize>], root: usize, cut: &[bool]) -> Vec<(usize, usize)> {
    let mut out = vec![(root, usize::MAX)];
    let mut at = 0;
    while at < out.len() {
        let (v, parent) = out[at];
        let above = out.get(parent).map(|p| p.0);
        out.extend(nbrs[v].iter().filter(|&&u| Some(u) != above && !cut[u]).map(|&u| (u, at)));
        at += 1;
    }
    out
}

pub fn treedepth(nbrs: &[Vec<usize>], root: usize) -> u32 {
    let list = from_root(nbrs, root, &vec![false; nbrs.len()]);
    // Rank the vertices so that between two of equal rank there is one of higher rank. A rank is
    // visible from the root if no higher one is on the way: seen from at least one child, or two.
    let mut visible = vec![(0u64, 0u64); list.len()];
    let mut most = 0;
    for at in (0..list.len()).rev() {
        let (once, twice) = visible[at];
        let above = 64 - twice.leading_zeros();
        let rank = above + (!(once >> above)).trailing_zeros();
        most = most.max(rank + 1);
        let own = once >> rank << rank | 1 << rank;
        if let Some(up) = visible.get_mut(list[at].1) {
            up.1 |= up.0 & own;
            up.0 |= own;
        }
    }
    most
}

/// The pathwidth of a rooted tree, and what must be known to extend it. The width is at least
/// `k + 1` if and only if three branches at some vertex have width `k` (for `k >= 1`). A vertex
/// with two branches of width `k` below it is critical: the rest of the tree must then stay below
/// `k`, and counts as a tree of its own.
#[derive(Clone, Copy, Default)]
struct Label {
    /// Widths of the tree, of what is left without the subtree of its critical vertex, and so on.
    widths: u64,
    /// Those that belong to a critical vertex; all but possibly the smallest.
    critical: u64,
}

impl Label {
    fn width(&self) -> u32 {
        63 - self.widths.leading_zeros()
    }

    fn join(children: &[Label]) -> Label {
        // A child that is itself cut off has only critical widths.
        let attached = children.iter().any(|c| c.widths != c.critical);
        let mut out = Label { widths: if attached { 2 } else { 1 }, critical: 0 };
        let all = children.iter().fold(0, |acc, c| acc | c.widths);
        let mut k = 1;
        while all >> k != 0 {
            let bit = 1u64 << k;
            let count = children.iter().filter(|c| c.widths & bit != 0).count();
            let critical = children.iter().any(|c| c.critical & bit != 0);
            let single = |bit| Label { widths: bit, critical: 0 };
            match count {
                0 => {}
                1 if !critical => out = single(bit),
                1 if out.widths & bit == 0 => {
                    out.widths |= bit;
                    out.critical |= bit;
                }
                2 if !critical => out = Label { widths: bit, critical: bit },
                _ => out = single(bit << 1),
            }
            k += 1;
        }
        out
    }
}

/// The pathwidth of a tree, and an order in which at most that many vertices with a later
/// neighbor precede any gap.
pub fn pathwidth(nbrs: &[Vec<usize>], root: usize) -> (u32, Vec<usize>) {
    let mut order = Vec::with_capacity(nbrs.len());
    let width = lay_out(nbrs, root, &mut vec![false; nbrs.len()], &mut order);
    (width, order)
}

/// Append a layout of the tree that `root` is in after the vertices in `cut` are taken out.
///
/// A tree of width `k` has a path that leaves only trees of width below `k`. Those are laid out
/// one after another, behind the path vertex that they hang on. The depth of the recursion is the
/// width, which is at most logarithmic.
fn lay_out(nbrs: &[Vec<usize>], root: usize, cut: &mut [bool], order: &mut Vec<usize>) -> u32 {
    let list = from_root(nbrs, root, cut);
    let mut children: Vec<Vec<usize>> = vec![Vec::new(); list.len()];
    for (at, &(_, parent)) in list.iter().enumerate().skip(1) {
        children[parent].push(at);
    }
    let mut labels = vec![Label::default(); list.len()];
    for at in (0..list.len()).rev() {
        let below: Vec<Label> = children[at].iter().map(|&c| labels[c]).collect();
        labels[at] = Label::join(&below);
    }
    let width = labels[0].width();
    let wide =
        |at: usize| children[at].iter().copied().filter(|&c| labels[c].width() == width).collect::<Vec<_>>();
    let mut top = 0;
    let mut path = Vec::new();
    // Without a critical vertex the path starts at the root; else it bends there.
    while let [only] = wide(top)[..] {
        path.push(top);
        top = only;
    }
    let ends = wide(top);
    if ends.len() == 2 {
        path.clear();
        let mut at = Some(ends[0]);
        while let Some(c) = at {
            path.push(c);
            at = wide(c).first().copied();
        }
        path.reverse();
        path.push(top);
        let mut at = Some(ends[1]);
        while let Some(c) = at {
            path.push(c);
            at = wide(c).first().copied();
        }
    } else {
        path.push(top);
    }
    let path: Vec<usize> = path.into_iter().map(|at| list[at].0).collect();
    drop((children, labels, list));
    path.iter().for_each(|&v| cut[v] = true);
    for v in path {
        order.push(v);
        for &u in &nbrs[v] {
            if !cut[u] {
                lay_out(nbrs, u, cut, order);
            }
        }
    }
    width
}
