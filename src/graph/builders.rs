use crate::graph::bits::Bits;
use crate::graph::Graph;
use crate::query::spec::Spec;

/// Fast deterministic xorshift64* PRNG using only `std`.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        let s = if seed == 0 {
            0x9e37_79b9_7f4a_7c15
        } else {
            seed
        };
        Self(s)
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    pub fn next_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        (self.next_u64() % bound as u64) as usize
    }

    pub fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / (1u64 << 53) as f64)
    }
}

fn shuffle(slice: &mut [usize], rng: &mut Rng) {
    for i in (1..slice.len()).rev() {
        let j = rng.next_usize(i + 1);
        slice.swap(i, j);
    }
}

/// Realize a simple graph with the exact given degree sequence via Havel-Hakimi.
/// Returns `None` if the sequence is not graphical or exceeds `BitGraph` capacity (`n > B::CAPACITY`).
pub fn havel_hakimi<B: Bits>(degrees: &[usize]) -> Option<Graph<B>> {
    let n = degrees.len();
    if n > B::CAPACITY {
        return None;
    }

    let mut sum = 0usize;
    for &d in degrees {
        if d >= n {
            return None;
        }
        sum = sum.checked_add(d)?;
    }
    if !sum.is_multiple_of(2) {
        return None;
    }

    let mut rem = vec![(0usize, 0usize); n];
    for (i, &d) in degrees.iter().enumerate() {
        rem[i] = (d, i);
    }
    let mut head = 0usize;
    let mut tail = n;
    rem[..tail].sort_unstable_by_key(|x| std::cmp::Reverse(x.0));
    let mut g = Graph::empty(n);

    loop {
        while tail > head && rem[tail - 1].0 == 0 {
            tail -= 1;
        }
        if head == tail {
            break;
        }

        let (d, u) = rem[head];
        head += 1;
        if d > tail - head {
            return None;
        }
        for slot in &mut rem[head..head + d] {
            if slot.0 == 0 {
                return None;
            }
            slot.0 -= 1;
            g.add_edge(u, slot.1);
        }
        if head + d < tail && rem[head + d - 1].0 < rem[head + d].0 {
            rem[head..tail].sort_unstable_by_key(|x| std::cmp::Reverse(x.0));
        }
    }

    Some(g)
}

/// Build a `k`-regular circulant graph on `n` vertices (connected whenever `k >= 2`,
/// or `k == 1 && n == 2`, or `k == 0 && n == 1`).
/// Requires `1 <= n <= B::CAPACITY`, `k < n`, and `n * k` even.
pub fn regular_circulant<B: Bits>(n: usize, k: usize) -> Option<Graph<B>> {
    if n == 0 || n > B::CAPACITY || k >= n {
        return None;
    }
    if n.checked_mul(k)? % 2 != 0 {
        return None;
    }

    let mut g = Graph::empty(n);
    let half = k / 2;
    for u in 0..n {
        for d in 1..=half {
            g.add_edge(u, (u + d) % n);
        }
    }
    if k % 2 == 1 {
        let opp = n / 2;
        for u in 0..opp {
            g.add_edge(u, u + opp);
        }
    }
    Some(g)
}

/// Build a `k`-regular bipartite graph on `n` vertices with parts `0..h` and `h..n` (`h = n / 2`).
/// Connects `u in 0..h` to `(u + i) % h + h` for `i in 0..k`.
/// Requires even `n >= 2`, `n <= B::CAPACITY`, and `k <= n / 2`.
pub fn regular_bipartite<B: Bits>(n: usize, k: usize) -> Option<Graph<B>> {
    if n < 2 || n > B::CAPACITY || !n.is_multiple_of(2) {
        return None;
    }
    let h = n / 2;
    if k > h {
        return None;
    }

    let mut g = Graph::empty(n);
    for u in 0..h {
        for i in 0..k {
            g.add_edge(u, (u + i) % h + h);
        }
    }
    Some(g)
}

/// Choose the tightest constructive seeder matching `spec`.
pub fn seed_for_spec<B: Bits>(spec: &Spec, rng: &mut Rng) -> Option<Graph<B>> {
    let n = spec.n;
    if n > B::CAPACITY {
        return None;
    }

    if let Some(ref seq) = spec.degree_seq {
        if seq.len() != n {
            return None;
        }
        return havel_hakimi(seq);
    }

    if let Some(k) = spec.regular {
        return if spec.bipartite {
            regular_bipartite(n, k)
        } else {
            regular_circulant(n, k)
        };
    }

    if spec.bipartite {
        return seed_bipartite(spec, rng);
    }

    seed_general(spec, rng)
}

fn seed_bipartite<B: Bits>(spec: &Spec, rng: &mut Rng) -> Option<Graph<B>> {
    let n = spec.n;
    let left_len = n / 2;
    let right_len = n - left_len;
    let max_possible = left_len * right_len;
    let max_deg = spec.max_degree.unwrap_or(n);

    let deg_cap_m = left_len
        .saturating_mul(max_deg)
        .min(right_len.saturating_mul(max_deg))
        .min(max_possible);

    let target_m = match spec.m {
        Some(m) => {
            if m > max_possible || m > deg_cap_m {
                return None;
            }
            m
        }
        None => {
            let base = if spec.connected && n > 1 {
                (n - 1).max(n.min(max_possible))
            } else {
                n.min(max_possible)
            };
            base.min(deg_cap_m)
        }
    };

    let mut g = Graph::empty(n);

    if spec.connected && n > 1 {
        if left_len == 0 || right_len == 0 || max_deg == 0 {
            return None;
        }
        if n > 2 && max_deg < 2 {
            return None;
        }
        if target_m < n - 1 {
            return None;
        }

        let mut left_buf = vec![0usize; n];
        let mut right_buf = vec![0usize; n];
        for i in 0..left_len {
            left_buf[i] = i;
        }
        for i in 0..right_len {
            right_buf[i] = left_len + i;
        }
        let left = &mut left_buf[..left_len];
        let right = &mut right_buf[..right_len];
        shuffle(left, rng);
        shuffle(right, rng);

        // Alternating spanning path across the two partitions (max degree <= 2).
        if right_len > left_len {
            let mut prev = right[0];
            for i in 0..left_len {
                g.add_edge(prev, left[i]);
                g.add_edge(left[i], right[i + 1]);
                prev = right[i + 1];
            }
        } else {
            let mut prev = left[0];
            g.add_edge(prev, right[0]);
            prev = right[0];
            for i in 1..left_len {
                g.add_edge(prev, left[i]);
                g.add_edge(left[i], right[i]);
                prev = right[i];
            }
        }
    }

    if g.m() < target_m && left_len > 0 && right_len > 0 {
        let max_attempts = target_m.saturating_mul(16).max(64);
        let mut attempts = 0usize;
        while g.m() < target_m && attempts < max_attempts {
            attempts += 1;
            let u = rng.next_usize(left_len);
            let v = left_len + rng.next_usize(right_len);
            if g.degree(u) < max_deg && g.degree(v) < max_deg {
                g.add_edge(u, v);
            }
        }
        if g.m() < target_m {
            'fill: for u in 0..left_len {
                if g.degree(u) >= max_deg {
                    continue;
                }
                for v in left_len..n {
                    if g.degree(u) >= max_deg {
                        break;
                    }
                    if g.degree(v) < max_deg {
                        g.add_edge(u, v);
                        if g.m() == target_m {
                            break 'fill;
                        }
                    }
                }
            }
        }
    }

    Some(g)
}

fn seed_general<B: Bits>(spec: &Spec, rng: &mut Rng) -> Option<Graph<B>> {
    let n = spec.n;
    let max_possible = n.saturating_mul(n.saturating_sub(1)) / 2;
    let max_deg = spec.max_degree.unwrap_or(n.saturating_sub(1));
    let deg_cap_m = (n.saturating_mul(max_deg) / 2).min(max_possible);

    let target_m = match spec.m {
        Some(m) => {
            if m > max_possible || m > deg_cap_m {
                return None;
            }
            m
        }
        None => {
            let base = if spec.connected && n > 1 {
                (n - 1).max((n + n / 2).min(max_possible))
            } else {
                (n + n / 2).min(max_possible)
            };
            base.min(deg_cap_m)
        }
    };

    let mut g = Graph::empty(n);

    if spec.connected && n > 1 {
        if max_deg == 0 || target_m < n - 1 {
            return None;
        }
        if n > 2 && max_deg < 2 {
            return None;
        }

        let mut perm_buf = vec![0usize; n];
        for i in 0..n {
            perm_buf[i] = i;
        }
        let perm = &mut perm_buf[..n];
        shuffle(perm, rng);

        for i in 1..n {
            let v = perm[i];
            let start = rng.next_usize(i);
            let mut chosen = None;
            for offset in 0..i {
                let candidate = perm[(start + offset) % i];
                if g.degree(candidate) < max_deg {
                    chosen = Some(candidate);
                    break;
                }
            }
            let u = chosen?;
            g.add_edge(u, v);
        }
    }

    if g.m() < target_m && n > 1 {
        let max_attempts = target_m.saturating_mul(16).max(64);
        let mut attempts = 0usize;
        while g.m() < target_m && attempts < max_attempts {
            attempts += 1;
            let u = rng.next_usize(n);
            let v = rng.next_usize(n);
            if u != v && g.degree(u) < max_deg && g.degree(v) < max_deg {
                g.add_edge(u, v);
            }
        }
        if g.m() < target_m {
            'fill: for u in 0..n {
                if g.degree(u) >= max_deg {
                    continue;
                }
                for v in (u + 1)..n {
                    if g.degree(u) >= max_deg {
                        break;
                    }
                    if g.degree(v) < max_deg {
                        g.add_edge(u, v);
                        if g.m() == target_m {
                            break 'fill;
                        }
                    }
                }
            }
        }
    }

    Some(g)
}

/// A random graph with `m` edges, or a complete one if there are not that many pairs.
pub fn random_graph_with_edges<B: Bits>(n: usize, m: usize, rng: &mut Rng) -> Graph<B> {
    let max_m = n.saturating_mul(n.saturating_sub(1)) / 2;
    let target = m.min(max_m);
    let mut g = Graph::empty(n);
    if target == 0 || n < 2 {
        return g;
    }
    if n > 128 && target <= max_m / 2 {
        // Listing every pair would take a gigabyte at the largest sizes.
        let mut added = 0;
        while added < target {
            let (u, v) = (rng.next_usize(n), rng.next_usize(n));
            if u != v && !g.has_edge(u, v) {
                g.add_edge(u, v);
                added += 1;
            }
        }
        return g;
    }
    let mut edges = Vec::with_capacity(max_m);
    for u in 0..n {
        for v in (u + 1)..n {
            edges.push((u, v));
        }
    }
    // Partial Fisher-Yates shuffle
    for i in 0..target {
        let j = i + rng.next_usize(edges.len() - i);
        edges.swap(i, j);
        let (u, v) = edges[i];
        g.add_edge(u, v);
    }
    g
}

/// A `k`-regular graph after many random switches. `None` if there is none on `n` vertices.
pub fn random_regular_start<B: Bits>(n: usize, k: usize, rng: &mut Rng) -> Option<Graph<B>> {
    let mut g = regular_circulant(n, k)?;
    if n < 4 || k == 0 || k >= n - 1 {
        return Some(g);
    }
    // Perturb with random edge 2-switches so each restart explores a new basin.
    let mut edges = Vec::with_capacity(g.m());
    for u in 0..n {
        for v in (u + 1)..n {
            if g.has_edge(u, v) {
                edges.push((u, v));
            }
        }
    }
    let num_e = edges.len();
    if num_e < 2 {
        return Some(g);
    }
    for _ in 0..(num_e * 2) {
        let i = rng.next_usize(num_e);
        let j = rng.next_usize(num_e);
        if i == j {
            continue;
        }
        let (u, v) = edges[i];
        let (x, y) = edges[j];
        if u == x || u == y || v == x || v == y {
            continue;
        }
        if !g.has_edge(u, x) && !g.has_edge(v, y) && g.two_switch(u, v, x, y) {
            edges[i] = (u.min(x), u.max(x));
            edges[j] = (v.min(y), v.max(y));
        }
    }
    Some(g)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rng_is_deterministic_and_bounded() {
        let mut a = Rng::new(0);
        let mut b = Rng::new(0);
        for _ in 0..16 {
            assert_eq!(a.next_u64(), b.next_u64());
        }
        let mut c = Rng::new(42);
        for _ in 0..100 {
            assert!(c.next_usize(7) < 7);
            let f = c.next_f64();
            assert!((0.0..1.0).contains(&f));
        }
        assert_eq!(c.next_usize(0), 0);
    }

    #[test]
    fn havel_hakimi_valid_and_invalid() {
        let seq = [3, 3, 2, 2, 2];
        let g = havel_hakimi::<u128>(&seq).expect("sequence is graphical");
        let mut got = g.degrees();
        got.sort_unstable_by(|a, b| b.cmp(a));
        assert_eq!(got, seq);

        let empty = havel_hakimi::<u128>(&[]).expect("empty is graphical");
        assert_eq!(empty.n(), 0);
        assert_eq!(empty.m(), 0);

        assert!(havel_hakimi::<u128>(&[3, 1, 1]).is_none());
        assert!(havel_hakimi::<u128>(&[4, 1, 1, 1]).is_none());
        assert!(havel_hakimi::<u128>(&[3, 3, 3, 1]).is_none());
    }

    #[test]
    fn regular_circulant_even_and_odd_k() {
        let g_even = regular_circulant::<u128>(8, 4).expect("8,4 valid");
        assert!(g_even.is_connected());
        assert!(g_even.degrees().into_iter().all(|d| d == 4));

        let g_odd = regular_circulant::<u128>(6, 3).expect("6,3 valid");
        assert!(g_odd.is_connected());
        assert!(g_odd.degrees().into_iter().all(|d| d == 3));

        assert!(regular_circulant::<u128>(5, 3).is_none());
        assert!(regular_circulant::<u128>(4, 4).is_none());
        assert!(regular_circulant::<u128>(0, 0).is_none());
    }

    #[test]
    fn regular_bipartite_valid_and_invalid() {
        let g = regular_bipartite::<u128>(8, 3).expect("8,3 bipartite valid");
        assert!(g.is_bipartite());
        assert!(g.is_connected());
        assert!(g.degrees().into_iter().all(|d| d == 3));

        let g2 = regular_bipartite::<u128>(6, 2).expect("6,2 bipartite valid");
        assert!(g2.is_bipartite());
        assert!(g2.is_connected());
        assert!(g2.degrees().into_iter().all(|d| d == 2));

        assert!(regular_bipartite::<u128>(5, 2).is_none());
        assert!(regular_bipartite::<u128>(6, 4).is_none());
        assert!(regular_bipartite::<u128>(0, 0).is_none());
    }

    #[test]
    fn seed_for_spec_dispatches_correctly() {
        let mut rng = Rng::new(12345);

        let deg_spec = Spec {
            n: 4,
            degree_seq: Some(vec![2, 2, 1, 1]),
            ..Spec::default()
        };
        let g_deg = seed_for_spec::<u128>(&deg_spec, &mut rng).expect("degree_seq");
        let mut got = g_deg.degrees();
        got.sort_unstable_by(|a, b| b.cmp(a));
        assert_eq!(got, vec![2, 2, 1, 1]);

        let reg_bip_spec = Spec {
            n: 6,
            regular: Some(2),
            bipartite: true,
            ..Spec::default()
        };
        let g_rb = seed_for_spec::<u128>(&reg_bip_spec, &mut rng).expect("regular bipartite");
        assert!(g_rb.is_bipartite());
        assert!(g_rb.degrees().into_iter().all(|d| d == 2));

        let reg_spec = Spec {
            n: 6,
            regular: Some(3),
            ..Spec::default()
        };
        let g_reg = seed_for_spec::<u128>(&reg_spec, &mut rng).expect("regular circulant");
        assert!(g_reg.is_connected());
        assert!(g_reg.degrees().into_iter().all(|d| d == 3));

        let bip_spec = Spec {
            n: 7,
            m: Some(9),
            bipartite: true,
            connected: true,
            max_degree: Some(4),
            ..Spec::default()
        };
        let g_bip = seed_for_spec::<u128>(&bip_spec, &mut rng).expect("random bipartite");
        assert!(g_bip.is_bipartite());
        assert!(g_bip.is_connected());
        assert_eq!(g_bip.m(), 9);
        assert!(g_bip.degrees().into_iter().all(|d| d <= 4));

        let gen_spec = Spec {
            n: 10,
            m: Some(15),
            connected: true,
            max_degree: Some(4),
            ..Spec::default()
        };
        let g_gen = seed_for_spec::<u128>(&gen_spec, &mut rng).expect("random connected");
        assert!(g_gen.is_connected());
        assert_eq!(g_gen.m(), 15);
        assert!(g_gen.degrees().into_iter().all(|d| d <= 4));
    }
}
