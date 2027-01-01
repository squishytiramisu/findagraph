use crate::query::formula::{parse_formula, BoolExpr, CmpOp};
use crate::query::spec::{SearchResult, Spec};
use crate::proof::theory::{compare_property, refute, Requirement};

fn unsat(reason: String, conflicting: Vec<&str>, derivation: Vec<String>) -> Option<SearchResult> {
    Some(SearchResult::Unsat {
        reason,
        conflicting: conflicting.into_iter().map(String::from).collect(),
        derivation,
    })
}

/// Checks Erdős–Gallai graphicality for an arbitrary degree sequence.
fn is_graphical(seq: &[usize]) -> bool {
    let n = seq.len();
    if n == 0 {
        return true;
    }

    let mut d_stack = [0usize; 128];
    let mut pref_stack = [0u128; 129];
    let mut d_heap: Vec<usize>;
    let mut pref_heap: Vec<u128>;

    let (d, pref): (&mut [usize], &mut [u128]) = if n <= 128 {
        d_stack[..n].copy_from_slice(seq);
        (&mut d_stack[..n], &mut pref_stack[..=n])
    } else {
        d_heap = seq.to_vec();
        pref_heap = vec![0u128; n + 1];
        (&mut d_heap[..], &mut pref_heap[..])
    };

    d.sort_unstable_by(|a, b| b.cmp(a));

    if d[0] >= n {
        return false;
    }

    pref[0] = 0;
    for (i, &x) in d.iter().enumerate() {
        pref[i + 1] = pref[i] + x as u128;
    }
    let total = pref[n];
    if total % 2 != 0 {
        return false;
    }

    let mut j = n;
    for k in 1..=n {
        let k_u = k as u128;
        while j > k && d[j - 1] < k {
            j -= 1;
        }
        if j < k {
            j = k;
        }
        let lhs = pref[k];
        let rhs = k_u * (k_u - 1) + ((j - k) as u128) * k_u + (total - pref[j]);
        if lhs > rhs {
            return false;
        }
    }

    true
}

/// Fast necessary-condition feasibility check for simple graphs.
///
/// Returns `Some(SearchResult::Unsat { .. })` when a contradiction is proven,
/// or `None` when no contradiction is found.
pub fn check_feasibility(spec: &Spec) -> Option<SearchResult> {
    check_feasibility_with(spec, &[])
}

/// Like [`check_feasibility`], for graphs that must also satisfy `formulas`.
///
/// The direct rules come first, because their explanations are shorter. The theorems in
/// [`crate::proof::theory`] then look for contradictions that take more than one of them.
pub fn check_feasibility_with(spec: &Spec, formulas: &[Requirement]) -> Option<SearchResult> {
    check_direct_rules(spec).or_else(|| {
        let query = requirements(spec, formulas);
        let found = refute(spec.n, &query)?;
        Some(SearchResult::Unsat {
            reason: found.reason,
            conflicting: found.conflicting,
            derivation: found.derivation,
        })
    })
}

/// Everything that a query asks for, as formulas.
pub(crate) fn requirements(spec: &Spec, formulas: &[Requirement]) -> Vec<Requirement> {
    let mut query = formulas.to_vec();
    query.extend(spec_requirements(spec));
    query
}

/// The fields of `spec` as formulas over registered properties, labelled as in a query.
fn spec_requirements(spec: &Spec) -> Vec<Requirement> {
    use CmpOp::{Eq, Ge, Le};
    let mut out = Vec::new();
    let mut add = |label: String, expr: BoolExpr| out.push(Requirement { label, expr });

    for (wanted, label, name) in [
        (spec.connected, "connected", "is_connected"),
        (spec.bridgeless, "bridgeless", "is_bridgeless"),
        (spec.bipartite, "bipartite", "is_bipartite"),
        (spec.planar, "planar", "is_planar"),
        (spec.triangle_free, "triangle-free", "is_triangle_free"),
    ] {
        if wanted {
            add(label.to_string(), BoolExpr::BoolProp(name.to_string()));
        }
    }
    if let Some(want) = spec.hamiltonian {
        let is = BoolExpr::BoolProp("is_hamiltonian".to_string());
        if want {
            add("hamiltonian".to_string(), is);
        } else {
            add("non-hamiltonian".to_string(), BoolExpr::Not(Box::new(is)));
        }
    }
    for (value, label, name, op) in [
        (spec.m, "m=", "size", Eq),
        (spec.regular, "regular=", "max_degree", Eq),
        (spec.regular, "regular=", "min_degree", Eq),
        (spec.min_vertex_conn, "conn>=", "vertex_connectivity", Ge),
        (spec.min_girth, "girth>=", "girth", Ge),
        (spec.max_diameter, "diameter<=", "diameter", Le),
        (spec.exact_diameter, "diameter=", "diameter", Eq),
        (spec.max_degree, "max_degree=", "max_degree", Le),
        (spec.min_degree, "min_degree>=", "min_degree", Ge),
        (spec.max_clique, "omega<=", "clique_number", Le),
        (spec.exact_clique, "omega=", "clique_number", Eq),
        (spec.max_indep, "alpha<=", "independence_number", Le),
        (spec.exact_indep, "alpha=", "independence_number", Eq),
        (spec.max_chromatic, "chi<=", "chromatic_number", Le),
        (spec.exact_chromatic, "chi=", "chromatic_number", Eq),
        (spec.exact_chromatic_index, "chromatic_index=", "chromatic_index", Eq),
        (spec.max_degeneracy, "degeneracy<=", "degeneracy", Le),
        (spec.max_domination, "domination<=", "domination_number", Le),
    ] {
        if let Some(x) = value {
            add(format!("{label}{x}"), compare_property(name, op, x as f64));
        }
    }
    for k in &spec.no_cycles {
        let has = BoolExpr::BoolProp(format!("has_cycle_length({k})"));
        add(format!("no_cycles={k}"), BoolExpr::Not(Box::new(has)));
    }
    for formula in &spec.formulas {
        add(formula.clone(), parse_formula(formula).expect("a specification has valid formulas"));
    }
    if let Some(t) = spec.max_thickness {
        // By Euler's formula, t planar graphs have at most t(3n - 6) edges, so every part of the
        // graph has a vertex with fewer than 6t neighbors.
        let label = format!("thickness<={t}");
        if t == 1 {
            add(label.clone(), BoolExpr::BoolProp("is_planar".to_string()));
        }
        if spec.n >= 3 || t == 0 {
            let edges = t * (3 * spec.n).saturating_sub(6);
            add(label.clone(), compare_property("size", Le, edges as f64));
            add(label, compare_property("degeneracy", Le, (6 * t).saturating_sub(1) as f64));
        }
    }
    if let Some(gap) = spec.min_spectral_gap {
        add(format!("spectral_gap>={gap}"), compare_property("spectral_gap", Ge, gap));
    }
    if let Some(seq) = &spec.degree_seq {
        let count = |d: usize| seq.iter().filter(|x| **x == d).count();
        let sum = |power: u32| seq.iter().map(|d| (*d as f64).powi(power as i32)).sum::<f64>();
        for (name, x) in [
            ("max_degree", seq.iter().copied().max().unwrap_or(0) as f64),
            ("min_degree", seq.iter().copied().min().unwrap_or(0) as f64),
            ("size", sum(1) / 2.0),
            ("num_isolated", count(0) as f64),
            ("num_leaves", count(1) as f64),
            ("num_universal", seq.iter().filter(|d| **d + 1 == spec.n).count() as f64),
            ("first_zagreb_index", sum(2)),
            ("forgotten_index", sum(3)),
        ] {
            add("degrees".to_string(), compare_property(name, Eq, x));
        }
    }
    out
}

pub(crate) fn check_direct_rules(spec: &Spec) -> Option<SearchResult> {
    let n = spec.n;
    let n_u = n as u128;

    // 1. Empty vertex set cannot have edges or positive regularity.
    if n == 0 {
        if let Some(m) = spec.m {
            if m > 0 {
                return unsat(
                    format!("n=0 cannot have m={m} edges"),
                    vec!["n", "m"],
                    vec![format!("n = 0 implies m = 0, contradicts m = {m}")],
                );
            }
        }
        if let Some(k) = spec.regular {
            if k > 0 {
                return unsat(
                    format!("n=0 cannot be {k}-regular"),
                    vec!["n", "regular"],
                    vec![format!("n = 0 has no vertices to satisfy regular = {k}")],
                );
            }
        }
    }

    if let Some(cycle) = spec.rotation.filter(|&cycle| cycle == 0 || !n.is_multiple_of(cycle)) {
        return unsat(
            format!("{n} vertices cannot be divided into blocks of {cycle}"),
            vec!["n", "rotation"],
            vec![format!("a rotation by blocks of {cycle} needs a multiple of {cycle} vertices")],
        );
    }

    // 2. Regularity bounds, handshaking parity, and agreement with degree_seq.
    if let Some(k) = spec.regular {
        let k_u = k as u128;
        if k >= n {
            return unsat(
                format!("regular degree k={k} must be strictly less than n={n}"),
                vec!["n", "regular"],
                vec![format!(
                    "In a simple graph on {n} vertices, every degree is at most {}",
                    n.saturating_sub(1)
                )],
            );
        }
        if !(n_u * k_u).is_multiple_of(2) {
            return unsat(
                format!("handshaking parity violation: n*k = {n}*{k} is odd"),
                vec!["n", "regular"],
                vec![format!(
                    "Sum of degrees n*k = {} must be even (2*m)",
                    n_u * k_u
                )],
            );
        }
        if let Some(ref seq) = spec.degree_seq {
            if let Some((idx, &d)) = seq.iter().enumerate().find(|(_, &d)| d != k) {
                return unsat(
                    format!("degree_seq[{idx}]={d} conflicts with regular={k}"),
                    vec!["regular", "degree_seq"],
                    vec![format!("A {k}-regular graph requires every degree to equal {k}")],
                );
            }
        }
    }

    // 3. Degree sequence length, range, handshaking, edge count, and Erdős–Gallai.
    let mut seq_sum: Option<u128> = None;
    if let Some(ref seq) = spec.degree_seq {
        if seq.len() != n {
            return unsat(
                format!("degree_seq length {} does not match n={n}", seq.len()),
                vec!["n", "degree_seq"],
                vec![format!("Expected {n} entries in degree_seq, got {}", seq.len())],
            );
        }
        if let Some((idx, &d)) = seq.iter().enumerate().find(|(_, &d)| d >= n) {
            return unsat(
                format!("degree_seq[{idx}]={d} must be strictly less than n={n}"),
                vec!["n", "degree_seq"],
                vec![format!(
                    "In a simple graph on {n} vertices, every degree is < {n}"
                )],
            );
        }
        let sum: u128 = seq.iter().map(|&d| d as u128).sum();
        if !sum.is_multiple_of(2) {
            return unsat(
                format!("handshaking parity violation: degree_seq sum {sum} is odd"),
                vec!["degree_seq"],
                vec![format!("Sum of degrees ({sum}) must be even (2*m)")],
            );
        }
        if let Some(m) = spec.m {
            let two_m = 2 * (m as u128);
            if sum != two_m {
                return unsat(
                    format!("degree_seq sum {sum} does not equal 2*m={two_m}"),
                    vec!["m", "degree_seq"],
                    vec![format!("Handshaking lemma requires sum(d) = 2*m ({sum} != {two_m})")],
                );
            }
        }
        if !is_graphical(seq) {
            return unsat(
                "degree_seq is not graphical (fails Erdős–Gallai condition)".to_string(),
                vec!["degree_seq"],
                vec!["No simple graph realizes the specified degree sequence".to_string()],
            );
        }
        seq_sum = Some(sum);
    }

    // 4. Explicit edge count bounds and agreement with regularity.
    if let Some(m) = spec.m {
        let m_u = m as u128;
        let max_m = n_u.saturating_mul(n_u.saturating_sub(1)) / 2;
        if m_u > max_m {
            return unsat(
                format!("m={m} exceeds maximum simple graph edges {max_m} for n={n}"),
                vec!["n", "m"],
                vec![format!("Simple graph max edges: n*(n-1)/2 = {max_m} < {m}")],
            );
        }
        if let Some(k) = spec.regular {
            let nk = n_u * (k as u128);
            if 2 * m_u != nk {
                return unsat(
                    format!("2*m={} conflicts with n*k={nk}", 2 * m_u),
                    vec!["n", "m", "regular"],
                    vec![format!("Handshaking lemma requires 2*m = n*k ({} != {nk})", 2 * m_u)],
                );
            }
        }
    }

    // Implied edge count from explicit m, regularity, or degree sequence.
    let implied_m: Option<(u128, &str)> = if let Some(m) = spec.m {
        Some((m as u128, "m"))
    } else if let Some(k) = spec.regular {
        Some(((n_u * (k as u128)) / 2, "regular"))
    } else {
        seq_sum.map(|sum| (sum / 2, "degree_seq"))
    };

    // 5. Connectivity requirements.
    if spec.connected && n >= 2 {
        if let Some(m) = spec.m {
            if m < n - 1 {
                return unsat(
                    format!("connected graph on n={n} vertices requires at least {} edges, got m={m}", n - 1),
                    vec!["n", "m", "connected"],
                    vec![format!("Connectedness implies m >= n - 1 = {} > {m}", n - 1)],
                );
            }
        }
        if spec.regular == Some(0) {
            return unsat(
                format!("0-regular graph on n={n} vertices cannot be connected"),
                vec!["n", "regular", "connected"],
                vec!["Every vertex has degree 0, so no edges exist to connect vertices".to_string()],
            );
        }
    }

    let is_triangle_free = spec.triangle_free || spec.min_girth.is_some_and(|g| g >= 4);

    // 6. Planar Euler bound: m <= 3n - 6 for n >= 3.
    if spec.planar && n >= 3 {
        if let Some((m, m_src)) = implied_m {
            let bound = 3 * n_u - 6;
            if m > bound {
                return unsat(
                    format!("planar graph on n={n} vertices has at most {bound} edges, got m={m}"),
                    vec!["n", m_src, "planar"],
                    vec![format!("Euler's formula for planar graphs: m <= 3n - 6 = {bound} < {m}")],
                );
            }
        }
    }

    // 7. Planar triangle-free / bipartite Euler bound: m <= 2n - 4 for n >= 3.
    if spec.planar && (spec.bipartite || is_triangle_free) && n >= 3 {
        if let Some((m, m_src)) = implied_m {
            let bound = 2 * n_u - 4;
            if m > bound {
                let mut conflicting = vec!["n", m_src, "planar"];
                if spec.bipartite {
                    conflicting.push("bipartite");
                }
                if spec.triangle_free {
                    conflicting.push("triangle_free");
                }
                if spec.min_girth.is_some_and(|g| g >= 4) {
                    conflicting.push("min_girth");
                }
                return unsat(
                    format!(
                        "planar triangle-free/bipartite graph on n={n} vertices has at most {bound} edges, got m={m}"
                    ),
                    conflicting,
                    vec![format!(
                        "Euler's formula for triangle-free/bipartite planar graphs: m <= 2n - 4 = {bound} < {m}"
                    )],
                );
            }
        }
    }

    // 8. Bipartite k-regular with k >= 1 requires even n.
    if spec.bipartite {
        if let Some(k) = spec.regular {
            if k >= 1 && !n.is_multiple_of(2) {
                return unsat(
                    format!("bipartite {k}-regular graph must have even n, got n={n}"),
                    vec!["n", "regular", "bipartite"],
                    vec![format!(
                        "Parts A and B satisfy k*|A| = m = k*|B|, so with k={k} >= 1, |A| = |B| and n must be even"
                    )],
                );
            }
        }
    }

    // 9. Mantel's theorem for triangle-free graphs: m <= floor(n^2 / 4).
    if is_triangle_free {
        if let Some((m, m_src)) = implied_m {
            let bound = (n_u * n_u) / 4;
            if m > bound {
                let mut conflicting = vec!["n", m_src];
                if spec.triangle_free {
                    conflicting.push("triangle_free");
                }
                if spec.min_girth.is_some_and(|g| g >= 4) {
                    conflicting.push("min_girth");
                }
                return unsat(
                    format!("triangle-free graph on n={n} vertices has at most {bound} edges, got m={m}"),
                    conflicting,
                    vec![format!("Mantel's theorem: m <= floor(n^2 / 4) = {bound} < {m}")],
                );
            }
        }
    }

    // 10. Moore bound for regular graphs of high girth.
    if let (Some(g), Some(k)) = (spec.min_girth, spec.regular) {
        if k >= 2 {
            let k_u = k as u128;
            if g >= 6 {
                let bound = 2 * (k_u * k_u - k_u + 1);
                if n_u < bound {
                    return unsat(
                        format!("{k}-regular graph with girth >= 6 requires n >= {bound}, got n={n}"),
                        vec!["n", "regular", "min_girth"],
                        vec![format!(
                            "Moore bound for even girth >= 6: n >= 2*(k^2 - k + 1) = {bound} > {n}"
                        )],
                    );
                }
            } else if g >= 5 {
                let bound = 1 + k_u * k_u;
                if n_u < bound {
                    return unsat(
                        format!("{k}-regular graph with girth >= 5 requires n >= {bound}, got n={n}"),
                        vec!["n", "regular", "min_girth"],
                        vec![format!(
                            "Moore bound for girth >= 5: n >= 1 + k^2 = {bound} > {n}"
                        )],
                    );
                }
            }
        }
    }

    // 11. Maximum degree bounds.
    if let Some(d_max) = spec.max_degree {
        let d_u = d_max as u128;
        if let Some(k) = spec.regular {
            if k > d_max {
                return unsat(
                    format!("regular degree k={k} exceeds max_degree={d_max}"),
                    vec!["regular", "max_degree"],
                    vec![format!("A {k}-regular graph has maximum degree {k} > {d_max}")],
                );
            }
        }
        if let Some((m, m_src)) = implied_m {
            let bound = (n_u * d_u) / 2;
            if m > bound {
                return unsat(
                    format!("m={m} exceeds floor(n*max_degree/2)={bound}"),
                    vec!["n", m_src, "max_degree"],
                    vec![format!(
                        "Handshaking bound: m <= floor(n*d_max/2) = {bound} < {m}"
                    )],
                );
            }
        }
        if spec.exact_diameter == Some(2) || spec.max_diameter == Some(2) {
            let bound = 1 + d_u * d_u;
            if n_u > bound {
                let diam_key = if spec.exact_diameter == Some(2) {
                    "exact_diameter"
                } else {
                    "max_diameter"
                };
                return unsat(
                    format!(
                        "graph with max_degree={d_max} and diameter <= 2 has at most {bound} vertices, got n={n}"
                    ),
                    vec!["n", "max_degree", diam_key],
                    vec![format!(
                        "Moore bound for diameter <= 2: n <= 1 + d_max^2 = {bound} < {n}"
                    )],
                );
            }
        }
    }

    // 12. Vertex connectivity bounds.
    if let Some(k) = spec.min_vertex_conn {
        if n > 0 && k >= n {
            return unsat(
                format!("min_vertex_conn={k} must be strictly less than n={n}"),
                vec!["n", "min_vertex_conn"],
                vec![format!(
                    "In a simple graph on {n} vertices, vertex connectivity is at most {}",
                    n - 1
                )],
            );
        }
        if let Some(r) = spec.regular {
            if k > r {
                return unsat(
                    format!("min_vertex_conn={k} exceeds regular degree r={r}"),
                    vec!["regular", "min_vertex_conn"],
                    vec![format!(
                        "Vertex connectivity satisfies kappa <= delta = {r} < {k}"
                    )],
                );
            }
        }
        if let Some(d) = spec.max_degree {
            if k > d {
                return unsat(
                    format!("min_vertex_conn={k} exceeds max_degree={d}"),
                    vec!["max_degree", "min_vertex_conn"],
                    vec![format!(
                        "Vertex connectivity satisfies kappa <= Delta = {d} < {k}"
                    )],
                );
            }
        }
    }

    // 13. Bridgeless graphs on n >= 2 cannot be 1-regular.
    if spec.bridgeless && n >= 2 && spec.regular == Some(1) {
        return unsat(
            format!("1-regular graph on n={n} vertices cannot be bridgeless"),
            vec!["n", "regular", "bridgeless"],
            vec!["In a 1-regular graph (matching), every edge is a bridge".to_string()],
        );
    }

    // 14. Hamiltonian cycle necessary conditions (n >= 3).
    if spec.hamiltonian == Some(true) && n >= 3 {
        if let Some(r) = spec.regular {
            if r < 2 {
                return unsat(
                    format!("hamiltonian graph on n={n} vertices cannot be {r}-regular"),
                    vec!["n", "regular", "hamiltonian"],
                    vec![format!(
                        "Every vertex in a Hamiltonian cycle has degree >= 2, contradicts regular={r}"
                    )],
                );
            }
        }
        if let Some(d) = spec.max_degree {
            if d < 2 {
                return unsat(
                    format!("hamiltonian graph on n={n} vertices requires max_degree >= 2, got {d}"),
                    vec!["n", "max_degree", "hamiltonian"],
                    vec![format!(
                        "A Hamiltonian cycle visits every vertex with degree >= 2, contradicts max_degree={d}"
                    )],
                );
            }
        }
        if let Some(m) = spec.m {
            if m < n {
                return unsat(
                    format!("hamiltonian graph on n={n} vertices requires at least {n} edges, got m={m}"),
                    vec!["n", "m", "hamiltonian"],
                    vec![format!("A Hamiltonian cycle contains n = {n} edges > {m}")],
                );
            }
        }
    }

    // 15. Clique number bounds.
    if let Some(w) = spec.exact_clique {
        if w > n {
            return unsat(
                format!("exact_clique={w} exceeds n={n}"),
                vec!["n", "exact_clique"],
                vec![format!("Clique size cannot exceed vertex count n = {n} < {w}")],
            );
        }
        if w == 0 && n > 0 {
            return unsat(
                format!("non-empty graph on n={n} vertices cannot have exact_clique=0"),
                vec!["n", "exact_clique"],
                vec!["Any single vertex forms a clique of size 1, so omega >= 1".to_string()],
            );
        }
        if w > 2 && (spec.bipartite || is_triangle_free) {
            let mut conflicting = vec!["exact_clique"];
            if spec.bipartite {
                conflicting.push("bipartite");
            }
            if spec.triangle_free {
                conflicting.push("triangle_free");
            }
            if spec.min_girth.is_some_and(|g| g >= 4) {
                conflicting.push("min_girth");
            }
            return unsat(
                format!("triangle-free/bipartite graph cannot have exact_clique={w} > 2"),
                conflicting,
                vec![format!(
                    "Absence of triangles implies omega <= 2 < {w}"
                )],
            );
        }
        if let Some(c) = spec.exact_chromatic {
            if w > c {
                return unsat(
                    format!("exact_clique={w} exceeds exact_chromatic={c}"),
                    vec!["exact_clique", "exact_chromatic"],
                    vec![format!("Clique number satisfies omega <= chi ({w} > {c})")],
                );
            }
        }
        if let Some(c) = spec.max_chromatic {
            if w > c {
                return unsat(
                    format!("exact_clique={w} exceeds max_chromatic={c}"),
                    vec!["exact_clique", "max_chromatic"],
                    vec![format!("Clique number satisfies omega <= chi <= {c} < {w}")],
                );
            }
        }
    }

    // 16. Chromatic number bounds.
    if let Some(c) = spec.exact_chromatic {
        if spec.bipartite && c > 2 {
            return unsat(
                format!("bipartite graph cannot have exact_chromatic={c} > 2"),
                vec!["bipartite", "exact_chromatic"],
                vec![format!("Every bipartite graph is 2-colorable: chi <= 2 < {c}")],
            );
        }
        if let Some(d) = spec.max_degree {
            if c > d + 1 {
                return unsat(
                    format!("exact_chromatic={c} exceeds max_degree + 1 = {}", d + 1),
                    vec!["max_degree", "exact_chromatic"],
                    vec![format!(
                        "Greedy coloring bound: chi <= Delta + 1 = {} < {c}",
                        d + 1
                    )],
                );
            }
        }
        if let Some(r) = spec.regular {
            if c > r + 1 {
                return unsat(
                    format!("exact_chromatic={c} exceeds regular degree + 1 = {}", r + 1),
                    vec!["regular", "exact_chromatic"],
                    vec![format!(
                        "Greedy coloring bound: chi <= Delta + 1 = {} < {c}",
                        r + 1
                    )],
                );
            }
        }
    }

    // 17. Chromatic index bounds (Vizing's and Kőnig's theorems).
    if let Some(ci) = spec.exact_chromatic_index {
        if let Some(r) = spec.regular {
            if spec.bipartite && ci != r {
                return unsat(
                    format!("bipartite {r}-regular graph must have exact_chromatic_index={r}, got {ci}"),
                    vec!["bipartite", "regular", "exact_chromatic_index"],
                    vec![format!(
                        "Kőnig's line coloring theorem: bipartite graph has chi' = Delta = {r} != {ci}"
                    )],
                );
            }
            if n >= 1 && r >= 1 && ci != r && ci != r + 1 {
                return unsat(
                    format!("{r}-regular graph must have exact_chromatic_index in {{{r}, {}}}, got {ci}", r + 1),
                    vec!["n", "regular", "exact_chromatic_index"],
                    vec![format!(
                        "Vizing's theorem: chi' in {{Delta, Delta+1}} = {{{r}, {}}}, contradicts {ci}",
                        r + 1
                    )],
                );
            }
        }
        if let Some(d) = spec.max_degree {
            if ci > d + 1 {
                return unsat(
                    format!("exact_chromatic_index={ci} exceeds max_degree + 1 = {}", d + 1),
                    vec!["max_degree", "exact_chromatic_index"],
                    vec![format!(
                        "Vizing's theorem: chi' <= Delta + 1 = {} < {ci}",
                        d + 1
                    )],
                );
            }
        }
    }

    // 18. Spectral gap bounds.
    if let Some(gap) = spec.min_spectral_gap {
        if gap > 0.0 && spec.regular == Some(0) {
            return unsat(
                format!("0-regular graph cannot have min_spectral_gap={gap} > 0"),
                vec!["regular", "min_spectral_gap"],
                vec![format!(
                    "A 0-regular graph has zero Laplacian/adjacency eigenvalues, so spectral gap is 0 < {gap}"
                )],
            );
        }
    }

    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn is_unsat(res: Option<SearchResult>) -> bool {
        matches!(res, Some(SearchResult::Unsat { .. }))
    }

    #[test]
    fn b2_planar_bipartite_unsat() {
        let spec = Spec {
            n: 10,
            m: Some(17),
            planar: true,
            bipartite: true,
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&spec)));
    }

    #[test]
    fn b2_planar_bipartite_boundary_ok() {
        let spec = Spec {
            n: 10,
            m: Some(16),
            planar: true,
            bipartite: true,
            ..Default::default()
        };
        assert!(check_feasibility(&spec).is_none());
    }

    #[test]
    fn handshaking_parity_unsat() {
        let reg = Spec {
            n: 5,
            regular: Some(3),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&reg)));

        let seq = Spec {
            n: 4,
            degree_seq: Some(vec![2, 1, 1, 1]),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&seq)));
    }

    #[test]
    fn erdos_gallai_unsat() {
        let spec = Spec {
            n: 4,
            degree_seq: Some(vec![3, 3, 1, 1]),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&spec)));
    }

    #[test]
    fn mantel_unsat() {
        let tf = Spec {
            n: 4,
            m: Some(5),
            triangle_free: true,
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&tf)));

        let girth4 = Spec {
            n: 5,
            m: Some(7),
            min_girth: Some(4),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&girth4)));
    }

    #[test]
    fn moore_girth_unsat() {
        let g5 = Spec {
            n: 9,
            regular: Some(3),
            min_girth: Some(5),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&g5)));

        let g6 = Spec {
            n: 13,
            regular: Some(3),
            min_girth: Some(6),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&g6)));
    }

    #[test]
    fn max_degree_and_diameter_unsat() {
        let spec = Spec {
            n: 11,
            max_degree: Some(3),
            exact_diameter: Some(2),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&spec)));
    }

    #[test]
    fn valid_specs_return_none() {
        // Petersen graph spec
        let petersen = Spec {
            n: 10,
            regular: Some(3),
            min_girth: Some(5),
            ..Default::default()
        };
        assert!(check_feasibility(&petersen).is_none());

        // Heawood graph spec
        let heawood = Spec {
            n: 14,
            regular: Some(3),
            min_girth: Some(6),
            bipartite: true,
            ..Default::default()
        };
        assert!(check_feasibility(&heawood).is_none());

        // C_4
        let c4 = Spec {
            n: 4,
            m: Some(4),
            regular: Some(2),
            degree_seq: Some(vec![2, 2, 2, 2]),
            connected: true,
            bipartite: true,
            planar: true,
            ..Default::default()
        };
        assert!(check_feasibility(&c4).is_none());

        // Empty graph
        let empty = Spec {
            n: 0,
            ..Default::default()
        };
        assert!(check_feasibility(&empty).is_none());
    }

    #[test]
    fn min_vertex_conn_bounds_unsat() {
        let too_high = Spec {
            n: 4,
            min_vertex_conn: Some(4),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&too_high)));

        let cubic_4conn = Spec {
            n: 6,
            regular: Some(3),
            min_vertex_conn: Some(4),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&cubic_4conn)));

        let max_deg = Spec {
            n: 6,
            max_degree: Some(2),
            min_vertex_conn: Some(3),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&max_deg)));
    }

    #[test]
    fn bridgeless_and_hamiltonian_unsat() {
        let matching_bridgeless = Spec {
            n: 4,
            regular: Some(1),
            bridgeless: true,
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&matching_bridgeless)));

        let ham_reg1 = Spec {
            n: 4,
            regular: Some(1),
            hamiltonian: Some(true),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&ham_reg1)));

        let ham_few_edges = Spec {
            n: 5,
            m: Some(4),
            hamiltonian: Some(true),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&ham_few_edges)));
    }

    #[test]
    fn clique_and_chromatic_unsat() {
        let omega3_tf = Spec {
            n: 6,
            triangle_free: true,
            exact_clique: Some(3),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&omega3_tf)));

        let omega_gt_chi = Spec {
            n: 6,
            exact_clique: Some(4),
            exact_chromatic: Some(3),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&omega_gt_chi)));

        let omega_gt_max_chi = Spec {
            n: 6,
            exact_clique: Some(4),
            max_chromatic: Some(3),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&omega_gt_max_chi)));

        let omega_zero_nonempty = Spec {
            n: 3,
            exact_clique: Some(0),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&omega_zero_nonempty)));

        let bip_chi3 = Spec {
            n: 6,
            bipartite: true,
            exact_chromatic: Some(3),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&bip_chi3)));

        let chi_gt_delta_plus_1 = Spec {
            n: 6,
            max_degree: Some(2),
            exact_chromatic: Some(4),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&chi_gt_delta_plus_1)));
    }

    #[test]
    fn chromatic_index_and_spectral_gap_unsat() {
        let cubic_chi_prime_5 = Spec {
            n: 6,
            regular: Some(3),
            exact_chromatic_index: Some(5),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&cubic_chi_prime_5)));

        let bip_cubic_chi_prime_4 = Spec {
            n: 6,
            bipartite: true,
            regular: Some(3),
            exact_chromatic_index: Some(4),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&bip_cubic_chi_prime_4)));

        let max_deg_chi_prime = Spec {
            n: 6,
            max_degree: Some(3),
            exact_chromatic_index: Some(5),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&max_deg_chi_prime)));

        let gap_reg0 = Spec {
            n: 4,
            regular: Some(0),
            min_spectral_gap: Some(0.5),
            ..Default::default()
        };
        assert!(is_unsat(check_feasibility(&gap_reg0)));

        // Negative spectral gap should be skipped.
        let neg_gap = Spec {
            n: 4,
            regular: Some(0),
            min_spectral_gap: Some(-1.0),
            ..Default::default()
        };
        assert!(check_feasibility(&neg_gap).is_none());
    }
}
