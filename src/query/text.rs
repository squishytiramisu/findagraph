use std::fmt::Write as _;

use crate::graph::bits::Bits;
use crate::query::formula::parse_formula;
use crate::query::spec::{SearchResult, Spec};

/// Parse a declarative graph specification query into a [`Spec`].
///
/// Tokens are case-insensitive and separated by whitespace and/or commas.
/// `n=<usize>` is required. A token without a meaning of its own may be a formula over registered
/// properties, written without spaces and commas, such as `num_triangles>=4` or `!is_perfect_small`.
pub fn parse_spec(input: &str) -> Result<Spec, String> {
    let mut spec = Spec::default();
    let mut has_n = false;

    for raw in tokenize(input) {
        let token = raw.to_ascii_lowercase();

        if let Some(val) = token.strip_prefix("n=") {
            spec.n = parse_usize(val, "n")?;
            has_n = true;
        } else if let Some(val) = token.strip_prefix("m=") {
            spec.m = Some(parse_usize(val, "m")?);
        } else if let Some(val) = token.strip_prefix("regular=") {
            spec.regular = Some(parse_usize(val, "regular")?);
        } else if let Some(val) = token.strip_prefix("k=") {
            spec.regular = Some(parse_usize(val, "k")?);
        } else if token == "cubic" {
            spec.regular = Some(3);
        } else if token == "quartic" {
            spec.regular = Some(4);
        } else if let Some(val) = token
            .strip_prefix("degrees=")
            .or_else(|| token.strip_prefix("deg="))
        {
            spec.degree_seq = Some(parse_degree_seq(val)?);
        } else if token == "connected" {
            spec.connected = true;
        } else if token == "bridgeless" {
            spec.bridgeless = true;
        } else if token == "2-connected" {
            spec.min_vertex_conn = Some(2);
        } else if token == "3-connected" {
            spec.min_vertex_conn = Some(3);
        } else if let Some(val) = token
            .strip_prefix("k_connected=")
            .or_else(|| token.strip_prefix("conn>="))
            .or_else(|| token.strip_prefix("min_vertex_conn="))
        {
            spec.min_vertex_conn = Some(parse_usize(val, "min_vertex_conn")?);
        } else if token == "hamiltonian" {
            spec.hamiltonian = Some(true);
        } else if token == "non-hamiltonian" || token == "non_hamiltonian" {
            spec.hamiltonian = Some(false);
        } else if token == "bipartite" {
            spec.bipartite = true;
        } else if token == "planar" {
            spec.planar = true;
        } else if let Some(val) = token
            .strip_prefix("thickness<=")
            .or_else(|| token.strip_prefix("max_thickness="))
        {
            spec.max_thickness = Some(parse_usize(val, "thickness")?);
        } else if let Some(val) = token.strip_prefix("no_cycles=") {
            spec.no_cycles = val.split('+').map(|k| parse_usize(k, "no_cycles")).collect::<Result<_, _>>()?;
        } else if let Some(val) = token.strip_prefix("rotation=") {
            spec.rotation = Some(parse_usize(val, "rotation")?);
        } else if token == "triangle_free" || token == "triangle-free" || token == "c3-free" {
            spec.triangle_free = true;
        } else if let Some(val) = token
            .strip_prefix("girth>=")
            .or_else(|| token.strip_prefix("min_girth="))
        {
            spec.min_girth = Some(parse_usize(val, "girth")?);
        } else if let Some(val) = token
            .strip_prefix("diameter<=")
            .or_else(|| token.strip_prefix("diam<="))
            .or_else(|| token.strip_prefix("max_diameter="))
        {
            spec.max_diameter = Some(parse_usize(val, "max_diameter")?);
        } else if let Some(val) = token
            .strip_prefix("diameter=")
            .or_else(|| token.strip_prefix("diam="))
            .or_else(|| token.strip_prefix("exact_diameter="))
        {
            spec.exact_diameter = Some(parse_usize(val, "exact_diameter")?);
        } else if let Some(val) = token
            .strip_prefix("min_degree=")
            .or_else(|| token.strip_prefix("min_deg="))
        {
            spec.min_degree = Some(parse_usize(val, "min_degree")?);
        } else if let Some(val) = token
            .strip_prefix("max_degree=")
            .or_else(|| token.strip_prefix("delta<="))
            .or_else(|| token.strip_prefix("max_deg="))
        {
            spec.max_degree = Some(parse_usize(val, "max_degree")?);
        } else if let Some(val) = token
            .strip_prefix("omega<=")
            .or_else(|| token.strip_prefix("max_clique="))
        {
            spec.max_clique = Some(parse_usize(val, "max_clique")?);
        } else if let Some(val) = token
            .strip_prefix("omega=")
            .or_else(|| token.strip_prefix("exact_clique="))
        {
            spec.exact_clique = Some(parse_usize(val, "exact_clique")?);
        } else if let Some(val) = token
            .strip_prefix("alpha<=")
            .or_else(|| token.strip_prefix("max_indep="))
        {
            spec.max_indep = Some(parse_usize(val, "max_indep")?);
        } else if let Some(val) = token
            .strip_prefix("alpha=")
            .or_else(|| token.strip_prefix("exact_indep="))
        {
            spec.exact_indep = Some(parse_usize(val, "exact_indep")?);
        } else if let Some(val) = token
            .strip_prefix("chi<=")
            .or_else(|| token.strip_prefix("max_chromatic="))
        {
            spec.max_chromatic = Some(parse_usize(val, "max_chromatic")?);
        } else if let Some(val) = token
            .strip_prefix("chi=")
            .or_else(|| token.strip_prefix("exact_chromatic="))
        {
            spec.exact_chromatic = Some(parse_usize(val, "exact_chromatic")?);
        } else if let Some(val) = token
            .strip_prefix("chi'=")
            .or_else(|| token.strip_prefix("chromatic_index="))
            .or_else(|| token.strip_prefix("chi_prime="))
        {
            spec.exact_chromatic_index = Some(parse_usize(val, "chromatic_index")?);
        } else if let Some(val) = token
            .strip_prefix("spectral_gap>=")
            .or_else(|| token.strip_prefix("gap>="))
            .or_else(|| token.strip_prefix("min_spectral_gap="))
        {
            spec.min_spectral_gap = Some(parse_f64(val, "min_spectral_gap")?);
        } else if let Some(val) = token
            .strip_prefix("degeneracy<=")
            .or_else(|| token.strip_prefix("max_degeneracy="))
        {
            spec.max_degeneracy = Some(parse_usize(val, "max_degeneracy")?);
        } else if let Some(val) = token
            .strip_prefix("domination<=")
            .or_else(|| token.strip_prefix("max_domination="))
        {
            spec.max_domination = Some(parse_usize(val, "max_domination")?);
        } else if is_formula(raw) {
            spec.formulas.push(raw.to_string());
        } else {
            return Err(format!("unknown token: '{raw}'"));
        }
    }

    if !has_n {
        return Err("missing required token 'n=<usize>'".to_string());
    }

    Ok(spec)
}

/// Whether a token is a formula that says something about the graph.
fn is_formula(token: &str) -> bool {
    let mut names = 0;
    if let Ok(formula) = parse_formula(token) {
        formula.visit_properties(&mut |_| names += 1);
    }
    names > 0
}

/// Format a [`SearchResult`] into a human-readable multi-line summary.
pub fn format_result<B: Bits>(result: &SearchResult<B>) -> String {
    let mut out = String::new();

    match result {
        SearchResult::Found {
            graph,
            certificates,
        } => {
            writeln!(out, "Status: Found").unwrap();
            writeln!(
                out,
                "Graph: n={}, m={}, degrees={:?}",
                graph.n(),
                graph.m(),
                graph.degrees()
            )
            .unwrap();
            let edges = graph.edge_list();
            if edges.is_empty() {
                writeln!(out, "Edges: none").unwrap();
            } else {
                let edge_str: Vec<String> =
                    edges.into_iter().map(|(u, v)| format!("({u}, {v})")).collect();
                writeln!(out, "Edges: {}", edge_str.join(", ")).unwrap();
            }
            if !certificates.is_empty() {
                writeln!(out, "Certificates:").unwrap();
                for cert in certificates {
                    let status = if cert.satisfied { "PASS" } else { "FAIL" };
                    writeln!(out, "  - [{status}] {}: {}", cert.property, cert.evidence).unwrap();
                }
            }
        }
        SearchResult::Unsat {
            reason,
            conflicting,
            derivation,
        } => {
            writeln!(out, "Status: Unsat").unwrap();
            writeln!(out, "Reason: {reason}").unwrap();
            if !conflicting.is_empty() {
                writeln!(out, "Conflicting: {}", conflicting.join(", ")).unwrap();
            }
            if !derivation.is_empty() {
                writeln!(out, "Derivation:").unwrap();
                for step in derivation {
                    writeln!(out, "  - {step}").unwrap();
                }
            }
        }
        SearchResult::BudgetExhausted {
            iterations,
            best_graph,
            best_energy,
            violated,
        } => {
            writeln!(out, "Status: BudgetExhausted").unwrap();
            writeln!(out, "Iterations: {iterations}").unwrap();
            writeln!(out, "Best energy: {best_energy:.4}").unwrap();
            if let Some(g) = best_graph {
                writeln!(out, "Best graph: n={}, m={}", g.n(), g.m()).unwrap();
            }
            if !violated.is_empty() {
                writeln!(out, "Violated: {}", violated.join(", ")).unwrap();
            }
        }
    }

    out.trim_end().to_string()
}

pub fn tokenize(input: &str) -> Vec<&str> {
    let mut tokens = Vec::new();
    for chunk in input.split_whitespace() {
        let mut rest = chunk.trim_matches(',');
        while !rest.is_empty() {
            let lower = rest.to_ascii_lowercase();
            if lower.starts_with("degrees=") || lower.starts_with("deg=") {
                tokens.push(rest);
                break;
            }
            match rest.find(',') {
                Some(idx) => {
                    let head = rest[..idx].trim_matches(',');
                    if !head.is_empty() {
                        tokens.push(head);
                    }
                    rest = rest[idx + 1..].trim_matches(',');
                }
                None => {
                    tokens.push(rest);
                    break;
                }
            }
        }
    }
    tokens
}

fn parse_usize(val: &str, name: &str) -> Result<usize, String> {
    val.parse::<usize>()
        .map_err(|_| format!("invalid integer for '{name}': '{val}'"))
}

fn parse_f64(val: &str, name: &str) -> Result<f64, String> {
    let parsed = val
        .parse::<f64>()
        .map_err(|_| format!("invalid float for '{name}': '{val}'"))?;
    if !parsed.is_finite() {
        return Err(format!("non-finite float for '{name}': '{val}'"));
    }
    Ok(parsed)
}

fn parse_degree_seq(val: &str) -> Result<Vec<usize>, String> {
    if val.is_empty() {
        return Err("empty degree sequence in 'degrees='".to_string());
    }
    val.split(',')
        .map(|part| parse_usize(part, "degrees"))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::BitGraph;
use crate::query::spec::Certificate;

    #[test]
    fn parse_b1_petersen_spec() {
        let spec = parse_spec("n=10, regular=3, girth>=5, connected").unwrap();
        assert_eq!(spec.n, 10);
        assert_eq!(spec.regular, Some(3));
        assert_eq!(spec.min_girth, Some(5));
        assert!(spec.connected);
        assert!(!spec.bipartite);
        assert!(!spec.planar);
        assert!(!spec.triangle_free);
    }

    #[test]
    fn parse_b2_moore_or_cage_spec() {
        let spec = parse_spec("n=10 k=3 diameter=2 triangle-free").unwrap();
        assert_eq!(spec.n, 10);
        assert_eq!(spec.regular, Some(3));
        assert_eq!(spec.exact_diameter, Some(2));
        assert!(spec.triangle_free);
    }

    #[test]
    fn parse_b3_planar_bipartite_spec() {
        let spec = parse_spec("N=12, M=18, QUARTIC, PLANAR, BIPARTITE, DIAM<=3").unwrap();
        assert_eq!(spec.n, 12);
        assert_eq!(spec.m, Some(18));
        assert_eq!(spec.regular, Some(4));
        assert!(spec.planar);
        assert!(spec.bipartite);
        assert_eq!(spec.max_diameter, Some(3));
    }

    #[test]
    fn parse_b4_aliases_and_max_degree() {
        let spec =
            parse_spec("n=8 c3-free min_girth=4 max_diameter=3 delta<=3 exact_diameter=2").unwrap();
        assert_eq!(spec.n, 8);
        assert!(spec.triangle_free);
        assert_eq!(spec.min_girth, Some(4));
        assert_eq!(spec.max_diameter, Some(3));
        assert_eq!(spec.max_degree, Some(3));
        assert_eq!(spec.exact_diameter, Some(2));
    }

    #[test]
    fn parse_degree_sequence() {
        let spec = parse_spec("n=4, degrees=2,2,2,2, connected").unwrap();
        assert_eq!(spec.n, 4);
        assert_eq!(spec.degree_seq, Some(vec![2, 2, 2, 2]));
        assert!(spec.connected);

        let spec_no_space = parse_spec("n=4,deg=3,3,2,2").unwrap();
        assert_eq!(spec_no_space.n, 4);
        assert_eq!(spec_no_space.degree_seq, Some(vec![3, 3, 2, 2]));
    }

    #[test]
    fn parse_cubic_alias() {
        let spec = parse_spec("n=6 cubic connected").unwrap();
        assert_eq!(spec.n, 6);
        assert_eq!(spec.regular, Some(3));
        assert!(spec.connected);
    }

    #[test]
    fn error_on_missing_n() {
        let err = parse_spec("regular=3 connected").unwrap_err();
        assert!(err.contains("missing required token 'n=<usize>'"), "{err}");
    }

    #[test]
    fn other_tokens_are_formulas_over_properties() {
        let spec = parse_spec("n=8, num_noncritical_edges==0, !is_bipartite, num_triangles(line(G))>3").unwrap();
        assert_eq!(spec.formulas, ["num_noncritical_edges==0", "!is_bipartite", "num_triangles(line(G))>3"]);
        assert!(parse_spec("n=8 1<2").is_err() && parse_spec("n=8 num_colours>2").is_err());
    }

    #[test]
    fn error_on_unknown_token() {
        let err = parse_spec("n=6 chromatic=3").unwrap_err();
        assert!(err.contains("unknown token: 'chromatic=3'"), "{err}");
    }

    #[test]
    fn error_on_invalid_integers() {
        assert!(parse_spec("n=abc").is_err());
        assert!(parse_spec("n=4 degrees=2,x,2").is_err());
        assert!(parse_spec("n=4 degrees=").is_err());
        assert!(parse_spec("n=4 girth>=-1").is_err());
    }

    #[test]
    fn format_found_unsat_and_budget_exhausted() {
        let mut g = BitGraph::empty(3);
        g.add_edge(0, 1);
        g.add_edge(1, 2);
        let found = SearchResult::Found {
            graph: g.clone(),
            certificates: vec![Certificate {
                property: "connected".to_string(),
                satisfied: true,
                evidence: "single BFS component of size 3".to_string(),
            }],
        };
        let found_text = format_result(&found);
        assert!(found_text.contains("Status: Found"));
        assert!(found_text.contains("Graph: n=3, m=2, degrees=[1, 2, 1]"));
        assert!(found_text.contains("Edges: (0, 1), (1, 2)"));
        assert!(found_text.contains("[PASS] connected: single BFS component of size 3"));

        let unsat: SearchResult = SearchResult::Unsat {
            reason: "handshaking lemma".to_string(),
            conflicting: vec!["n=5".to_string(), "regular=3".to_string()],
            derivation: vec!["n*k = 15 is odd".to_string()],
        };
        let unsat_text = format_result(&unsat);
        assert!(unsat_text.contains("Status: Unsat"));
        assert!(unsat_text.contains("Reason: handshaking lemma"));
        assert!(unsat_text.contains("Conflicting: n=5, regular=3"));
        assert!(unsat_text.contains("  - n*k = 15 is odd"));

        let exhausted = SearchResult::BudgetExhausted {
            iterations: 1000,
            best_graph: Some(g),
            best_energy: 1.5,
            violated: vec!["triangle_free".to_string()],
        };
        let exhausted_text = format_result(&exhausted);
        assert!(exhausted_text.contains("Status: BudgetExhausted"));
        assert!(exhausted_text.contains("Iterations: 1000"));
        assert!(exhausted_text.contains("Best energy: 1.5000"));
        assert!(exhausted_text.contains("Best graph: n=3, m=2"));
        assert!(exhausted_text.contains("Violated: triangle_free"));
    }

    #[test]
    fn parses_queries() {
        let s1 = parse_spec("n=13 omega<=2 alpha<=4 connected").unwrap();
        assert_eq!(s1.n, 13);
        assert_eq!(s1.max_clique, Some(2));
        assert_eq!(s1.max_indep, Some(4));
        assert!(s1.connected);

        let s2 = parse_spec("n=10 cubic bridgeless chi'=4").unwrap();
        assert_eq!(s2.n, 10);
        assert_eq!(s2.regular, Some(3));
        assert!(s2.bridgeless);
        assert_eq!(s2.exact_chromatic_index, Some(4));

        let s3 = parse_spec("n=12 cubic connected gap>=1.2").unwrap();
        assert_eq!(s3.n, 12);
        assert_eq!(s3.regular, Some(3));
        assert!(s3.connected);
        assert_eq!(s3.min_spectral_gap, Some(1.2));

        let s4 = parse_spec("n=46 cubic 3-connected planar non-hamiltonian").unwrap();
        assert_eq!(s4.n, 46);
        assert_eq!(s4.regular, Some(3));
        assert_eq!(s4.min_vertex_conn, Some(3));
        assert!(s4.planar);
        assert_eq!(s4.hamiltonian, Some(false));

        let s5 = parse_spec("n=11 omega=2 chi=4").unwrap();
        assert_eq!(s5.n, 11);
        assert_eq!(s5.exact_clique, Some(2));
        assert_eq!(s5.exact_chromatic, Some(4));

        let s6 = parse_spec("n=10 degeneracy<=2 domination<=3").unwrap();
        assert_eq!(s6.n, 10);
        assert_eq!(s6.max_degeneracy, Some(2));
        assert_eq!(s6.max_domination, Some(3));
    }

    #[test]
    fn parse_new_aliases_and_case_insensitivity() {
        let s = parse_spec(
            "n=8 2-CONNECTED HAMILTONIAN MAX_CLIQUE=3 MAX_INDEP=4 CHI<=3 SPECTRAL_GAP>=0.5 MAX_DEGENERACY=2 MAX_DOMINATION=3",
        )
        .unwrap();
        assert_eq!(s.min_vertex_conn, Some(2));
        assert_eq!(s.hamiltonian, Some(true));
        assert_eq!(s.max_clique, Some(3));
        assert_eq!(s.max_indep, Some(4));
        assert_eq!(s.max_chromatic, Some(3));
        assert_eq!(s.min_spectral_gap, Some(0.5));
        assert_eq!(s.max_degeneracy, Some(2));
        assert_eq!(s.max_domination, Some(3));

        let s2 = parse_spec(
            "n=8 k_connected=3 non_hamiltonian exact_clique=2 exact_indep=3 exact_chromatic=4 chromatic_index=4 min_spectral_gap=1.0",
        )
        .unwrap();
        assert_eq!(s2.min_vertex_conn, Some(3));
        assert_eq!(s2.hamiltonian, Some(false));
        assert_eq!(s2.exact_clique, Some(2));
        assert_eq!(s2.exact_indep, Some(3));
        assert_eq!(s2.exact_chromatic, Some(4));
        assert_eq!(s2.exact_chromatic_index, Some(4));
        assert_eq!(s2.min_spectral_gap, Some(1.0));

        let s3 = parse_spec("n=8 conn>=2 chi_prime=3").unwrap();
        assert_eq!(s3.min_vertex_conn, Some(2));
        assert_eq!(s3.exact_chromatic_index, Some(3));

        assert!(parse_spec("n=8 gap>=nan").is_err());
        assert!(parse_spec("n=8 gap>=inf").is_err());
        assert!(parse_spec("n=8 gap>=abc").is_err());
    }
}
