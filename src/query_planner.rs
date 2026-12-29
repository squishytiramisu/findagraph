use crate::schema::Spec;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Seeder {
    HavelHakimi,
    RegularBipartiteCirculant,
    RegularCirculant,
    RandomBipartite,
    SpanningTreePlusRandom,
    RandomSimple,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MoveOperator {
    TwoSwitch,
    BipartiteTwoSwitch,
    FixedMEdgeSwap,
    AddRemoveEdge,
    PlanarEdgeFlip,
}

#[derive(Clone, Debug)]
pub struct ExecutionPlan {
    pub hard_manifold: Vec<String>,
    pub seeder: Seeder,
    pub moves: Vec<MoveOperator>,
    pub soft_energies: Vec<String>,
    pub lazy_verifiers: Vec<String>,
    pub bound_checks: Vec<String>,
    pub estimated_tier: u8, // 0 = immediate bound, 1 = direct build, 2 = local Δ-SA, 3 = global/lazy
}

/// Compile a declarative `Spec` into an explicit Tier 0/1/2/3 execution plan.
pub fn compile_plan(spec: &Spec) -> ExecutionPlan {
    let mut hard_manifold = vec!["simple_graph".to_string()];
    let mut moves = Vec::new();
    let mut soft_energies = Vec::new();
    let mut lazy_verifiers = Vec::new();
    let mut bound_checks = vec!["simple_edge_range".to_string()];

    // Tier 0: applicable pre-search inequality checks.
    if spec.m.is_some() || spec.regular.is_some() || spec.degree_seq.is_some() {
        bound_checks.push("handshaking_parity".to_string());
    }
    if spec.regular.is_some() {
        bound_checks.push("regularity_bounds".to_string());
    }
    if spec.degree_seq.is_some() {
        bound_checks.push("erdos_gallai".to_string());
    }
    if spec.connected {
        bound_checks.push("connectivity_min_edges".to_string());
    }
    if spec.bipartite {
        bound_checks.push("bipartite_turan_edge_bound".to_string());
    }
    if spec.planar {
        if spec.bipartite || spec.triangle_free || spec.min_girth.unwrap_or(0) >= 4 {
            bound_checks.push("euler_planar_triangle_free".to_string());
        } else {
            bound_checks.push("euler_planar".to_string());
        }
    }
    if spec.triangle_free || spec.min_girth.unwrap_or(0) >= 4 {
        bound_checks.push("mantel_edge_bound".to_string());
    }
    if spec.min_girth.unwrap_or(0) >= 3
        && (spec.regular.is_some() || spec.max_degree.is_some() || spec.m.is_some())
    {
        bound_checks.push("moore_girth_bound".to_string());
    }
    if spec.max_diameter.is_some() || spec.exact_diameter.is_some() {
        bound_checks.push("diameter_connectivity_bound".to_string());
        if spec.max_degree.is_some() || spec.regular.is_some() {
            bound_checks.push("moore_diameter_bound".to_string());
        }
    }
    if spec.max_degree.is_some()
        && (spec.regular.is_some() || spec.degree_seq.is_some() || spec.m.is_some())
    {
        bound_checks.push("max_degree_edge_bound".to_string());
    }
    if spec.min_vertex_conn.is_some() {
        bound_checks.push("vertex_connectivity_min_degree".to_string());
    }
    if spec.bridgeless {
        bound_checks.push("bridgeless_min_degree".to_string());
    }
    if spec.hamiltonian == Some(true) {
        bound_checks.push("hamiltonian_min_degree".to_string());
    }
    if spec.max_clique.is_some() || spec.exact_clique.is_some() {
        bound_checks.push("turan_clique_bound".to_string());
    }
    if spec.max_indep.is_some() {
        bound_checks.push("independence_edge_bound".to_string());
    }
    if (spec.max_chromatic.is_some() || spec.exact_chromatic.is_some())
        && (spec.max_clique.is_some() || spec.exact_clique.is_some())
    {
        bound_checks.push("chromatic_clique_bound".to_string());
    }
    if spec.exact_chromatic_index.is_some() {
        bound_checks.push("vizing_edge_coloring_bound".to_string());
    }
    if spec.max_degeneracy.is_some() {
        bound_checks.push("degeneracy_edge_bound".to_string());
    }
    if spec.max_domination.is_some() {
        bound_checks.push("domination_degree_bound".to_string());
    }

    // Tier 1 + MoveSet: select the tightest hard manifold, seeder, and closed move operators.
    let seeder = if let Some(k) = spec.regular {
        hard_manifold.push("regular".to_string());
        if spec.bipartite {
            hard_manifold.push("bipartite".to_string());
            moves.push(MoveOperator::BipartiteTwoSwitch);
            if spec.connected
                && k >= 2
                && !spec.triangle_free
                && spec.min_girth.is_none()
                && spec.max_diameter.is_none()
                && spec.exact_diameter.is_none()
                && !spec.planar
            {
                hard_manifold.push("connected".to_string());
            }
            Seeder::RegularBipartiteCirculant
        } else {
            moves.push(MoveOperator::TwoSwitch);
            Seeder::RegularCirculant
        }
    } else if spec.degree_seq.is_some() {
        hard_manifold.push("degree_sequence".to_string());
        if spec.bipartite {
            hard_manifold.push("bipartite".to_string());
            moves.push(MoveOperator::BipartiteTwoSwitch);
        } else {
            moves.push(MoveOperator::TwoSwitch);
        }
        Seeder::HavelHakimi
    } else if spec.bipartite {
        hard_manifold.push("bipartite".to_string());
        if spec.m.is_some() {
            hard_manifold.push("fixed_edge_count".to_string());
            moves.push(MoveOperator::BipartiteTwoSwitch);
            moves.push(MoveOperator::FixedMEdgeSwap);
        } else {
            moves.push(MoveOperator::BipartiteTwoSwitch);
            moves.push(MoveOperator::AddRemoveEdge);
        }
        Seeder::RandomBipartite
    } else if spec.connected {
        if spec.m.is_some() {
            hard_manifold.push("fixed_edge_count".to_string());
            moves.push(MoveOperator::FixedMEdgeSwap);
        } else {
            moves.push(MoveOperator::AddRemoveEdge);
        }
        if spec.planar {
            moves.push(MoveOperator::PlanarEdgeFlip);
        }
        Seeder::SpanningTreePlusRandom
    } else {
        if spec.m.is_some() {
            hard_manifold.push("fixed_edge_count".to_string());
            moves.push(MoveOperator::FixedMEdgeSwap);
        } else {
            moves.push(MoveOperator::AddRemoveEdge);
        }
        if spec.planar {
            moves.push(MoveOperator::PlanarEdgeFlip);
        }
        Seeder::RandomSimple
    };

    if spec.planar && !moves.contains(&MoveOperator::PlanarEdgeFlip) {
        moves.push(MoveOperator::PlanarEdgeFlip);
    }

    // Tier 2: delta-updatable soft energy penalties not already guaranteed by the hard manifold.
    if spec.connected && !hard_manifold.iter().any(|h| h == "connected") {
        soft_energies.push("connected_components".to_string());
    }
    if spec.triangle_free && !spec.bipartite {
        soft_energies.push("triangle_count".to_string());
    }
    if let Some(g) = spec.min_girth {
        if g >= 5 || (g == 4 && !spec.bipartite && !spec.triangle_free) {
            soft_energies.push(format!("short_cycles_lt_{g}"));
        }
    }
    if let Some(d) = spec.max_diameter {
        soft_energies.push(format!("pairwise_distance_gt_{d}"));
    }
    if let Some(d) = spec.exact_diameter {
        soft_energies.push(format!("pairwise_distance_exact_{d}"));
    }
    if let Some(max_d) = spec.max_degree {
        if spec.regular.is_none() && spec.degree_seq.is_none() {
            soft_energies.push(format!("max_degree_excess_{max_d}"));
        }
    }
    if let Some(k) = spec.min_vertex_conn {
        soft_energies.push(format!("vertex_conn_lt_{k}"));
    }
    if spec.bridgeless {
        soft_energies.push("bridge_count".to_string());
    }
    if let Some(k) = spec.max_clique {
        soft_energies.push(format!("clique_gt_{k}"));
    }
    if let Some(k) = spec.exact_clique {
        soft_energies.push(format!("clique_exact_{k}"));
    }
    if let Some(k) = spec.max_indep {
        soft_energies.push(format!("indep_gt_{k}"));
    }
    if let Some(k) = spec.exact_indep {
        soft_energies.push(format!("indep_exact_{k}"));
    }
    if spec.min_spectral_gap.is_some() {
        soft_energies.push("spectral_gap_deficit".to_string());
    }
    if let Some(k) = spec.max_degeneracy {
        soft_energies.push(format!("degeneracy_gt_{k}"));
    }
    if let Some(k) = spec.max_domination {
        soft_energies.push(format!("domination_gt_{k}"));
    }

    if let Some(t) = spec.max_thickness {
        soft_energies.push(format!("none: every visited graph is a union of {t} planar graphs"));
    }

    for k in &spec.no_cycles {
        soft_energies.push(format!("cycles_of_length_{k}"));
    }
    for formula in &spec.formulas {
        soft_energies.push(format!("formula {formula}"));
    }
    if let Some(cycle) = spec.rotation {
        soft_energies.push(format!("none: every visited graph has a rotation with blocks of {cycle} vertices"));
    }

    // Tier 3: lazy exact verifiers run only on near-feasible candidates or plateaus.
    if spec.planar {
        lazy_verifiers.push("planar_dmp".to_string());
    }
    if let Some(k) = spec.min_vertex_conn {
        lazy_verifiers.push(format!("k_vertex_connected_{k}"));
    }
    if spec.bridgeless {
        lazy_verifiers.push("bridgeless".to_string());
    }
    match spec.hamiltonian {
        Some(true) => lazy_verifiers.push("hamiltonian_cycle".to_string()),
        Some(false) => lazy_verifiers.push("non_hamiltonian".to_string()),
        None => {}
    }
    if let Some(k) = spec.max_clique {
        lazy_verifiers.push(format!("max_clique_{k}"));
    }
    if let Some(k) = spec.exact_clique {
        lazy_verifiers.push(format!("exact_clique_{k}"));
    }
    if let Some(k) = spec.max_indep {
        lazy_verifiers.push(format!("max_indep_{k}"));
    }
    if let Some(k) = spec.exact_indep {
        lazy_verifiers.push(format!("exact_indep_{k}"));
    }
    if let Some(k) = spec.max_chromatic {
        lazy_verifiers.push(format!("max_chromatic_{k}"));
    }
    if let Some(k) = spec.exact_chromatic {
        lazy_verifiers.push(format!("exact_chromatic_{k}"));
    }
    if let Some(k) = spec.exact_chromatic_index {
        lazy_verifiers.push(format!("exact_chromatic_index_{k}"));
    }
    if spec.min_spectral_gap.is_some() {
        lazy_verifiers.push("min_spectral_gap".to_string());
    }
    if let Some(k) = spec.max_degeneracy {
        lazy_verifiers.push(format!("max_degeneracy_{k}"));
    }
    if let Some(k) = spec.max_domination {
        lazy_verifiers.push(format!("max_domination_{k}"));
    }

    let estimated_tier = if !lazy_verifiers.is_empty() {
        3
    } else if !soft_energies.is_empty() {
        2
    } else {
        1
    };

    ExecutionPlan {
        hard_manifold,
        seeder,
        moves,
        soft_energies,
        lazy_verifiers,
        bound_checks,
        estimated_tier,
    }
}

/// Format an `ExecutionPlan` as a concise, human-readable multi-line explanation.
pub fn explain_plan(plan: &ExecutionPlan) -> String {
    let format_list = |items: &[String]| -> String {
        if items.is_empty() {
            "none".to_string()
        } else {
            items.join(", ")
        }
    };
    let moves = if plan.moves.is_empty() {
        "none".to_string()
    } else {
        plan.moves
            .iter()
            .map(|m| format!("{m:?}"))
            .collect::<Vec<_>>()
            .join(", ")
    };

    [
        format!("Estimated Tier: {}", plan.estimated_tier),
        format!("Bound Checks:   {}", format_list(&plan.bound_checks)),
        format!("Hard Manifold:  {}", format_list(&plan.hard_manifold)),
        format!("Seeder:         {:?}", plan.seeder),
        format!("Moves:          {moves}"),
        format!("Soft Energies:  {}", format_list(&plan.soft_energies)),
        format!("Lazy Verifiers: {}", format_list(&plan.lazy_verifiers)),
    ]
    .join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn b1_regular_bipartite_is_tier_1_direct_build() {
        let spec = Spec {
            n: 12,
            regular: Some(3),
            connected: true,
            bipartite: true,
            ..Default::default()
        };
        let plan = compile_plan(&spec);
        assert_eq!(plan.seeder, Seeder::RegularBipartiteCirculant);
        assert_eq!(plan.estimated_tier, 1);
        assert!(plan.moves.contains(&MoveOperator::BipartiteTwoSwitch));
        assert!(plan.soft_energies.is_empty());
        assert!(plan.lazy_verifiers.is_empty());
    }

    #[test]
    fn b3_regular_girth_5_uses_circulant_and_two_switch() {
        let spec = Spec {
            n: 14,
            regular: Some(3),
            connected: true,
            triangle_free: true,
            min_girth: Some(5),
            ..Default::default()
        };
        let plan = compile_plan(&spec);
        assert_eq!(plan.seeder, Seeder::RegularCirculant);
        assert!(plan.moves.contains(&MoveOperator::TwoSwitch));
        assert_eq!(plan.estimated_tier, 2);
        assert!(plan.soft_energies.iter().any(|e| e == "triangle_count"));
        assert!(plan.soft_energies.iter().any(|e| e == "short_cycles_lt_5"));
        assert!(plan.bound_checks.iter().any(|b| b == "moore_girth_bound"));
    }

    #[test]
    fn b4_exact_diameter_uses_pairwise_distance_energy_and_add_remove() {
        let spec = Spec {
            n: 12,
            connected: true,
            triangle_free: true,
            exact_diameter: Some(2),
            max_degree: Some(4),
            ..Default::default()
        };
        let plan = compile_plan(&spec);
        assert_eq!(plan.seeder, Seeder::SpanningTreePlusRandom);
        assert!(plan.moves.contains(&MoveOperator::AddRemoveEdge));
        assert!(plan
            .soft_energies
            .iter()
            .any(|e| e.contains("pairwise_distance")));
        assert!(plan
            .soft_energies
            .iter()
            .any(|e| e.contains("max_degree_excess")));
        assert_eq!(plan.estimated_tier, 2);
    }

    #[test]
    fn planar_spec_registers_planar_dmp_lazy_verifier() {
        let spec = Spec {
            n: 10,
            connected: true,
            planar: true,
            bipartite: true,
            m: Some(16),
            ..Default::default()
        };
        let plan = compile_plan(&spec);
        assert!(plan.lazy_verifiers.iter().any(|v| v == "planar_dmp"));
        assert_eq!(plan.estimated_tier, 3);
        assert!(plan
            .bound_checks
            .iter()
            .any(|b| b == "euler_planar_triangle_free"));
    }

    #[test]
    fn explain_plan_formats_readable_multiline_output() {
        let spec = Spec {
            n: 14,
            regular: Some(3),
            connected: true,
            triangle_free: true,
            min_girth: Some(5),
            ..Default::default()
        };
        let plan = compile_plan(&spec);
        let text = explain_plan(&plan);
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), 7);
        assert!(text.contains("Estimated Tier: 2"));
        assert!(text.contains("Seeder:         RegularCirculant"));
        assert!(text.contains("Moves:          TwoSwitch"));
        assert!(text.contains("Lazy Verifiers: none"));
    }

    #[test]
    fn planar_bipartite_selects_both_manifold_moves() {
        let spec = Spec {
            n: 10,
            planar: true,
            bipartite: true,
            connected: true,
            ..Default::default()
        };
        let plan = compile_plan(&spec);
        assert!(plan.moves.contains(&MoveOperator::BipartiteTwoSwitch));
        assert!(plan.moves.contains(&MoveOperator::PlanarEdgeFlip));
    }

    #[test]
    fn extended_spec_fields_are_planned() {
        let spec = Spec {
            n: 12,
            regular: Some(3),
            connected: true,
            planar: true,
            min_vertex_conn: Some(3),
            bridgeless: true,
            hamiltonian: Some(false),
            max_clique: Some(2),
            exact_clique: Some(2),
            max_indep: Some(4),
            exact_indep: Some(4),
            max_chromatic: Some(4),
            exact_chromatic: Some(3),
            exact_chromatic_index: Some(4),
            min_spectral_gap: Some(1.0),
            max_degeneracy: Some(3),
            max_domination: Some(3),
            ..Default::default()
        };
        let plan = compile_plan(&spec);
        assert_eq!(plan.estimated_tier, 3);
        assert!(plan.moves.contains(&MoveOperator::PlanarEdgeFlip));

        for expected_bound in [
            "vertex_connectivity_min_degree",
            "bridgeless_min_degree",
            "turan_clique_bound",
            "independence_edge_bound",
            "chromatic_clique_bound",
            "vizing_edge_coloring_bound",
            "degeneracy_edge_bound",
            "domination_degree_bound",
        ] {
            assert!(
                plan.bound_checks.iter().any(|b| b == expected_bound),
                "missing bound check: {expected_bound}"
            );
        }

        for expected_soft in [
            "vertex_conn_lt_3",
            "bridge_count",
            "clique_gt_2",
            "clique_exact_2",
            "indep_gt_4",
            "indep_exact_4",
            "spectral_gap_deficit",
            "degeneracy_gt_3",
            "domination_gt_3",
        ] {
            assert!(
                plan.soft_energies.iter().any(|e| e == expected_soft),
                "missing soft energy: {expected_soft}"
            );
        }

        for expected_verifier in [
            "planar_dmp",
            "k_vertex_connected_3",
            "bridgeless",
            "non_hamiltonian",
            "max_clique_2",
            "exact_clique_2",
            "max_indep_4",
            "exact_indep_4",
            "max_chromatic_4",
            "exact_chromatic_3",
            "exact_chromatic_index_4",
            "min_spectral_gap",
            "max_degeneracy_3",
            "max_domination_3",
        ] {
            assert!(
                plan.lazy_verifiers.iter().any(|v| v == expected_verifier),
                "missing lazy verifier: {expected_verifier}"
            );
        }

        let ham_true = Spec {
            n: 6,
            hamiltonian: Some(true),
            ..Default::default()
        };
        let ham_plan = compile_plan(&ham_true);
        assert!(ham_plan
            .bound_checks
            .iter()
            .any(|b| b == "hamiltonian_min_degree"));
        assert!(ham_plan
            .lazy_verifiers
            .iter()
            .any(|v| v == "hamiltonian_cycle"));
    }
}
