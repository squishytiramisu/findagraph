//! What each registered property is called and means, for the web page and other front ends.

/// Display text for one property.
#[derive(Clone, Copy)]
pub struct PropertyInfo {
    pub name: &'static str,
    pub label: &'static str,
    /// Heading that the property is listed under.
    pub group: &'static str,
    pub description: &'static str,
}

const fn info(
    name: &'static str,
    label: &'static str,
    group: &'static str,
    description: &'static str,
) -> PropertyInfo {
    PropertyInfo { name, label, group, description }
}

/// One entry per registered property, in display order.
pub fn property_info() -> impl Iterator<Item = PropertyInfo> {
    let compositional = crate::cat::parameters().filter(|p| p.kind == crate::cat::structure::Kind::Simple);
    let compositional = compositional
        .zip(crate::cat::simple_names())
        .map(|(p, name)| info(name, p.label, p.group, p.description));
    PROPERTY_INFO
        .iter()
        .copied()
        .chain(compositional)
        .map(|info| PropertyInfo { group: heading(info.group), ..info })
}

/// Modules name their groups on their own. Those that mean the same share one heading.
fn heading(group: &'static str) -> &'static str {
    match group {
        "Connectivity" => "Connectivity & Cuts",
        "Distance" => "Distances",
        "Forcing and Games" => "Forcing & Games",
        "Planarity" => "Planarity & Topology",
        "Special" | "Classes & Modules" => "Graph Classes",
        "Structure" => "Clustering & Mixing",
        "Symmetry & Subgraphs" => "Subgraphs",
        other => other,
    }
}

/// A formula to start from.
pub struct Preset {
    pub label: &'static str,
    pub formula: &'static str,
    pub description: &'static str,
}

const fn preset(label: &'static str, formula: &'static str, description: &'static str) -> Preset {
    Preset { label, formula, description }
}

pub const FORMULA_PRESETS: &[Preset] = &[
    preset("Girth ≥ 5 & Spectral Gap > 1.5", "girth >= 5 && spectral_gap > 1.5", "High-girth graphs with strong spectral expansion (e.g. Petersen: girth=5, gap=2)."),
    preset("Triangle-Free, χ ≥ 4", "chromatic_number >= 4 && is_triangle_free", "Triangle-free graphs with high chromatic number (Mycielski / Grötzsch family)."),
    preset("Compact Wiener & Diameter 2", "wiener_index <= 75 && diameter == 2", "Small total pairwise distance with diameter exactly 2 (Petersen has W=75, diam=2)."),
    preset("High Graph Energy", "graph_energy > 2 * size / order * 2", "Graph energy strictly exceeding twice the average degree."),
    preset("Bridgeless Non-Bipartite Cubic", "is_cubic && !is_bipartite && is_bridgeless", "Candidate family for snarks and non-3-edge-colorable cubic graphs."),
    preset("Snark Search", "is_snark || (is_cubic && is_bridgeless && chromatic_index == 4)", "Bridgeless cubic graphs with chromatic index 4 (Vizing Class 2)."),
    preset("χ > ω & Triangle-Free", "chromatic_number > clique_number && is_triangle_free", "Imperfect triangle-free graphs whose chromatic number exceeds clique number."),
    preset("Algebraic Expander (Regular)", "algebraic_connectivity >= 2 && diameter <= 2 && is_regular", "Regular graphs with Fiedler value ≥ 2 and diameter at most 2."),
    preset("Mantel Triangle-Free Check", "is_connected && num_triangles == 0 && size <= floor(order * order / 4)", "Connected triangle-free graphs verified against Mantel bound floor(n²/4)."),
    preset("Zagreb Sum ≥ 50 & ρ ≥ 3", "first_zagreb_index + second_zagreb_index >= 50 && spectral_radius >= 3", "Chemical/spectral threshold combining M₁, M₂, and adjacency spectral radius."),
    preset("Non-Bipartite with α ≥ n/2", "independence_number >= order / 2 && !is_bipartite", "Non-bipartite graphs still containing an independent set of size at least n/2."),
    preset("Planar Bridgeless, Girth ≥ 4", "is_planar && num_bridges == 0 && girth >= 4", "Triangle-free 2-edge-connected planar graphs (e.g. even cycles, cubes)."),
    preset("Bipartite with Perfect Matching", "max_matching_size * 2 == order && is_bipartite", "Balanced bipartite graphs admitting a perfect matching (Hall-feasible)."),
    preset("Nordhaus–Gaddum Bounds", "nordhaus_gaddum_sum >= 2 * sqrt(order) && nordhaus_gaddum_prod >= order", "Verifies χ(G)+χ(Ḡ) ≥ 2√n and χ(G)·χ(Ḡ) ≥ n."),
    preset("Strongly Regular (≤ 3 Eigenvalues)", "is_strongly_regular && spectral_gap >= 1.5 && num_distinct_eigenvalues <= 3", "Strongly regular graphs with strong gap and at most 3 distinct eigenvalues."),
    preset("Hamiltonian Girth ≥ 5", "is_hamiltonian && !is_complete && num_c4 == 0 && girth >= 5", "Non-complete Hamiltonian graphs without triangles or 4-cycles."),
    preset("Treewidth 3", "treewidth == 3 && is_connected", "Connected graphs that are close to trees, with bags of 4 vertices."),
    preset("Uniquely 3-Colorable", "num_colorings(3) == 6", "Only one proper coloring with 3 colors, up to renaming the colors."),
    preset("Maps to C₅", "homs_to(C5) > 0 && !is_bipartite", "Not bipartite, but every edge can be sent to an edge of the 5-cycle."),
    preset("Planar Square", "is_planar(square(G)) && is_connected", "Joining vertices at distance 2 as well still leaves a planar graph."),
];

/// The properties of the `props_*` modules.
const PROPERTY_INFO: &[PropertyInfo] = &[
    info("order", "Order", "Size & Density", "Number of vertices |V|."),
    info("size", "Size", "Size & Density", "Number of undirected edges |E|."),
    info("density", "Density", "Size & Density", "Edge density 2|E| / (|V|(|V|-1))."),
    info("is_empty", "Empty", "Size & Density", "Contains no edges (|E| = 0)."),
    info("is_complete", "Complete", "Size & Density", "Every distinct pair of vertices is adjacent (Kₙ)."),
    info("min_degree", "Min Degree", "Degrees", "Minimum vertex degree δ(G)."),
    info("max_degree", "Max Degree", "Degrees", "Maximum vertex degree Δ(G)."),
    info("degree_span", "Degree Span", "Degrees", "Difference Δ(G) − δ(G)."),
    info("degree_sum", "Degree Sum", "Degrees", "Sum of all vertex degrees (2|E|)."),
    info("degree_variance", "Degree Variance", "Degrees", "Population variance of the degree sequence."),
    info("num_leaves", "Leaves", "Degrees", "Number of vertices of degree 1."),
    info("num_isolated", "Isolated Vertices", "Degrees", "Number of vertices of degree 0."),
    info("num_universal", "Universal Vertices", "Degrees", "Number of vertices adjacent to all other vertices."),
    info("degeneracy", "Degeneracy", "Degrees", "Maximum minimum degree over all non-empty subgraphs (k-core)."),
    info("average_degree", "Average Degree", "Degrees", "Mean vertex degree 2m/n."),
    info("h_index", "h-index", "Degrees", "Largest h such that h vertices have degree at least h."),
    info("coloring_number", "Coloring Number", "Degrees", "Degeneracy + 1, the bound on χ from greedy coloring."),
    info("neighborhood_diversity", "Neighborhood Diversity", "Degrees", "Number of classes of twin vertices, which have the same neighbors apart from each other."),
    info("is_regular", "Regular", "Degrees", "All vertices have the same degree."),
    info("is_cubic", "Cubic", "Degrees", "Non-empty 3-regular graph."),
    info("is_quartic", "Quartic", "Degrees", "Non-empty 4-regular graph."),
    info("num_bridges", "Bridges", "Connectivity", "Number of cut-edges whose removal increases components."),
    info("num_articulation_points", "Articulation Points", "Connectivity", "Number of cut-vertices whose removal increases components."),
    info("num_components", "Components", "Connectivity", "Number of connected components."),
    info("largest_component", "Largest Component", "Connectivity", "Vertex count of the largest connected component."),
    info("is_connected", "Connected", "Connectivity", "Every pair of vertices is joined by a path."),
    info("is_biconnected", "Biconnected", "Connectivity", "2-vertex-connected (|V| > 2, no cut-vertices)."),
    info("is_bridgeless", "Bridgeless", "Connectivity", "Connected and free of cut-edges (2-edge-connected)."),
    info("is_tree", "Tree", "Connectivity", "Connected acyclic graph (|E| = |V| − 1)."),
    info("is_forest", "Forest", "Connectivity", "Acyclic graph (|E| + components = |V|)."),
    info("radius", "Radius", "Distances", "Minimum vertex eccentricity (connected graphs)."),
    info("diameter", "Diameter", "Distances", "Maximum shortest-path distance (connected graphs)."),
    info("wiener_index", "Wiener Index", "Distances", "Sum of shortest-path distances over all unordered pairs."),
    info("avg_distance", "Avg Distance", "Distances", "Mean shortest-path distance over all unordered pairs."),
    info("girth", "Girth", "Cycles & Girth", "Length of the shortest cycle (∞ if acyclic)."),
    info("odd_girth", "Odd Girth", "Cycles & Girth", "Length of the shortest odd cycle (∞ if bipartite)."),
    info("circuit_rank", "Circuit Rank", "Cycles & Girth", "Independent cycles m − n + c; edges to remove to leave a forest."),
    info("is_eulerian", "Eulerian", "Cycles & Girth", "Has a closed trail visiting every edge once."),
    info("is_semi_eulerian", "Semi-Eulerian", "Cycles & Girth", "Has an open Eulerian trail (exactly 2 odd-degree vertices)."),
    info("is_hamiltonian", "Hamiltonian", "Cycles & Girth", "Contains a spanning cycle visiting every vertex once."),
    info("is_traceable", "Traceable", "Cycles & Girth", "Contains a Hamiltonian path visiting every vertex once."),
    info("num_triangles", "Triangles", "Symmetry & Subgraphs", "Number of K₃ subgraphs."),
    info("num_c4", "4-Cycles", "Symmetry & Subgraphs", "Number of C₄ subgraphs (not necessarily induced)."),
    info("num_claws", "Induced Claws", "Symmetry & Subgraphs", "Number of induced K₁,₃ subgraphs."),
    info("num_k4", "K₄ Subgraphs", "Symmetry & Subgraphs", "Number of 4-cliques."),
    info("num_p3_induced", "Induced P₃", "Symmetry & Subgraphs", "Number of induced 3-vertex paths (open wedges)."),
    info("is_triangle_free", "Triangle-Free", "Symmetry & Subgraphs", "Contains no K₃ subgraph."),
    info("is_c4_free", "C₄-Free", "Symmetry & Subgraphs", "Contains no C₄ subgraph."),
    info("is_claw_free", "Claw-Free", "Symmetry & Subgraphs", "Contains no induced K₁,₃ subgraph."),
    info("is_self_complementary", "Self-Complementary", "Symmetry & Subgraphs", "Isomorphic to its complement graph."),
    info("is_bipartite", "Bipartite", "Special", "2-colorable (contains no odd cycles)."),
    info("is_complete_bipartite", "Complete Bipartite", "Special", "Complete bipartite graph Kₐ,ᵦ with a, b > 0."),
    info("is_chordal", "Chordal", "Special", "Every cycle of length ≥ 4 has a chord."),
    info("is_split", "Split", "Special", "Vertices partition into a clique and an independent set."),
    info("is_threshold", "Threshold", "Special", "Constructible by repeatedly adding isolated or universal vertices."),
    info("is_cograph", "Cograph", "Special", "Contains no induced 4-vertex path (P₄-free)."),
    info("is_planar", "Planar", "Special", "Can be drawn in the plane without edge crossings."),
    info("spectral_radius", "Spectral Radius", "Adjacency Spectrum", "Largest adjacency eigenvalue λ₁."),
    info("second_eigenvalue", "Second Eigenvalue", "Adjacency Spectrum", "Second largest adjacency eigenvalue λ₂."),
    info("smallest_eigenvalue", "Smallest Eigenvalue", "Adjacency Spectrum", "Minimum adjacency eigenvalue λₙ."),
    info("spectral_gap", "Spectral Gap", "Adjacency Spectrum", "Adjacency spectral gap λ₁ − λ₂."),
    info("graph_energy", "Graph Energy", "Adjacency Spectrum", "Sum of absolute adjacency eigenvalues Σ |λᵢ|."),
    info("num_positive_eigenvalues", "Positive Eigenvalues", "Adjacency Spectrum", "Count of adjacency eigenvalues λᵢ > 10⁻⁶."),
    info("num_negative_eigenvalues", "Negative Eigenvalues", "Adjacency Spectrum", "Count of adjacency eigenvalues λᵢ < −10⁻⁶."),
    info("num_zero_eigenvalues", "Zero Eigenvalues (Nullity)", "Adjacency Spectrum", "Count of adjacency eigenvalues with |λᵢ| ≤ 10⁻⁶."),
    info("num_distinct_eigenvalues", "Distinct Eigenvalues", "Adjacency Spectrum", "Number of distinct adjacency eigenvalues (tol 10⁻⁵)."),
    info("estrada_index", "Estrada Index", "Adjacency Spectrum", "Subgraph centrality trace Σ exp(λᵢ)."),
    info("spectral_spread", "Spectral Spread", "Adjacency Spectrum", "Range of adjacency spectrum λ₁ − λₙ."),
    info("adjacency_sum_sq", "Adjacency Sum of Squares", "Adjacency Spectrum", "Trace of A² computed as Σ λᵢ² (= 2m)."),
    info("algebraic_connectivity", "Algebraic Connectivity", "Laplacian Spectrum", "Fiedler value μ₂, second smallest Laplacian eigenvalue."),
    info("laplacian_largest", "Largest Laplacian Eigenvalue", "Laplacian Spectrum", "Maximum eigenvalue μₙ of L = D − A."),
    info("laplacian_energy", "Laplacian Energy", "Laplacian Spectrum", "Sum of deviations Σ |μᵢ − 2m/n|."),
    info("laplacian_trace", "Laplacian Trace", "Laplacian Spectrum", "Sum of Laplacian eigenvalues Σ μᵢ (= 2m)."),
    info("kirchhoff_index", "Kirchhoff Index", "Laplacian Spectrum", "Resistance distance sum n · Σ_{μᵢ>0} 1/μᵢ (∞ if disconnected)."),
    info("first_zagreb_index", "First Zagreb Index (M₁)", "Chemical & Topological Indices", "Sum of squared vertex degrees Σ dᵥ²."),
    info("second_zagreb_index", "Second Zagreb Index (M₂)", "Chemical & Topological Indices", "Sum of endpoint degree products Σ_{uv∈E} dᵤ dᵥ."),
    info("randic_index", "Randić Index", "Chemical & Topological Indices", "Connectivity index Σ_{uv∈E} (dᵤ dᵥ)⁻¹/²."),
    info("harmonic_index", "Harmonic Index", "Chemical & Topological Indices", "Sum over edges Σ_{uv∈E} 2 / (dᵤ + dᵥ)."),
    info("sombor_index", "Sombor Index", "Chemical & Topological Indices", "Euclidean degree index Σ_{uv∈E} √(dᵤ² + dᵥ²)."),
    info("forgotten_index", "Forgotten Index (F)", "Chemical & Topological Indices", "Sum of cubed vertex degrees Σ dᵥ³."),
    info("abc_index", "ABC Index", "Chemical & Topological Indices", "Atom-bond connectivity Σ_{uv∈E} √((dᵤ + dᵥ − 2) / (dᵤ dᵥ))."),
    info("ga_index", "Geometric-Arithmetic Index", "Chemical & Topological Indices", "Ratio index Σ_{uv∈E} 2√(dᵤ dᵥ) / (dᵤ + dᵥ)."),
    info("hyper_zagreb_index", "Hyper-Zagreb Index", "Chemical & Topological Indices", "Sum of squared degree sums Σ_{uv∈E} (dᵤ + dᵥ)²."),
    info("eccentric_connectivity_index", "Eccentric Connectivity Index", "Chemical & Topological Indices", "Degree-weighted eccentricity sum Σ dᵥ · ecc(v)."),
    info("total_eccentricity", "Total Eccentricity", "Chemical & Topological Indices", "Sum of eccentricities Σ ecc(v) across all vertices."),
    info("avg_eccentricity", "Average Eccentricity", "Chemical & Topological Indices", "Mean vertex eccentricity (1/n) Σ ecc(v)."),
    info("zagreb_coindex_m1", "First Zagreb Coindex (M̄₁)", "Chemical & Topological Indices", "Non-edge degree sum (n − 1)·2m − M₁(G)."),
    info("sum_connectivity_index", "Sum-Connectivity Index", "Chemical & Topological Indices", "Edge sum of 1/√(du + dv)."),
    info("albertson_index", "Albertson Index", "Chemical & Topological Indices", "Edge sum of |du − dv|, a measure of irregularity."),
    info("augmented_zagreb_index", "Augmented Zagreb Index", "Chemical & Topological Indices", "Edge sum of (du·dv/(du + dv − 2))³; undefined if a component is a single edge."),
    info("is_integral_spectrum", "Integral Spectrum", "Spectral Flags", "All adjacency eigenvalues are integers (tol 10⁻⁵)."),
    info("is_symmetric_spectrum", "Symmetric Spectrum", "Spectral Flags", "Adjacency spectrum is symmetric about 0 (λᵢ = −λₙ₊₁₋ᵢ)."),
    info("is_strongly_regular", "Strongly Regular", "Spectral Flags", "Regular with constant common neighbors for adjacent and non-adjacent pairs."),
    info("is_distance_regular", "Distance Regular", "Spectral Flags", "Connected regular graph with constant intersection numbers (cᵢ, aᵢ, bᵢ)."),
    info("is_ramanujan_like", "Ramanujan-like", "Spectral Flags", "d-regular (d ≥ 2) with all non-trivial |λ| ≤ 2√(d − 1)."),
    info("is_walk_regular_small", "Walk-Regular (k ≤ 6)", "Spectral Flags", "All vertices share identical diagonal entries (Aᵏ)ᵢᵢ for k ≤ min(n, 6)."),
    info("clique_number", "Clique Number ω(G)", "Cliques & Independence", "Size of the largest complete subgraph (clique) in G."),
    info("independence_number", "Independence Number α(G)", "Cliques & Independence", "Size of the largest pairwise non-adjacent vertex set in G."),
    info("independence_ratio", "Independence Ratio α/n", "Cliques & Independence", "Ratio of independence number α(G) to vertex count n."),
    info("num_noncritical_edges", "Noncritical Edges", "Cliques & Independence", "Edges whose removal leaves the independence number unchanged; 0 for α-critical graphs."),
    info("complement_clique_number", "Complement Clique ω(Ḡ)", "Cliques & Independence", "Clique number of the complement graph Ḡ, equal to α(G)."),
    info("complement_independence_number", "Complement Indep. α(Ḡ)", "Cliques & Independence", "Independence number of the complement graph Ḡ, equal to ω(G)."),
    info("chromatic_number", "Chromatic Number χ(G)", "Coloring", "Minimum number of colors needed for a proper vertex coloring."),
    info("chromatic_index", "Chromatic Index χ'(G)", "Coloring", "Minimum edge colors (Δ or Δ+1 by Vizing’s theorem)."),
    info("complement_chromatic_number", "Complement Chromatic χ(Ḡ)", "Coloring", "Chromatic number of the complement graph Ḡ."),
    info("nordhaus_gaddum_sum", "Nordhaus–Gaddum Sum", "Coloring", "Sum of chromatic numbers χ(G) + χ(Ḡ)."),
    info("nordhaus_gaddum_prod", "Nordhaus–Gaddum Product", "Coloring", "Product of chromatic numbers χ(G) · χ(Ḡ)."),
    info("is_class_1", "Vizing Class 1", "Coloring", "True iff chromatic index equals maximum degree: χ'(G) = Δ(G)."),
    info("is_class_2", "Vizing Class 2", "Coloring", "True iff Δ(G) > 0 and chromatic index χ'(G) = Δ(G) + 1."),
    info("is_snark", "Snark", "Coloring", "True iff G is cubic (n≥4), bridgeless, and χ'(G) = 4."),
    info("max_matching_size", "Max Matching ν(G)", "Matching & Cover", "Maximum number of pairwise vertex-disjoint edges."),
    info("min_vertex_cover_size", "Min Vertex Cover τ(G)", "Matching & Cover", "Minimum vertices covering every edge (n − α(G))."),
    info("min_edge_cover_size", "Min Edge Cover ρ(G)", "Matching & Cover", "Minimum edges covering all vertices (n − ν(G); null if isolated vertex)."),
    info("matching_deficiency", "Matching Deficiency", "Matching & Cover", "Number of unmatched vertices in a maximum matching: n − 2ν(G)."),
    info("has_perfect_matching", "Has Perfect Matching", "Matching & Cover", "True iff n is even and 2ν(G) = n."),
    info("domination_number", "Domination Number γ(G)", "Domination", "Minimum vertex set whose closed neighborhood is all of V(G)."),
    info("vertex_connectivity", "Vertex Connectivity κ(G)", "Connectivity & Cuts", "Minimum vertices whose removal disconnects G (or leaves ≤1 vertex)."),
    info("edge_connectivity", "Edge Connectivity λ(G)", "Connectivity & Cuts", "Minimum edges whose removal disconnects G."),
    info("feedback_vertex_set_size", "Feedback Vertex Set", "Connectivity & Cuts", "Minimum vertices whose removal makes G acyclic (a forest)."),
    info("is_outerplanar", "Outerplanar", "Planarity & Topology", "True iff G + K₁ is planar (all vertices can lie on outer face)."),
    info("is_series_parallel", "Series-Parallel", "Planarity & Topology", "True iff G is K₄-minor-free (reducible by degree ≤ 2 suppression)."),
    info("is_k5_subgraph_free", "K₅-Subgraph-Free", "Planarity & Topology", "True iff G contains no K₅ clique (ω(G) < 5)."),
    info("is_k33_subgraph_free", "K₃,₃-Subgraph-Free", "Planarity & Topology", "True iff G contains no K₃,₃ complete bipartite subgraph."),
    info("is_diamond_free", "Diamond-Free", "Forbidden & Structural", "True iff G has no induced diamond (K₄ − e)."),
    info("is_bull_free", "Bull-Free", "Forbidden & Structural", "True iff G has no induced bull graph."),
    info("is_paw_free", "Paw-Free", "Forbidden & Structural", "True iff G has no induced paw (triangle with pendant edge)."),
    info("is_c5_free", "C₅-Free", "Forbidden & Structural", "True iff G has no induced 5-cycle."),
    info("is_p4_free", "P₄-Free (Cograph)", "Forbidden & Structural", "True iff G has no induced path on 4 vertices."),
    info("is_gem_free", "Gem-Free", "Forbidden & Structural", "True iff G has no induced gem (P₄ joined to a universal vertex)."),
    info("is_co_bipartite", "Co-Bipartite", "Forbidden & Structural", "True iff the complement graph Ḡ is bipartite."),
    info("is_perfect_small", "Perfect", "Forbidden & Structural", "χ = ω in every induced subgraph; equivalently, no odd hole or odd antihole."),
    info("transitivity", "Transitivity", "Clustering & Mixing", "Global clustering coefficient 3·triangles / connected triples (0 without triples)."),
    info("avg_clustering", "Average Clustering", "Clustering & Mixing", "Mean share of neighbor pairs that are adjacent (0 for a vertex of degree below 2)."),
    info("assortativity", "Degree Assortativity", "Clustering & Mixing", "Correlation of the degrees at the two ends of an edge; undefined if all edge ends have the same degree."),
    info("global_efficiency", "Global Efficiency", "Clustering & Mixing", "Mean of 1/distance over vertex pairs, with 0 for unreachable pairs."),
    info("central_point_dominance", "Central Point Dominance", "Clustering & Mixing", "Mean gap between the highest betweenness and that of each vertex."),
    info("degree_entropy", "Degree Entropy", "Clustering & Mixing", "Shannon entropy of the degree distribution, in nats."),
    info("automorphism_group_order", "Automorphism Group Order", "Automorphisms", "Number of relabelings that keep every edge."),
    info("num_vertex_orbits", "Vertex Orbits", "Automorphisms", "Classes of vertices that symmetry can exchange."),
    info("num_edge_orbits", "Edge Orbits", "Automorphisms", "Classes of edges that symmetry can exchange."),
    info("fixing_number", "Fixing Number", "Automorphisms", "Fewest vertices that, held still, leave no symmetry."),
    info("is_asymmetric", "Asymmetric", "Automorphisms", "Only the trivial symmetry."),
    info("is_vertex_transitive", "Vertex-Transitive", "Automorphisms", "Any vertex can map to any other."),
    info("is_edge_transitive", "Edge-Transitive", "Automorphisms", "Any edge can map to any other (true without edges)."),
    info("is_arc_transitive", "Arc-Transitive", "Automorphisms", "Any directed edge can map to any other (true without edges)."),
    info("is_distance_transitive", "Distance-Transitive", "Automorphisms", "Connected, and any pair can map to any pair at the same distance."),
    info("num_spanning_trees", "Spanning Trees", "Trees, Covers & Ratios", "Number of spanning trees τ(G); 0 if disconnected."),
    info("arboricity", "Arboricity", "Trees, Covers & Ratios", "Fewest forests that cover the edges."),
    info("binding_number", "Binding Number", "Trees, Covers & Ratios", "Minimum of |N(S)|/|S| over nonempty S with N(S) not all of V."),
    info("fractional_chromatic_index", "Fractional Chromatic Index", "Trees, Covers & Ratios", "Least total weight on matchings that covers each edge with weight 1."),
    info("modular_width", "Modular-Width", "Classes & Modules", "Largest prime piece in the modular decomposition (0 for a cograph)."),
    info("is_interval", "Interval Graph", "Classes & Modules", "Intersection graph of intervals on a line."),
    info("is_distance_hereditary", "Distance-Hereditary", "Classes & Modules", "Connected induced subgraphs keep all distances."),
    info("is_line_graph", "Line Graph", "Classes & Modules", "Adjacency graph of the edges of some graph."),
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn presets_parse() {
        for p in FORMULA_PRESETS {
            if let Err(e) = crate::query::formula::parse_formula(p.formula) {
                panic!("{}: {e}", p.formula);
            }
        }
    }

    /// Two headings that differ only in small words would look like a mistake in the list.
    #[test]
    fn headings_are_distinct() {
        let mut groups: Vec<&str> = property_info().map(|p| p.group).collect();
        groups.sort_unstable();
        groups.dedup();
        for (i, a) in groups.iter().enumerate() {
            let first = |g: &str| g.split([' ', ',']).next().unwrap().trim_end_matches('s').to_string();
            assert!(groups[i + 1..].iter().all(|b| first(a) != first(b)), "{a}: {groups:?}");
        }
    }
}
