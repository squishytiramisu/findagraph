# Graph parameters: the types, and a catalog

A **graph parameter** (or invariant) is any function of a graph that does not change when its vertices are relabelled [GP]. There are infinitely many, so no list of parameters can be complete. The *types* are manageable, though: this page classifies them, and Appendix A lists the well-known members of each family with the name `findagraph` uses, if it computes them.

## 1. The types

Every parameter can be described by five questions.

| Question | Answers |
|---|---|
| **What does it measure?** | One of the 16 families in section 2. |
| **What does it return?** | A yes/no answer (a *property* or graph class), an integer, a real number, a sequence (degrees, eigenvalues) or a polynomial. |
| **What graph does it need?** | Simple graphs, or a richer kind: directed, weighted, signed, edge-colored, multigraph, hypergraph, temporal. |
| **How does it react to changes?** | *Minor-closed*: a yes survives taking minors (planar). *Monotone*: survives deleting vertices and edges (bipartite). *Hereditary*: survives deleting vertices (perfect). On a disjoint union, a number may *add* (order), *multiply* (number of perfect matchings) or take the *maximum* (chromatic number) [GP]. |
| **How hard is it to compute?** | Polynomial time, as hard as graph isomorphism, NP-hard, or #P-hard (counting). |

The fourth answer matters most to a generator: it says which moves keep a constraint satisfied. The fifth says whether a constraint can be checked at every step or only at the end.

## 2. The families

| Family | Measures | Examples | In the app |
|---|---|---|---|
| [A1 Size and counts](#a1-size-and-counts) | How much there is | order, size, triangles, spanning trees | 17 of 17 |
| [A2 Degree](#a2-degree) | How edges spread over vertices | maximum degree, degree sequence, degeneracy | 16 of 16 |
| [A3 Distance and cycles](#a3-distance-and-cycles) | How far apart, how long | diameter, girth, circumference, metric dimension | 16 of 16 |
| [A4 Connectivity and cuts](#a4-connectivity-and-cuts) | How hard to break apart | vertex connectivity, toughness, Cheeger constant | 14 of 14 |
| [A5 Cliques, matchings and covers](#a5-cliques-matchings-and-covers) | Largest or smallest vertex and edge sets | clique, independence and matching numbers | 15 of 20 |
| [A6 Domination and processes](#a6-domination-and-processes) | How few vertices control the rest | domination, zero forcing, cop number | 12 of 13 |
| [A7 Coloring, flows and labelings](#a7-coloring-flows-and-labelings) | How few labels avoid conflict | chromatic number, chromatic index, flow number | 16 of 21 |
| [A8 Width and decomposition](#a8-width-and-decomposition) | How close to a tree, path or other simple shape | treewidth, clique-width, twin-width | 14 of 16 |
| [A9 Topology and geometry](#a9-topology-and-geometry) | How it can be drawn or represented | genus, crossing number, boxicity | 1 of 11 |
| [A10 Spectral](#a10-spectral) | Eigenvalues of its matrices | spectral gap, algebraic connectivity, energy | 20 of 21 |
| [A11 Polynomials](#a11-polynomials) | Many counts in one function | Tutte, chromatic, characteristic | 7 of 8 |
| [A12 Symmetry](#a12-symmetry) | How many ways it maps to itself | automorphism group order, vertex-transitive | 13 of 14 |
| [A13 Chemical indices](#a13-chemical-indices) | Molecule-inspired sums over edges or distances | Wiener, Randić, Zagreb | 15 of 15 |
| [A14 Network statistics](#a14-network-statistics) | Typical structure of real networks | clustering, assortativity, modularity | 8 of 8 |
| [A15 Classes and forbidden patterns](#a15-classes-and-forbidden-patterns) | Yes/no membership | bipartite, planar, chordal, claw-free | 34 of 35 |
| [A16 Richer graphs](#a16-richer-graphs) | Parameters that need directions, weights, signs, colors, hyperedges or time | dichromatic number, frustration index, transversal number | 29 of 35 |

## 3. Ways to make more

Many parameters outside these lists come from applying one of these recipes to a listed one. A query language that supports the recipes covers far more than one that adds names one by one.

| Recipe | Example |
|---|---|
| Apply it to a transformed graph (complement, line graph, square, dual) | independence number = clique number of the complement |
| Combine several with arithmetic | independence ratio α/n; Nordhaus–Gaddum sum χ(G) + χ(complement of G) |
| Relax integers to fractions | fractional chromatic number |
| Ask for the distance to a class | vertex cover = vertices to delete until no edges are left; feedback vertex set = until no cycles are left |
| Restrict the solution | connected, total or independent domination |
| Take the maximum over subgraphs | degeneracy = largest minimum degree of a subgraph |
| Take a value per vertex or edge, then its sum, mean, maximum or variance | eccentricity gives radius, diameter and average eccentricity |
| Fix a pattern *F* and count or forbid it | triangle count, claw-free, *F*-minor-free |
| Ask an extremal question about it | Ramsey number, Turán number |

## 4. What this means for findagraph

The catalog has 281 parameters. The engine computes 248 of them, and all of these work in formulas, searches, the command line and the web app: 219 of 246 for simple graphs, through 228 registered names, and 29 of 35 for richer ones.

- **Values with an argument.** Sequences and polynomials are read one entry or one point at a time: `degree(2)`, `adjacency_eigenvalue(3)`, `tutte(1,2)`, `num_colorings(4)`, `homs_to(Petersen)`. The names in Appendix A show example arguments; any others work too.
- **Constructions.** Every property can be asked of a construction of the graph, such as `chromatic_number(line(G))` or `independence_number(square(G))`. This is the first recipe of section 3. `findagraph --list-props` lists them.
- **Richer graphs.** On a directed, weighted, signed, edge-colored, multi-, hyper- or temporal graph, a formula can use the parameters of that kind and also every property of simple graphs, which then applies to the underlying simple graph.

[categorical-engine.md](categorical-engine.md) explains how most of these are computed by a few shared methods. What is still missing is mostly topology (crossing number, genus, thickness, book thickness, boxicity), games and list colorings, clique-width and mim-width, and the widths of directed graphs and hypergraphs.

`is_walk_regular_small` checks less than the catalog definition: it only compares closed walks of length up to 6.

Values and combinations of these parameters that no graph can have are listed in [impossible-graphs.md](impossible-graphs.md). For nine of them, [parameter-combinations.md](parameter-combinations.md) says for every choice which values can occur together, as far as it is known.

## Reading this file by machine

Appendix A holds one pipe table per family, each with the same nine columns. `tests/parameter_catalog.rs` parses them and fails if a row is malformed or a registered property is missing.

| Column | Format |
|---|---|
| `#` | Permanent number. A new parameter takes the next unused one, wherever its row goes. |
| `id` | Unique `snake_case` name. |
| `name` | Usual name, then its symbol if there is one. |
| `definition` | One line. *G* has *n* vertices and *m* edges. |
| `value` | `bool`, `int`, `real`, `seq` or `poly`. Numbers may be infinite. |
| `cost` | Exact computation on general input: `P`, `GI` (reducible to graph isomorphism), `NP-hard`, `#P-hard`, or `?` (open, or not confirmed for this page). `NP-hard` includes harder classes and problems whose complement is NP-hard. |
| `app` | `query`: the web app shows it and can search for it. `-`: not in the app. |
| `engine` | Comma-separated property names as `findagraph --list-props` prints them, some with example arguments, or `-`. |
| `refs` | Comma-separated keys of Appendix B. |

## Appendix A: the catalog

### A1 Size and counts

| # | id | name | definition | value | cost | app | engine | refs |
|---|---|---|---|---|---|---|---|---|
| 1 | order | Order n | Number of vertices | int | P | query | order | Diestel |
| 2 | size | Size m | Number of edges | int | P | query | size | Diestel |
| 3 | density | Density | 2m / (n(n−1)) | real | P | query | density | HoG |
| 4 | num_components | Components c | Number of connected components | int | P | query | num_components | Diestel |
| 5 | largest_component | Largest component | Most vertices in one component | int | P | query | largest_component | Costa |
| 6 | circuit_rank | Circuit rank | m − n + c; edges to remove to leave a forest | int | P | query | circuit_rank | GP |
| 7 | num_triangles | Triangles | Number of K3 subgraphs | int | P | query | num_triangles | HoG |
| 8 | num_c4 | 4-cycles | Number of C4 subgraphs, induced or not | int | P | query | num_c4 | Costa |
| 9 | num_k4 | K4 count | Number of K4 subgraphs | int | P | query | num_k4 | Costa |
| 10 | num_claws | Claws | Number of induced K1,3 | int | P | query | num_claws | Costa |
| 11 | num_p3_induced | Open triples | Number of induced 3-vertex paths | int | P | query | num_p3_induced | Costa |
| 12 | hom_density | Homomorphism density t(F, G) | Chance that a random map from a fixed F to G keeps every edge; `homs_from` counts these maps and `homs_to` the maps from G | real | P | query | homs_to(C5), homs_from(C5), hom_density(C4) | Limits |
| 13 | num_spanning_trees | Spanning trees τ | Number of spanning trees | int | P | query | num_spanning_trees | Tutte1, HoG |
| 14 | num_perfect_matchings | Perfect matchings | Number of perfect matchings | int | #P-hard | query | num_perfect_matchings | Tutte2 |
| 15 | num_independent_sets | Independent sets (Merrifield–Simmons index) | Number of independent sets, the empty set included | int | #P-hard | query | num_independent_sets | Handbook |
| 16 | num_matchings | Matchings (Hosoya index) | Number of matchings, the empty one included | int | #P-hard | query | num_matchings | GP |
| 17 | num_acyclic_orientations | Acyclic orientations | Ways to direct the edges without a directed cycle | int | #P-hard | query | num_acyclic_orientations | Tutte1 |

### A2 Degree

| # | id | name | definition | value | cost | app | engine | refs |
|---|---|---|---|---|---|---|---|---|
| 18 | min_degree | Minimum degree δ | Smallest vertex degree | int | P | query | min_degree | Diestel |
| 19 | max_degree | Maximum degree Δ | Largest vertex degree | int | P | query | max_degree | Diestel |
| 20 | average_degree | Average degree | 2m / n | real | P | query | average_degree | Diestel |
| 21 | degree_sum | Degree sum | Sum of degrees, always 2m; equals the sum of squared adjacency eigenvalues and the Laplacian trace | int | P | query | degree_sum, adjacency_sum_sq, laplacian_trace | Diestel, Spectra |
| 22 | degree_sequence | Degree sequence | All degrees, sorted | seq | P | query | degree(2) | GP |
| 23 | degree_span | Degree span | Δ − δ | int | P | query | degree_span | Handbook |
| 24 | degree_variance | Degree variance | Variance of the degrees | real | P | query | degree_variance | Costa |
| 25 | num_leaves | Leaves | Vertices of degree 1 | int | P | query | num_leaves | Diestel |
| 26 | num_isolated | Isolated vertices | Vertices of degree 0 | int | P | query | num_isolated | Diestel |
| 27 | num_universal | Universal vertices | Vertices adjacent to all others | int | P | query | num_universal | Handbook |
| 28 | degeneracy | Degeneracy | Largest minimum degree over all subgraphs | int | P | query | degeneracy | HOPS |
| 29 | arboricity | Arboricity | Fewest forests that cover the edges | int | P | query | arboricity | HOPS |
| 30 | h_index | h-index | Largest h such that h vertices have degree at least h | int | P | query | h_index | HOPS |
| 31 | is_regular | Regular | All degrees are equal | bool | P | query | is_regular | Diestel |
| 32 | is_cubic | Cubic | All degrees are 3 | bool | P | query | is_cubic | Diestel |
| 33 | is_quartic | Quartic | All degrees are 4 | bool | P | query | is_quartic | Diestel |

### A3 Distance and cycles

| # | id | name | definition | value | cost | app | engine | refs |
|---|---|---|---|---|---|---|---|---|
| 34 | radius | Radius | Smallest eccentricity (greatest distance from a vertex) | int | P | query | radius | Diestel |
| 35 | diameter | Diameter | Largest distance between two vertices | int | P | query | diameter | Diestel |
| 36 | avg_distance | Average distance | Mean distance over vertex pairs | real | P | query | avg_distance | Costa |
| 37 | avg_eccentricity | Average eccentricity | Mean eccentricity | real | P | query | avg_eccentricity | Handbook |
| 38 | total_eccentricity | Total eccentricity | Sum of eccentricities | int | P | query | total_eccentricity | Handbook |
| 39 | girth | Girth | Length of a shortest cycle | int | P | query | girth | Diestel |
| 40 | odd_girth | Odd girth | Length of a shortest odd cycle; infinite if bipartite | int | P | query | odd_girth | Handbook |
| 41 | circumference | Circumference | Length of a longest cycle | int | NP-hard | query | circumference | Diestel, HoG |
| 42 | longest_path | Longest path | Edges in a longest path | int | NP-hard | query | longest_path | Handbook, NPC |
| 43 | longest_induced_path | Longest induced path | Edges in a longest path without chords | int | NP-hard | query | longest_induced_path | HoG, NPC |
| 44 | longest_induced_cycle | Longest induced cycle | Length of a longest cycle without chords | int | NP-hard | query | longest_induced_cycle | HoG, NPC |
| 45 | cycle_spectrum | Cycle spectrum | Set of all cycle lengths, and the number of cycles of each | seq | NP-hard | query | has_cycle_length(5), num_cycle_lengths, num_cycles(5) | Handbook |
| 46 | metric_dimension | Metric dimension | Fewest landmarks whose distances identify every vertex | int | NP-hard | query | metric_dimension | Metric |
| 47 | strong_metric_dimension | Strong metric dimension | Fewest landmarks such that every pair lies on one shortest path ending at a landmark | int | NP-hard | query | strong_metric_dimension | Metric |
| 48 | geodetic_number | Geodetic number | Fewest vertices whose shortest paths cover every vertex | int | NP-hard | query | geodetic_number | Geodetic |
| 49 | hull_number | Hull number | Fewest vertices whose geodesic convex hull is everything | int | NP-hard | query | hull_number | Hull |

### A4 Connectivity and cuts

| # | id | name | definition | value | cost | app | engine | refs |
|---|---|---|---|---|---|---|---|---|
| 50 | is_connected | Connected | Every two vertices are joined by a path | bool | P | query | is_connected | Diestel |
| 51 | is_biconnected | Biconnected | No single vertex removal disconnects it | bool | P | query | is_biconnected | Diestel |
| 52 | is_bridgeless | Bridgeless | No edge is a bridge | bool | P | query | is_bridgeless | Diestel |
| 53 | vertex_connectivity | Vertex connectivity κ | Fewest vertices whose removal disconnects G or leaves one vertex | int | P | query | vertex_connectivity | Diestel |
| 54 | edge_connectivity | Edge connectivity λ | Fewest edges whose removal disconnects G | int | P | query | edge_connectivity | Diestel |
| 55 | cyclic_edge_connectivity | Cyclic edge connectivity | Fewest edges whose removal leaves two components with cycles | int | P | query | cyclic_edge_connectivity | Handbook |
| 56 | num_bridges | Bridges | Edges whose removal disconnects their component | int | P | query | num_bridges | Diestel |
| 57 | num_articulation_points | Cut vertices | Vertices whose removal disconnects their component | int | P | query | num_articulation_points | Diestel |
| 58 | toughness | Toughness | Minimum of abs(S) / c(G − S) over separating sets S | real | NP-hard | query | toughness | Tough |
| 59 | vertex_integrity | Vertex integrity | Minimum of abs(S) + largest component of G − S | int | NP-hard | query | vertex_integrity | HOPS |
| 60 | binding_number | Binding number | Minimum of abs(N(S)) / abs(S) over nonempty S with N(S) not all of V | real | P | query | binding_number | Tough |
| 61 | cheeger_constant | Cheeger constant (isoperimetric number) | Minimum of boundary edges / abs(S) over nonempty S with at most n/2 vertices | real | NP-hard | query | cheeger_constant | Expander |
| 62 | max_cut | Maximum cut | Most edges between two sides of a vertex split | int | NP-hard | query | max_cut | NPC |
| 63 | bisection_width | Bisection width | Fewest edges between two equal halves | int | NP-hard | query | bisection_width | HOPS, NPC |

### A5 Cliques, matchings and covers

| # | id | name | definition | value | cost | app | engine | refs |
|---|---|---|---|---|---|---|---|---|
| 64 | clique_number | Clique number ω | Most vertices that are all adjacent | int | NP-hard | query | clique_number, complement_independence_number | Diestel, Karp |
| 65 | independence_number | Independence number α | Most vertices with no edge between them | int | NP-hard | query | independence_number, complement_clique_number | Diestel, Karp |
| 66 | independence_ratio | Independence ratio | α / n | real | NP-hard | query | independence_ratio | Fractional |
| 279 | num_noncritical_edges | Noncritical edges | Edges whose removal leaves α unchanged; 0 for α-critical graphs | int | NP-hard | query | num_noncritical_edges | Diestel |
| 67 | lovasz_theta | Lovász theta ϑ | Semidefinite bound with α(G) ≤ ϑ(G) ≤ χ(complement of G); polynomial to any fixed precision | real | P | query | lovasz_theta | Theta |
| 68 | shannon_capacity | Shannon capacity Θ | Limit of α(k-th strong power)^(1/k) | real | ? | - | - | Theta |
| 69 | max_matching_size | Matching number ν | Most edges with no shared endpoint | int | P | query | max_matching_size | Diestel |
| 70 | matching_deficiency | Matching deficiency | n − 2ν; vertices a maximum matching misses | int | P | query | matching_deficiency | Diestel |
| 71 | has_perfect_matching | Perfect matching | Some matching covers every vertex | bool | P | query | has_perfect_matching | Diestel |
| 72 | induced_matching_number | Induced matching number | Most edges that form a matching as an induced subgraph | int | NP-hard | query | induced_matching_number | HOPS |
| 73 | min_vertex_cover_size | Vertex cover number τ | Fewest vertices that touch every edge; n − α | int | NP-hard | query | min_vertex_cover_size | Karp |
| 74 | min_edge_cover_size | Edge cover number ρ | Fewest edges that touch every vertex | int | P | query | min_edge_cover_size | Diestel |
| 75 | clique_cover_number | Clique cover number | Fewest cliques that cover the vertices; χ of the complement | int | NP-hard | query | complement_chromatic_number | HOPS, Karp |
| 76 | edge_clique_cover_number | Edge clique cover (intersection number) | Fewest cliques that cover the edges | int | NP-hard | - | - | HOPS, NPC |
| 77 | feedback_vertex_set_size | Feedback vertex number | Fewest vertices whose removal leaves a forest | int | NP-hard | query | feedback_vertex_set_size | HOPS, Karp |
| 78 | odd_cycle_transversal | Odd cycle transversal | Fewest vertices whose removal leaves a bipartite graph | int | NP-hard | query | odd_cycle_transversal | HOPS |
| 79 | hadwiger_number | Hadwiger number | Largest k such that K_k is a minor | int | NP-hard | - | - | Hadwiger |
| 80 | ramsey_number | Ramsey number r(G) | Smallest N such that every 2-coloring of K_N's edges has a one-colored G | int | ? | - | - | Ramsey |
| 280 | triangle_packing | Triangle packing number | Most triangles of which no two share an edge | int | NP-hard | query | triangle_packing | Tuza |
| 281 | triangle_cover | Triangle cover number | Fewest edges whose removal leaves no triangle; Tuza's conjecture says at most twice the triangle packing number | int | NP-hard | query | triangle_cover | Tuza |
| 81 | turan_number | Turán number ex(N, G) | Most edges in an N-vertex graph without G | int | ? | - | - | Turan |

### A6 Domination and processes

| # | id | name | definition | value | cost | app | engine | refs |
|---|---|---|---|---|---|---|---|---|
| 82 | domination_number | Domination number γ | Fewest vertices such that every other vertex has a neighbor among them | int | NP-hard | query | domination_number | Domination, NPC |
| 83 | total_domination_number | Total domination number | As γ, but every vertex needs a neighbor in the set | int | NP-hard | query | total_domination_number | DomVar |
| 84 | connected_domination_number | Connected domination number | As γ, with a connected set | int | NP-hard | query | connected_domination_number | DomVar, NPC |
| 85 | independent_domination_number | Independent domination number | As γ, with an independent set | int | NP-hard | query | independent_domination_number | DomVar |
| 86 | edge_domination_number | Edge domination number | Fewest edges such that every other edge shares an endpoint with one | int | NP-hard | query | edge_domination_number | Domination, NPC |
| 87 | roman_domination_number | Roman domination number | Smallest total of labels 0, 1, 2 where each 0 has a neighbor labelled 2 | int | NP-hard | query | roman_domination_number | DomVar |
| 88 | k_domination_number | k-domination number | As γ, but outside vertices need k neighbors in the set | int | NP-hard | query | k_domination_number(2) | Domination |
| 89 | domatic_number | Domatic number | Most disjoint dominating sets | int | NP-hard | query | domatic_number | Domatic |
| 90 | zero_forcing_number | Zero forcing number Z | Smallest start set that spreads to all, where a colored vertex with one uncolored neighbor colors it | int | NP-hard | query | zero_forcing_number | MinRank, Forcing |
| 278 | power_domination_number | Power domination number | Fewest vertices that spread to all by the zero forcing rule, once their neighbors are colored too | int | NP-hard | query | power_domination_number | Forcing |
| 91 | burning_number | Burning number | Fewest rounds to burn G, lighting one new fire each round | int | NP-hard | query | burning_number | Burning |
| 92 | cop_number | Cop number | Fewest cops that always catch one robber | int | NP-hard | query | cop_number | Cops |
| 93 | pebbling_number | Pebbling number | Fewest pebbles that can reach any vertex from any placement, paying one per move | int | NP-hard | - | - | Pebbling |

### A7 Coloring, flows and labelings

| # | id | name | definition | value | cost | app | engine | refs |
|---|---|---|---|---|---|---|---|---|
| 94 | chromatic_number | Chromatic number χ | Fewest vertex colors with no edge inside a color | int | NP-hard | query | chromatic_number | Diestel, Karp |
| 95 | nordhaus_gaddum_sum | Nordhaus–Gaddum sum | χ(G) + χ(complement of G) | int | NP-hard | query | nordhaus_gaddum_sum | Handbook |
| 96 | nordhaus_gaddum_prod | Nordhaus–Gaddum product | χ(G) · χ(complement of G) | int | NP-hard | query | nordhaus_gaddum_prod | Handbook |
| 97 | chromatic_index | Chromatic index χ′ | Fewest edge colors with no two equal at a vertex; Δ or Δ + 1 | int | NP-hard | query | chromatic_index | Diestel, NPC |
| 98 | is_class_1 | Class 1 | χ′ = Δ | bool | NP-hard | query | is_class_1 | Diestel |
| 99 | is_class_2 | Class 2 | χ′ = Δ + 1 | bool | NP-hard | query | is_class_2 | Diestel |
| 100 | total_chromatic_number | Total chromatic number χ″ | Fewest colors for vertices and edges together | int | NP-hard | query | total_chromatic_number | Total |
| 101 | list_chromatic_number | List chromatic number (choosability) | Smallest k such that any lists of k colors allow a proper coloring | int | NP-hard | - | - | Squares |
| 102 | paint_number | Paint number | List chromatic number when the lists are revealed step by step | int | ? | - | - | Squares |
| 103 | coloring_number | Coloring number | Degeneracy + 1 | int | P | query | coloring_number | Squares |
| 104 | fractional_chromatic_number | Fractional chromatic number | Least total weight on independent sets that covers each vertex with weight 1 | real | NP-hard | query | fractional_chromatic_number | Fractional |
| 105 | fractional_chromatic_index | Fractional chromatic index | Least total weight on matchings that covers each edge with weight 1 | real | P | query | fractional_chromatic_index | Fractional |
| 106 | circular_chromatic_number | Circular chromatic number | Smallest circle on which adjacent vertices can stay at distance 1 or more | real | NP-hard | query | circular_chromatic_number | Circular |
| 107 | acyclic_chromatic_number | Acyclic chromatic number | Fewest colors in a proper coloring where every cycle has 3 or more | int | NP-hard | query | acyclic_chromatic_number | HOPS |
| 108 | strong_chromatic_index | Strong chromatic index | Fewest edge colors such that each color is an induced matching | int | NP-hard | query | strong_chromatic_index | Squares |
| 109 | square_chromatic_number | Square chromatic number | χ of the graph that also joins vertices at distance 2 | int | NP-hard | query | square_chromatic_number | Squares |
| 110 | game_chromatic_number | Game chromatic number | Fewest colors that let the first player finish a coloring against an opponent | int | NP-hard | - | - | Game |
| 111 | rainbow_connection_number | Rainbow connection number | Fewest edge colors that give every pair a path without repeated colors | int | NP-hard | - | - | Rainbow |
| 112 | flow_number | Flow number | Smallest k with a nowhere-zero k-flow | int | NP-hard | query | flow_number | Flow, Diestel |
| 113 | labeling_span | L(2,1)-labeling span | Smallest label range with neighbors 2 apart and distance-2 vertices different | int | NP-hard | query | l21_labeling_span | Squares |
| 114 | is_graceful | Graceful | Vertices take distinct labels 0..m so that edge differences are 1..m | bool | ? | - | - | Labeling |

### A8 Width and decomposition

| # | id | name | definition | value | cost | app | engine | refs |
|---|---|---|---|---|---|---|---|---|
| 115 | treewidth | Treewidth | Least width of a tree decomposition; 1 for trees with an edge | int | NP-hard | query | treewidth | Arboretum, HOPS |
| 116 | pathwidth | Pathwidth | Treewidth with the tree restricted to a path | int | NP-hard | query | pathwidth | Arboretum, HOPS |
| 117 | treedepth | Treedepth | Least height of a rooted forest in which every edge joins an ancestor and a descendant | int | NP-hard | query | treedepth | Treedepth |
| 118 | branchwidth | Branchwidth | Fewest shared vertices possible in a tree-like split of the edges | int | NP-hard | query | branchwidth | Branch |
| 119 | carving_width | Carving width | Fewest crossing edges possible in a tree-like split of the vertices | int | NP-hard | query | carving_width | Branch, HOPS |
| 120 | cutwidth | Cutwidth | Fewest edges over any gap in the best vertex ordering | int | NP-hard | query | cutwidth | Cutwidth |
| 121 | bandwidth | Bandwidth | Shortest possible longest edge in a vertex ordering | int | NP-hard | query | bandwidth | HOPS, NPC |
| 122 | clique_width | Clique-width | Fewest labels needed to build G by union, join and relabel | int | NP-hard | - | - | CliqueWidth |
| 123 | rank_width | Rank-width | Least cut rank over tree-like splits of the vertices | int | NP-hard | query | rank_width | RankWidth |
| 124 | linear_rank_width | Linear rank-width | Rank-width with the split restricted to a path | int | NP-hard | query | linear_rank_width | RankWidth |
| 125 | twin_width | Twin-width | Least error degree while merging vertices pairwise down to one | int | NP-hard | query | twin_width | TwinWidth |
| 126 | mim_width | Mim-width | Least induced matching across cuts of a tree-like split | int | NP-hard | - | - | MimWidth, HOPS |
| 127 | tree_length | Tree-length | Least bag diameter over tree decompositions | int | NP-hard | query | tree_length | HOPS |
| 128 | tree_independence_number | Tree-independence number | Least bag independence number over tree decompositions | int | NP-hard | query | tree_independence_number | HOPS |
| 129 | modular_width | Modular-width | Largest prime piece in the modular decomposition; 0 for a cograph, which has none | int | P | query | modular_width | HOPS |
| 130 | neighborhood_diversity | Neighborhood diversity | Number of classes of twin vertices | int | P | query | neighborhood_diversity | HOPS |

### A9 Topology and geometry

| # | id | name | definition | value | cost | app | engine | refs |
|---|---|---|---|---|---|---|---|---|
| 131 | genus | Genus | Fewest handles on a surface where G embeds | int | NP-hard | - | - | Genus, HoG |
| 132 | nonorientable_genus | Nonorientable genus | Fewest crosscaps on a surface where G embeds | int | NP-hard | - | - | Genus |
| 133 | crossing_number | Crossing number cr | Fewest crossings in a plane drawing | int | NP-hard | - | - | Crossing |
| 134 | rectilinear_crossing_number | Rectilinear crossing number | As cr, with straight edges | int | NP-hard | - | - | Crossing |
| 135 | skewness | Skewness | Fewest edges whose removal makes G planar | int | NP-hard | query | skewness | Crossing, NPC |
| 136 | thickness | Thickness | Fewest planar graphs that cover the edges | int | NP-hard | - | - | Thickness |
| 137 | book_thickness | Book thickness (stack number) | Fewest pages with vertices on the spine and no crossing on a page | int | NP-hard | - | - | Book |
| 138 | queue_number | Queue number | As book thickness, but forbidding nested edges instead of crossings | int | NP-hard | - | - | Queue |
| 139 | boxicity | Boxicity | Least dimension in which G is an intersection graph of boxes | int | NP-hard | - | - | Boxicity |
| 140 | cubicity | Cubicity | As boxicity, with unit cubes | int | NP-hard | - | - | Boxicity |
| 141 | colin_de_verdiere | Colin de Verdière number μ | Spectral number that is at most 3 exactly when G is planar | int | ? | - | - | Colin |

### A10 Spectral

| # | id | name | definition | value | cost | app | engine | refs |
|---|---|---|---|---|---|---|---|---|
| 142 | adjacency_spectrum | Adjacency spectrum | Eigenvalues λ1 ≥ … ≥ λn of the adjacency matrix | seq | P | query | adjacency_eigenvalue(3) | Spectra |
| 143 | laplacian_spectrum | Laplacian spectrum | Eigenvalues of degrees minus adjacency; `laplacian_eigenvalue(1)` is the largest and the last is 0 | seq | P | query | laplacian_eigenvalue(2) | Spectra |
| 144 | spectral_radius | Spectral radius (index) | λ1 | real | P | query | spectral_radius | Spectra |
| 145 | second_eigenvalue | Second eigenvalue | λ2 | real | P | query | second_eigenvalue | Spectra |
| 146 | smallest_eigenvalue | Smallest eigenvalue | λn | real | P | query | smallest_eigenvalue | Spectra |
| 147 | spectral_gap | Spectral gap | λ1 − λ2 | real | P | query | spectral_gap | Expander |
| 148 | spectral_spread | Spectral spread | λ1 − λn | real | P | query | spectral_spread | Spectra |
| 149 | graph_energy | Graph energy | Sum of absolute adjacency eigenvalues | real | P | query | graph_energy | Spectra |
| 150 | num_positive_eigenvalues | Positive inertia | Number of positive adjacency eigenvalues | int | P | query | num_positive_eigenvalues | Spectra |
| 151 | num_negative_eigenvalues | Negative inertia | Number of negative adjacency eigenvalues | int | P | query | num_negative_eigenvalues | Spectra |
| 152 | num_zero_eigenvalues | Nullity | Number of zero adjacency eigenvalues | int | P | query | num_zero_eigenvalues | HoG |
| 153 | num_distinct_eigenvalues | Distinct eigenvalues | Number of different adjacency eigenvalues | int | P | query | num_distinct_eigenvalues | Spectra |
| 154 | algebraic_connectivity | Algebraic connectivity | μ2; positive exactly when G is connected | real | P | query | algebraic_connectivity | Spectra |
| 155 | laplacian_largest | Largest Laplacian eigenvalue | μn | real | P | query | laplacian_largest | HoG |
| 156 | laplacian_energy | Laplacian energy | Sum of abs(μi − 2m/n) | real | P | query | laplacian_energy | Spectra |
| 157 | estrada_index | Estrada index | Sum of exp(λi) | real | P | query | estrada_index | Spectra |
| 158 | kirchhoff_index | Kirchhoff index | Sum of effective resistances; n · sum of 1/μi over nonzero μi | real | P | query | kirchhoff_index | Spectra |
| 159 | minimum_rank | Minimum rank mr | Least rank of a real symmetric matrix whose off-diagonal pattern is G | int | ? | - | - | MinRank |
| 160 | is_integral_spectrum | Integral | All adjacency eigenvalues are integers | bool | P | query | is_integral_spectrum | Spectra |
| 161 | is_symmetric_spectrum | Symmetric spectrum | λ and −λ occur equally often; same as bipartite | bool | P | query | is_symmetric_spectrum | Spectra |
| 162 | is_ramanujan | Ramanujan | d-regular, and every eigenvalue other than ±d is at most 2√(d−1) in absolute value | bool | P | query | is_ramanujan_like | Expander |

### A11 Polynomials

| # | id | name | definition | value | cost | app | engine | refs |
|---|---|---|---|---|---|---|---|---|
| 163 | characteristic_polynomial | Characteristic polynomial | det(xI − A) | poly | P | query | characteristic_coefficient(4) | Tutte2, Spectra |
| 164 | tutte_polynomial | Tutte polynomial T(x, y) | Universal deletion–contraction invariant | poly | #P-hard | query | tutte(1,2) | Tutte1 |
| 165 | chromatic_polynomial | Chromatic polynomial | Number of proper colorings with k colors | poly | #P-hard | query | num_colorings(3) | Tutte1 |
| 166 | flow_polynomial | Flow polynomial | Number of nowhere-zero flows over a group of order k | poly | #P-hard | query | num_flows(3) | Tutte1 |
| 167 | reliability_polynomial | Reliability polynomial | Chance that G stays connected when edges survive with probability p | poly | #P-hard | query | reliability(0.5) | Tutte1 |
| 168 | matching_polynomial | Matching polynomial | Signed count of matchings by size | poly | #P-hard | query | matching_count(2) | Tutte2 |
| 169 | independence_polynomial | Independence polynomial | Count of independent sets by size | poly | #P-hard | query | independent_set_count(3) | Handbook |
| 170 | interlace_polynomial | Interlace polynomial | Polynomial defined by pivoting on edges | poly | #P-hard | - | - | Tutte2 |

### A12 Symmetry

| # | id | name | definition | value | cost | app | engine | refs |
|---|---|---|---|---|---|---|---|---|
| 171 | automorphism_group_order | Automorphism group order | Number of relabelings that keep every edge | int | GI | query | automorphism_group_order | Automorphism, HoG |
| 172 | num_vertex_orbits | Vertex orbits | Classes of vertices that symmetry can exchange | int | GI | query | num_vertex_orbits | HoG |
| 173 | num_edge_orbits | Edge orbits | Classes of edges that symmetry can exchange | int | GI | query | num_edge_orbits | Automorphism |
| 174 | distinguishing_number | Distinguishing number | Fewest vertex labels that break all symmetry | int | ? | - | - | Distinguishing |
| 175 | fixing_number | Fixing number (determining number) | Fewest vertices that, held still, leave no symmetry | int | ? | query | fixing_number | Fixing |
| 176 | is_asymmetric | Asymmetric | Only the trivial symmetry | bool | GI | query | is_asymmetric | Automorphism |
| 177 | is_vertex_transitive | Vertex-transitive | Any vertex can map to any other | bool | GI | query | is_vertex_transitive | Automorphism |
| 178 | is_edge_transitive | Edge-transitive | Any edge can map to any other; true without edges | bool | GI | query | is_edge_transitive | Automorphism |
| 179 | is_arc_transitive | Arc-transitive (symmetric) | Any directed edge can map to any other; true without edges | bool | GI | query | is_arc_transitive | Automorphism |
| 180 | is_distance_transitive | Distance-transitive | Connected, and any pair can map to any pair at the same distance | bool | GI | query | is_distance_transitive | Automorphism |
| 181 | is_self_complementary | Self-complementary | Isomorphic to its complement | bool | GI | query | is_self_complementary | ISGCI |
| 182 | is_strongly_regular | Strongly regular | Regular, with fixed common-neighbor counts for adjacent and for non-adjacent pairs | bool | P | query | is_strongly_regular | Spectra |
| 183 | is_distance_regular | Distance-regular | Neighbor counts between distance layers depend only on the distance | bool | P | query | is_distance_regular | Spectra |
| 184 | is_walk_regular | Walk-regular | Every vertex has the same number of closed walks of each length | bool | P | query | is_walk_regular_small | Spectra |

### A13 Chemical indices

Here *d* is a vertex degree and sums over *uv* run over edges.

| # | id | name | definition | value | cost | app | engine | refs |
|---|---|---|---|---|---|---|---|---|
| 185 | wiener_index | Wiener index | Sum of distances over vertex pairs | int | P | query | wiener_index | GP |
| 186 | first_zagreb_index | First Zagreb index M1 | Sum of d² over vertices | int | P | query | first_zagreb_index | Chemical |
| 187 | second_zagreb_index | Second Zagreb index M2 | Sum of du·dv | int | P | query | second_zagreb_index | Chemical |
| 188 | hyper_zagreb_index | Hyper-Zagreb index | Sum of (du + dv)² | int | P | query | hyper_zagreb_index | Chemical |
| 189 | zagreb_coindex_m1 | First Zagreb coindex | Sum of du + dv over non-adjacent pairs | int | P | query | zagreb_coindex_m1 | Handbook |
| 190 | forgotten_index | Forgotten index F | Sum of d³ over vertices | int | P | query | forgotten_index | Chemical |
| 191 | randic_index | Randić index | Sum of 1/√(du·dv) | real | P | query | randic_index | Chemical |
| 192 | sum_connectivity_index | Sum-connectivity index | Sum of 1/√(du + dv) | real | P | query | sum_connectivity_index | Chemical |
| 193 | harmonic_index | Harmonic index | Sum of 2/(du + dv) | real | P | query | harmonic_index | Chemical |
| 194 | abc_index | Atom-bond connectivity index | Sum of √((du + dv − 2)/(du·dv)) | real | P | query | abc_index | Chemical |
| 195 | ga_index | Geometric-arithmetic index | Sum of 2√(du·dv)/(du + dv) | real | P | query | ga_index | Chemical |
| 196 | sombor_index | Sombor index | Sum of √(du² + dv²) | real | P | query | sombor_index | Chemical |
| 197 | albertson_index | Albertson index (irregularity) | Sum of abs(du − dv) | int | P | query | albertson_index | Chemical |
| 198 | augmented_zagreb_index | Augmented Zagreb index | Sum of (du·dv/(du + dv − 2))³; undefined if a component is a single edge | real | P | query | augmented_zagreb_index | Chemical |
| 199 | eccentric_connectivity_index | Eccentric connectivity index | Sum of d · eccentricity over vertices | int | P | query | eccentric_connectivity_index | Handbook |

### A14 Network statistics

| # | id | name | definition | value | cost | app | engine | refs |
|---|---|---|---|---|---|---|---|---|
| 200 | transitivity | Global clustering coefficient | 3 · triangles / connected triples; 0 without triples | real | P | query | transitivity | Costa |
| 201 | avg_clustering | Average local clustering | Mean share of each vertex's neighbor pairs that are adjacent; 0 for a vertex of degree below 2 | real | P | query | avg_clustering | Costa |
| 202 | assortativity | Degree assortativity | Correlation of the degrees at the two ends of an edge; undefined if every edge end has the same degree | real | P | query | assortativity | Costa |
| 203 | global_efficiency | Global efficiency | Mean of 1/distance over vertex pairs | real | P | query | global_efficiency | Costa |
| 204 | central_point_dominance | Central point dominance | Mean gap between the highest betweenness and each vertex's | real | P | query | central_point_dominance | Costa |
| 205 | degree_entropy | Degree entropy | Entropy of the degree distribution, with natural logarithms | real | P | query | degree_entropy | Costa |
| 206 | rich_club | Rich-club coefficients | Density among vertices of degree above k, for each k | seq | P | query | rich_club(2) | Costa |
| 207 | max_modularity | Maximum modularity | Best excess of within-group edges over chance, over all groupings | real | NP-hard | query | max_modularity | Modularity |

### A15 Classes and forbidden patterns

A class is a yes/no parameter. [ISGCI] lists many more, with their inclusions and recognition costs.

| # | id | name | definition | value | cost | app | engine | refs |
|---|---|---|---|---|---|---|---|---|
| 208 | is_empty | Edgeless | No edges | bool | P | query | is_empty | HOPS |
| 209 | is_complete | Complete | Every pair is adjacent | bool | P | query | is_complete | HOPS |
| 210 | is_tree | Tree | Connected without cycles | bool | P | query | is_tree | Diestel |
| 211 | is_forest | Forest | No cycles | bool | P | query | is_forest | Diestel |
| 212 | is_bipartite | Bipartite | No odd cycle; 2-colorable | bool | P | query | is_bipartite | Diestel |
| 213 | is_complete_bipartite | Complete bipartite | Bipartite with every cross pair adjacent | bool | P | query | is_complete_bipartite | Diestel |
| 214 | is_co_bipartite | Co-bipartite | Complement is bipartite | bool | P | query | is_co_bipartite | ISGCI |
| 215 | is_eulerian | Eulerian | One closed walk uses every edge once | bool | P | query | is_eulerian | Diestel |
| 216 | is_semi_eulerian | Semi-Eulerian | An open walk, but no closed one, uses every edge once | bool | P | query | is_semi_eulerian | Diestel |
| 217 | is_hamiltonian | Hamiltonian | Some cycle visits every vertex | bool | NP-hard | query | is_hamiltonian | Diestel, Karp |
| 218 | is_traceable | Traceable | Some path visits every vertex | bool | NP-hard | query | is_traceable | HoG |
| 219 | is_hypohamiltonian | Hypohamiltonian | Not Hamiltonian, but every vertex-deleted subgraph is | bool | ? | query | is_hypohamiltonian | HoG |
| 220 | is_planar | Planar | Can be drawn in the plane without crossings | bool | P | query | is_planar | Diestel |
| 221 | is_outerplanar | Outerplanar | Planar with every vertex on the outer face | bool | P | query | is_outerplanar | HOPS |
| 222 | is_series_parallel | Series-parallel | No K4 minor; treewidth at most 2 | bool | P | query | is_series_parallel | HOPS |
| 223 | is_perfect | Perfect | χ = ω in every induced subgraph; no odd hole or antihole | bool | P | query | is_perfect_small | Perfect |
| 224 | is_chordal | Chordal | No induced cycle longer than 3 | bool | P | query | is_chordal | Diestel, ISGCI |
| 225 | is_interval | Interval | Intersection graph of intervals on a line | bool | P | query | is_interval | HOPS, ISGCI |
| 226 | is_split | Split | A clique plus an independent set | bool | P | query | is_split | ISGCI |
| 227 | is_threshold | Threshold | Built by adding isolated or universal vertices | bool | P | query | is_threshold | ISGCI |
| 228 | is_cograph | Cograph | No induced 4-vertex path | bool | P | query | is_cograph, is_p4_free | ISGCI |
| 229 | is_distance_hereditary | Distance-hereditary | Connected induced subgraphs keep all distances | bool | P | query | is_distance_hereditary | ISGCI |
| 230 | is_line_graph | Line graph | Adjacency graph of some graph's edges | bool | P | query | is_line_graph | ISGCI |
| 231 | is_unit_disk | Unit disk | Intersection graph of equal disks in the plane | bool | NP-hard | - | - | ISGCI |
| 232 | is_snark | Snark | Bridgeless cubic with chromatic index 4; many authors also ask for girth 5 and cyclic connectivity 4 | bool | NP-hard | query | is_snark | Handbook |
| 233 | is_triangle_free | Triangle-free | No K3 | bool | P | query | is_triangle_free | Diestel |
| 234 | is_c4_free | C4-free | No 4-cycle subgraph, induced or not | bool | P | query | is_c4_free | Turan |
| 235 | is_c5_free | C5-free | No induced 5-cycle | bool | P | query | is_c5_free | ISGCI |
| 236 | is_claw_free | Claw-free | No induced K1,3 | bool | P | query | is_claw_free | ISGCI |
| 237 | is_diamond_free | Diamond-free | No induced K4 minus an edge | bool | P | query | is_diamond_free | ISGCI |
| 238 | is_paw_free | Paw-free | No induced triangle with a pendant edge | bool | P | query | is_paw_free | ISGCI |
| 239 | is_bull_free | Bull-free | No induced triangle with two pendant edges at different corners | bool | P | query | is_bull_free | ISGCI |
| 240 | is_gem_free | Gem-free | No induced 4-vertex path plus a vertex joined to all of it | bool | P | query | is_gem_free | ISGCI |
| 241 | is_k5_subgraph_free | K5-free | No K5 subgraph (not minor) | bool | P | query | is_k5_subgraph_free | Turan |
| 242 | is_k33_subgraph_free | K3,3-free | No K3,3 subgraph (not minor), induced or not | bool | P | query | is_k33_subgraph_free | Turan |

### A16 Richer graphs

The `kind` of graph is the first word of each id, and `engine` names a property of that kind. Every kind except the simple, weighted, signed and edge-colored ones, which inherit it, also has its own `size`, which counts arcs, edges with repeats, hyperedges or time edges.

| # | id | name | definition | value | cost | app | engine | refs |
|---|---|---|---|---|---|---|---|---|
| 243 | directed_degree_sequence | In- and out-degree sequence | Pairs of in-degree and out-degree | seq | P | query | min_in_degree, max_in_degree, min_out_degree, max_out_degree | Digraphs |
| 244 | directed_num_strong_components | Strong components | Classes of vertices that reach each other | int | P | query | num_strong_components, is_strongly_connected | Digraphs |
| 245 | directed_is_acyclic | Acyclic (DAG) | No directed cycle | bool | P | query | is_acyclic | Digraphs |
| 246 | directed_is_tournament | Tournament | Exactly one arc between every pair | bool | P | query | is_tournament | Digraphs |
| 247 | directed_feedback_arc_set | Feedback arc number | Fewest arcs whose removal leaves no directed cycle | int | NP-hard | query | feedback_arc_number | Feedback, Karp |
| 248 | directed_dichromatic_number | Dichromatic number | Fewest colors with no one-colored directed cycle | int | NP-hard | query | dichromatic_number | Dichromatic |
| 249 | directed_treewidth | Directed treewidth | Treewidth analogue that is 0 for DAGs | int | NP-hard | - | - | DiWidth |
| 250 | directed_dag_width | DAG-width | Width of the best decomposition along a DAG | int | NP-hard | - | - | DiWidth |
| 251 | directed_kelly_width | Kelly-width | Related width with guarded, partitioned bags | int | NP-hard | - | - | DiWidth |
| 252 | weighted_min_spanning_tree | Minimum spanning tree weight | Least total weight that connects everything | real | P | query | min_spanning_tree_weight | Handbook |
| 253 | weighted_diameter | Weighted diameter | Largest shortest-path weight, with no negative cycle | real | P | query | weighted_diameter | Handbook |
| 254 | weighted_min_cut | Global minimum cut | Least weight that disconnects G, with nonnegative weights | real | P | query | global_min_cut | Handbook |
| 255 | weighted_max_matching | Maximum weight matching | Greatest total weight of a matching | real | P | query | max_weight_matching | Handbook |
| 256 | weighted_tsp_tour | Shortest Hamiltonian cycle | Least weight of a cycle through every vertex | real | NP-hard | query | shortest_hamiltonian_cycle | NPC |
| 257 | weighted_has_negative_cycle | Negative cycle | Some cycle, undirected and with no edge used twice, has negative total weight | bool | P | query | has_negative_cycle | Handbook |
| 258 | signed_is_balanced | Balanced | Every cycle has an even number of negative edges | bool | P | query | is_balanced | Signed |
| 259 | signed_unbalanced_triangles | Unbalanced triangles | Triangles with an odd number of negative edges | int | P | query | num_unbalanced_triangles | Signed |
| 260 | signed_frustration_index | Frustration index | Fewest edges whose removal gives balance | int | NP-hard | query | frustration_index | Signed |
| 261 | signed_frustration_number | Frustration number | Fewest vertices whose removal gives balance | int | NP-hard | query | frustration_number | Signed |
| 262 | signed_chromatic_number | Signed chromatic number | Fewest colors when negative edges forbid opposite colors; several versions exist | int | NP-hard | - | - | SignedColor |
| 263 | edgecolored_num_colors | Colors used | Number of different edge colors | int | P | query | num_colors_used | Rainbow |
| 264 | edgecolored_mono_triangles | One-colored triangles | Triangles whose edges share a color | int | P | query | num_monochromatic_triangles | Ramsey |
| 265 | edgecolored_is_rainbow_connected | Rainbow connected | Every pair has a path without repeated colors | bool | NP-hard | query | is_rainbow_connected | Rainbow |
| 266 | multigraph_max_multiplicity | Multiplicity μ | Most parallel edges between two vertices | int | P | query | max_multiplicity | Diestel |
| 267 | multigraph_num_loops | Loops | Number of edges from a vertex to itself | int | P | query | num_loops | Diestel |
| 268 | hypergraph_rank | Rank | Largest hyperedge; equal to the smallest when uniform | int | P | query | rank, corank | Hyper |
| 269 | hypergraph_max_degree | Maximum degree | Most hyperedges at one vertex | int | P | query | max_degree | Hyper |
| 270 | hypergraph_transversal_number | Transversal number τ | Fewest vertices that meet every hyperedge | int | NP-hard | query | transversal_number | Hyper, Karp |
| 271 | hypergraph_matching_number | Matching number ν | Most pairwise disjoint hyperedges | int | NP-hard | query | matching_number | Hyper, Karp |
| 272 | hypergraph_chromatic_number | Weak chromatic number | Fewest colors with no one-colored hyperedge of two or more vertices | int | NP-hard | query | weak_chromatic_number | Hyper |
| 273 | hypergraph_ghw | Generalized hypertree width | Least, over tree decompositions, of the most hyperedges needed to cover one bag | int | NP-hard | - | - | HyperWidth |
| 274 | hypergraph_fhw | Fractional hypertree width | As above, with fractional covers | real | NP-hard | - | - | HyperWidth |
| 275 | temporal_lifetime | Lifetime | Number of time steps from first to last edge | int | P | query | lifetime | Temporal |
| 276 | temporal_diameter | Temporal diameter | Earliest time by which every vertex can be reached from every other by edges at increasing times, starting at time 1 | int | P | query | temporal_diameter | Temporal |
| 277 | temporal_max_matching | Temporal matching number | Largest matching whose edges all use different time steps | int | NP-hard | query | temporal_matching_number | Temporal |

## Appendix B: references

Each key points to a place that defines or surveys the parameter. Costs come from these sources or are standard results.

| key | source | link |
|---|---|---|
| Arboretum | Bodlaender, A partial k-arboretum of graphs with bounded treewidth, 1998 | <https://dspace.library.uu.nl/handle/1874/18312> |
| Automorphism | Wikipedia, Graph automorphism | <https://en.wikipedia.org/wiki/Graph_automorphism> |
| Book | Wikipedia, Book embedding | <https://en.wikipedia.org/wiki/Book_embedding> |
| Boxicity | Wikipedia, Boxicity | <https://en.wikipedia.org/wiki/Boxicity> |
| Branch | Wikipedia, Branch-decomposition | <https://en.wikipedia.org/wiki/Branch-decomposition> |
| Burning | Bonato, A survey of graph burning | <https://arxiv.org/abs/2009.10642v1> |
| Chemical | Bonte, Devillez, Dusollier, Hertz and Mélot, Extremal chemical graphs of maximum degree at most 3 for 33 degree-based topological indices, 2025 | <https://arxiv.org/abs/2501.02246> |
| Circular | On the complexity of the circular chromatic number | <https://arxiv.org/pdf/cs/0701007> |
| CliqueWidth | Wikipedia, Clique-width | <https://en.wikipedia.org/wiki/Clique-width> |
| Colin | Wikipedia, Colin de Verdière graph invariant | <https://en.wikipedia.org/wiki/Colin_de_Verdi%C3%A8re_graph_invariant> |
| Cops | Wikipedia, Cop number | <https://en.wikipedia.org/wiki/Cop_number> |
| Costa | Costa, Rodrigues, Travieso and Villas Boas, Characterization of complex networks: a survey of measurements | <https://arxiv.org/abs/cond-mat/0505185> |
| Crossing | Schaefer, The graph crossing number and its variants: a survey | <https://www.combinatorics.org/DS21> |
| Cutwidth | Wikipedia, Cutwidth | <https://en.wikipedia.org/wiki/Cutwidth> |
| Dichromatic | Acyclic coloring of special digraphs | <https://arxiv.org/pdf/2006.13911> |
| Diestel | Diestel, Graph Theory | <https://link.springer.com/book/10.1007/978-3-662-70107-2> |
| Digraphs | Bang-Jensen and Gutin, Digraphs: Theory, Algorithms and Applications | <https://link.springer.com/book/9781848009974> |
| Distinguishing | Tymoczko, Distinguishing numbers for graphs and groups | <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v11i1r63> |
| DiWidth | Approximation algorithms for digraph width parameters | <https://arxiv.org/pdf/1107.4824> |
| Domatic | Wikipedia, Domatic number | <https://en.wikipedia.org/wiki/Domatic_number> |
| Domination | Fundamental dominations in graphs | <https://arxiv.org/pdf/0808.4022> |
| DomVar | Variants of the domination number for flower snarks | <https://arxiv.org/pdf/2110.01838> |
| Expander | Hoory, Linial and Wigderson, Expander graphs and their applications, 2006 | <https://www.doi.org/10.1090/S0273-0979-06-01126-8> |
| Feedback | Wikipedia, Feedback arc set | <https://en.wikipedia.org/wiki/Feedback_arc_set> |
| Fixing | Fixing numbers of graphs and groups | <https://arxiv.org/pdf/1807.04372.pdf> |
| Flow | Wikipedia, Nowhere-zero flow | <https://en.wikipedia.org/wiki/Nowhere-zero_flow> |
| Forcing | Computational approaches for zero forcing | <https://ar5iv.labs.arxiv.org/html/1704.02065> |
| Fractional | Scheinerman and Ullman, Fractional Graph Theory | <https://www.ams.jhu.edu/ers/wp-content/uploads/2015/12/fgt.pdf> |
| Game | Hardness of some variants of the graph coloring game | <https://arxiv.org/pdf/1911.10363> |
| Genus | Wikipedia, Graph genus | <https://en.wikipedia.org/wiki/Graph_genus> |
| Geodetic | On the geodetic and the hull numbers in strong product graphs | <https://arxiv.org/pdf/0912.3136> |
| GP | Wikipedia, Graph property | <https://en.wikipedia.org/wiki/Graph_property> |
| Hadwiger | Wikipedia, Hadwiger number | <https://en.wikipedia.org/wiki/Hadwiger_number> |
| Handbook | Gross, Yellen and Zhang (editors), Handbook of Graph Theory, 2nd edition | <https://www.routledge.com/Handbook-of-Graph-Theory-Second-Edition/Gross-Yellen-Zhang/9781439880180> |
| HoG | House of Graphs 2.0: a database of interesting graphs and more | <https://arxiv.org/pdf/2210.17253> |
| HOPS | Blažej, Hierarchy of Parameters | <https://vaclavblazej.github.io/parameters/html/> |
| Hull | The geodetic hull number is hard for chordal graphs | <https://arxiv.org/pdf/1704.02242> |
| Hyper | Bretto, Hypergraph Theory: An Introduction | <https://math.ucdavis.edu/~saito/data/tensor/bretto_hypergraph-theory.pdf> |
| HyperWidth | General and fractional hypertree decompositions: hard and easy cases | <https://arxiv.org/pdf/1611.01090> |
| ISGCI | Information System on Graph Classes and their Inclusions | <https://graphclasses.org/> |
| Karp | Wikipedia, Karp's 21 NP-complete problems | <https://en.wikipedia.org/wiki/Karp%27s_21_NP-complete_problems> |
| Labeling | Gallian, A dynamic survey of graph labeling | <https://www.combinatorics.org/files/Surveys/ds6/ds6v22-2019.pdf> |
| Limits | Lovász and Szegedy, Limits of dense graph sequences | <https://arxiv.org/abs/math/0408173> |
| Metric | Metric dimension related parameters in graphs: a survey on combinatorial, computational and applied results | <https://arxiv.org/pdf/2107.04877> |
| MimWidth | On the hardness of recognizing graphs of small mim-width and its variants | <https://arxiv.org/html/2512.06186v1> |
| MinRank | Fallat and Hogben, Variants on the minimum rank problem: a survey II | <https://arxiv.org/pdf/1102.5142> |
| Modularity | Brandes and others, On modularity clustering | <https://arxiv.org/abs/physics/0608255> |
| NPC | Wikipedia, List of NP-complete problems, after Garey and Johnson | <https://en.wikipedia.org/wiki/List_of_NP-complete_problems> |
| Pebbling | Milans and Clark, The complexity of graph pebbling | <https://arxiv.org/abs/math/0503698> |
| Perfect | Wikipedia, Perfect graph | <https://en.wikipedia.org/wiki/Perfect_graph> |
| Queue | Wikipedia, Queue number | <https://en.wikipedia.org/wiki/Queue_number> |
| Rainbow | Li and Sun, Rainbow connections of graphs: a survey | <https://arxiv.org/pdf/1101.5747> |
| Ramsey | Radziszowski, Small Ramsey numbers | <https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS1> |
| RankWidth | Oum, Rank-width: algorithmic and structural results | <https://arxiv.org/pdf/1601.03800> |
| Signed | Wikipedia, Signed graph | <https://en.wikipedia.org/wiki/Signed_graph> |
| SignedColor | Steffen and Vogel, Concepts of signed graph coloring | <https://arxiv.org/pdf/1909.09381> |
| Spectra | Brouwer and Haemers, Spectra of Graphs | <https://link.springer.com/book/9781461419389> |
| Squares | Cranston, Coloring, list coloring, and painting squares of graphs | <https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds25/pdf/> |
| Temporal | Michail, An introduction to temporal graphs: an algorithmic perspective | <https://arxiv.org/pdf/1503.00278> |
| Theta | Knuth, The sandwich theorem; Wikipedia, Shannon capacity of a graph | <https://arxiv.org/pdf/math/9312214> <https://en.wikipedia.org/wiki/Shannon_capacity_of_a_graph> |
| Thickness | Wikipedia, Thickness (graph theory) | <https://en.wikipedia.org/wiki/Thickness_(graph_theory)> |
| Total | Total colourings: a survey | <https://arxiv.org/pdf/1812.05833> |
| Tough | Bauer, Broersma and Schmeichel, Toughness in graphs: a survey; Wikipedia, Graph toughness | <https://link.springer.com/article/10.1007/s00373-006-0649-0> <https://en.wikipedia.org/wiki/Graph_toughness> |
| Treedepth | Wikipedia, Tree-depth | <https://en.wikipedia.org/wiki/Tree-depth> |
| Turan | Füredi and Simonovits, The history of degenerate (bipartite) extremal graph problems | <https://arxiv.org/pdf/1306.5167> |
| Tutte1 | Ellis-Monaghan and Merino, Graph polynomials and their applications I: the Tutte polynomial | <https://arxiv.org/abs/0803.3079> |
| Tutte2 | Ellis-Monaghan and Merino, Graph polynomials and their applications II: interrelations and interpretations | <https://arxiv.org/abs/0806.4699> |
| Tuza | Chapuy, DeVos, McDonald, Mohar and Scheide, Packing triangles in weighted graphs | <https://arxiv.org/abs/1012.0372> |
| TwinWidth | Deciding twin-width at most 4 is NP-complete | <https://arxiv.org/pdf/2112.08953> |
