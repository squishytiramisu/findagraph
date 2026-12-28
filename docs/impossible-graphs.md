# Impossible graphs: parameter values that no graph has

This page lists 212 facts of the form "no graph has these parameter values", each with the theorem or argument behind it. Part 1 covers single parameters; Part 2 covers combinations. It is the companion of the [parameter catalog](graph-parameters.md), whose permanent numbers identify the parameters in Appendix A.

All graphs here are finite and simple: undirected, without loops or parallel edges. The list is a selection of well-known results, not a complete one, and it cannot be: deciding which combinations of parameters are possible contains open problems such as the existence of a 57-regular graph with diameter 2 and girth 5.

## Reading the tables

- Every row completes the sentence **"No graph has …"**. Conditions separated by commas hold together; "or" separates claims that are impossible on their own.
- **Source** is *Proof given* when the "Because" cell contains the argument, or cites another row or a standard fact for it. Otherwise it is a key of Appendix B.
- *n* and *m* are the numbers of vertices and edges, δ and Δ the minimum and maximum degree, κ and λ the vertex and edge connectivity, ω and α the clique and independence number, χ and χ′ the chromatic number and index, ν and τ the matching and vertex cover number, ρ the edge cover number, γ the domination number, and Ḡ the complement of G.
- λ₁ ≥ … ≥ λₙ are the adjacency eigenvalues and 0 = μ₁ ≤ … ≤ μₙ the Laplacian ones. M₁, M₂ and F are the two Zagreb indices and the forgotten index.

## Part 1: single parameters

These values never occur, whatever the other parameters are. "(connected)" means that the value is only ruled out for connected graphs.

| # | No graph has … | Because | Source |
|---|---|---|---|
| 1 | An odd degree sum | Handshake lemma: every edge adds 2. So the number of odd-degree vertices is even. | Proof given |
| 2 | A degree sequence with no repeated value (n ≥ 2) | The n values would be 0, …, n−1, but a vertex joined to all others excludes a vertex joined to none. | Proof given |
| 3 | A degree sequence d₁ ≥ … ≥ dₙ with an odd sum, or with d₁ + … + dₖ > k(k−1) + Σ_{i>k} min(dᵢ, k) for some k | Erdős–Gallai theorem. These are the only obstructions: every other sequence of nonnegative integers is the degree sequence of a graph. | ErdosGallai |
| 4 | Girth 1 or 2 | A loop or a double edge would be needed. | Proof given |
| 5 | Exactly 2 spanning trees | Two spanning trees force a cycle; it has k ≥ 3 edges, and a connected graph with a k-cycle has at least k spanning trees. | Proof given |
| 6 | An odd first Zagreb, forgotten, hyper-Zagreb or Albertson index | d², d³ and d have the same parity, so the first two match the degree sum. Over edges, (dᵤ + dᵥ)² and \|dᵤ − dᵥ\| have the parity of dᵤ + dᵥ, whose sum is the first Zagreb index. | Proof given |
| 7 | Wiener index 2 or 5 (connected) | Every other positive integer is the Wiener index of a connected graph. | InverseWiener |
| 8 | A non-integer rational adjacency or Laplacian eigenvalue | Eigenvalues are roots of a monic polynomial with integer coefficients. This covers the spectral radius and the algebraic connectivity. | Proof given |
| 9 | A spectral radius strictly between 0 and 1, between 1 and √2, or anywhere below 2 except at 2cos(π/h) with an integer h ≥ 2 | Smith's theorem: the connected graphs with spectral radius below 2 are the Dynkin diagrams A, D and E. | Smith |
| 10 | A smallest eigenvalue strictly between −1 and 0, or between −√2 and −1 | An edge gives an eigenvalue ≤ −1. If a component is not complete, it has an induced 3-vertex path, whose smallest eigenvalue is −√2; interlacing does the rest. | Proof given |
| 11 | A negative second eigenvalue other than −1 (n ≥ 2) | Two non-adjacent vertices force λ₂ ≥ 0 by interlacing. Without them the graph is complete and λ₂ = −1. | Proof given |
| 12 | A largest Laplacian eigenvalue strictly between 0 and 2, or between 2 and 3 | Adding edges never lowers μₙ, and a star with Δ edges has μₙ = Δ + 1. If Δ = 1, every component is K₁ or K₂ and μₙ = 2. | Proof given |
| 13 | A graph energy that is an odd integer, or a non-integer rational | Bapat and Pati: a rational energy is an even integer. | BapatPati |
| 14 | A graph energy equal to the square root of an odd integer | Pirzada and Gutman. | PirzadaGutman |
| 15 | A Shannon capacity or Lovász theta strictly between 1 and 2 | Two non-adjacent vertices already give 2; without them the graph is complete and both are 1. | Proof given |
| 16 | A fractional or circular chromatic number strictly between 1 and 2 | One edge already needs 2. Every rational p/q ≥ 2 occurs: join i and j in Z_p when they are at least q apart around the circle. This graph is vertex-transitive with α = q, so both numbers equal p/q. | Proof given |
| 17 | A finite flow number of 7 or more | Seymour's 6-flow theorem: every bridgeless graph has a nowhere-zero 6-flow, and a graph with a bridge has none for any k. Tutte's 5-flow conjecture would also exclude 6. | Seymour |
| 18 | First Zagreb index 4 or 8 (connected) | Every other positive even number occurs. M₁ ≥ 4m²/n and n ≤ m + 1 give M₁ > 8 for m ≥ 4, which leaves graphs with at most 3 edges. | InverseZagreb |
| 19 | Second Zagreb index 2, 3, 5, 6, 7, 10, 11, 13, 15 or 17 (connected) | M₂ ≥ M₁ − m, since ab ≥ a + b − 1. With M₁ ≥ 4m²/(m+1) this gives M₂ > 17 for m ≥ 8, which leaves a finite check. The source states that exactly ten values are missing. | InverseZagreb |

### Parameters with no gaps

For these, every value in the stated range occurs, so a value alone is never impossible.

| Parameter | Range | Graphs that reach every value |
|---|---|---|
| Minimum and maximum degree, degeneracy, κ, λ, treewidth, pathwidth | 0, 1, 2, … | Complete graph on k + 1 vertices |
| ω, χ, Hadwiger number | 1, 2, 3, … | Complete graph on k vertices |
| α, γ, number of components | 1, 2, 3, … | k isolated vertices |
| Size, ν, τ | 0, 1, 2, … | k disjoint edges |
| Diameter; radius | 0, 1, 2, … | Path with k edges; path with 2k edges |
| Girth, circumference | 3, 4, 5, … | Cycle of length k |
| Triangles | 0, 1, 2, … | k disjoint triangles |
| Genus, crossing number | 0, 1, 2, … | k disjoint copies of K₅ |
| Automorphism group | Every finite group | Frucht's theorem [Frucht] |
| Adjacency eigenvalue | Every algebraic integer whose conjugates are all real | Some tree has it [Salez] |

## Part 2: combinations

### 2.1 Size, order and degrees

| # | No graph has … | Because | Source |
|---|---|---|---|
| 20 | m > n(n−1)/2 | Each pair of vertices is joined at most once. | Proof given |
| 21 | k-regular with n·k odd, or with k ≥ n | The degree sum n·k is even, and a vertex has at most n−1 neighbors. Otherwise a k-regular graph on n vertices exists. | Proof given |
| 22 | m < n − c, where c is the number of components | Each edge merges at most two components. For c = 1: a connected graph has m ≥ n − 1. | Proof given |
| 23 | m > (n−c)(n−c+1)/2, where c is the number of components | Most edges appear when all components but one are single vertices. | Proof given |
| 24 | δ > 2m/n or Δ < 2m/n | The mean lies between the minimum and the maximum. | Proof given |
| 25 | Δ − δ > n − 2 (n ≥ 2) | Degrees n−1 and 0 cannot occur together. | Proof given |
| 26 | Exactly n − 1 universal vertices (n ≥ 2) | If n−1 vertices are joined to everything, so is the last one. | Proof given |
| 27 | m > dn − d(d+1)/2, where d is the degeneracy | Remove vertices one at a time, each with at most d neighbors left; the last d vertices span at most d(d−1)/2 edges. | Proof given |
| 28 | m > a(n − 1), where a is the arboricity (n ≥ 1) | Each forest has at most n − 1 edges. Nash-Williams: G splits into a forests exactly when every subgraph satisfies this bound. | NashWilliams |
| 29 | A tree with fewer than Δ leaves | Each branch at a vertex of degree Δ ends in a leaf. | Proof given |
| 30 | M₁ < 4m²/n, where M₁ is the first Zagreb index | Cauchy–Schwarz on the degrees; equality exactly for regular graphs. | Proof given |
| 31 | M₁ > m(2m/(n−1) + n − 2) (n ≥ 2) | De Caen's bound. | DeCaen |

### 2.2 Distance and cycles

| # | No graph has … | Because | Source |
|---|---|---|---|
| 32 | Connected with diameter > 2 · radius, or radius > diameter | Go through a center: d(u, v) ≤ d(u, c) + d(c, v). | Proof given |
| 33 | Connected with a cycle and girth > 2 · diameter + 1 | On a shortest cycle of length 2D + 2 or more, opposite vertices would have a shortcut closing a shorter cycle. | Proof given |
| 34 | A graph and its complement both disconnected | Vertices in different components are adjacent in the complement, and two in the same component have a common neighbor there. | Proof given |
| 35 | Diameter D ≥ 1 with m > D + (n−D−1)(n−D+4)/2 | Ore's theorem on the size of graphs of given diameter. | OreDiameter |
| 36 | Connected, δ ≥ 2, with diameter > 3n/(δ+1) − 1 | Every third layer of a breadth-first search, together with its two neighboring layers, has at least δ + 1 vertices. | EPPT |
| 37 | n < κ(D−1) + 2, where D ≥ 1 is the diameter | Each of the D−1 inner distance layers between two farthest vertices separates them, so it has at least κ vertices. | Proof given |
| 38 | Δ ≥ 3 and diameter D with n > 1 + Δ((Δ−1)ᴰ − 1)/(Δ−2) | Moore bound: at most Δ(Δ−1)ⁱ⁻¹ vertices lie at distance i. For D = 2 this is n > Δ² + 1. | Proof given |
| 39 | δ ≥ 3 and girth 2r+1 with n < 1 + δ((δ−1)ʳ − 1)/(δ−2), or girth 2r with n < 2((δ−1)ʳ − 1)/(δ−2) | Moore bound for girth: growing a tree from a vertex or an edge repeats no vertex. For girth 5 this is n < δ² + 1. | Proof given |
| 40 | Diameter 2, girth 5 and Δ other than 2, 3, 7 or 57 | Hoffman–Singleton theorem. The cases 2, 3 and 7 are the 5-cycle, the Petersen graph and the Hoffman–Singleton graph; 57 is open. | HoffmanSingleton |
| 41 | Diameter D ≥ 3, girth 2D+1 and δ ≥ 3 | Bannai–Ito and Damerell: past diameter 2, the only Moore graphs are odd cycles. | Damerell |
| 42 | Bipartite with diameter D, girth 2D and δ ≥ 3, unless D is 2, 3, 4, 6 or 8; for D = 8, also not regular | Feit–Higman theorem on generalized polygons. | FeitHigman |
| 43 | Diameter 2 with n = Δ², except the 4-cycle | Erdős, Fajtlowicz and Hoffman: one below the Moore bound is not reached either. | EFH |
| 44 | Cubic with girth at least 5, 6, 7, 8, 9, 10, 11 or 12 and fewer than 10, 14, 24, 30, 58, 70, 112 or 126 vertices, respectively | Orders of the cubic cages. Those for girth 9 and 11 were settled by computer. | Cages |
| 45 | 4-, 5-, 6- or 7-regular with girth at least 5 and fewer than 19, 30, 40 or 50 vertices, respectively | Orders of the girth-5 cages. | Cages |
| 46 | m > c(n−1)/2, where c ≥ 3 is the circumference | Erdős–Gallai theorem on cycles. | ErdosGallaiPaths |
| 47 | m > pn/2, where p is the number of edges in a longest path | Erdős–Gallai theorem on paths. | ErdosGallaiPaths |
| 48 | 2-connected with circumference < min(n, 2δ) | Dirac's theorem on long cycles. | DiracCycles |
| 49 | Connected with Wiener index < n(n−1) − m or > (n³ − n)/6 | Adjacent pairs are at distance 1 and all others at 2 or more. For the upper bound, reached by the path, remove a non-cut vertex: its distances add up to at most 1 + 2 + … + (n−1). Then use induction. | Proof given |
| 50 | A tree whose Wiener index is one of 2, 3, 5, 6, 7, 8, 11, 12, 13, 14, 15, 17, 19, 21, 22, 23, 24, 26, 27, 30, 33, 34, 37, 38, 39, 41, 43, 45, 47, 51, 53, 55, 60, 61, 69, 73, 77, 78, 83, 85, 87, 89, 91, 99, 101, 106, 113, 147, 159 | Wagner; Wang and Yu. These 49 numbers are the only exceptions. | InverseWienerTrees |

### 2.3 Connectivity

| # | No graph has … | Because | Source |
|---|---|---|---|
| 51 | κ > λ or λ > δ (n ≥ 2) | Whitney. The edges at a vertex of least degree form a cut, so λ ≤ δ. For κ ≤ λ, take a smallest edge cut. If its two sides are completely joined, λ ≥ n − 1. Otherwise pick non-adjacent x and y on different sides and, from each cut edge, an end other than x and y: these at most λ vertices separate x from y. | Proof given |
| 52 | Not complete, with κ < 2δ + 2 − n | Two non-adjacent vertices share at least 2δ − (n − 2) neighbors, and every separating set contains them all. | Proof given |
| 53 | δ ≥ ⌊n/2⌋ and λ < δ (n ≥ 2) | Chartrand's theorem. | Chartrand |
| 54 | Diameter at most 2 and λ < δ (n ≥ 2) | Plesník's theorem. It implies Chartrand's, since δ ≥ ⌊n/2⌋ forces diameter at most 2. | Plesnik |
| 55 | Cubic with κ ≠ λ | Take a smallest vertex separator. Each of its vertices has a single edge into one of the two sides; cutting that edge at each vertex (toward the same side when two separator vertices are adjacent) disconnects the graph. | Proof given |
| 56 | A bridge and all degrees even | One side of the bridge would have an odd degree sum. | Proof given |
| 57 | Bipartite, k-regular with k ≥ 2, and a bridge | On one side of the bridge, counting edges from each color class gives ka − 1 = kb. | Proof given |
| 58 | k-regular with a bridge, unless k = 1, or k is odd and n ≥ 2k + 4 | A side of the bridge with s vertices has degree sum ks − 1, which is even, so k and s are odd. Since s ≥ k + 1, it has at least k + 2 vertices. | Proof given |
| 59 | Connected with exactly n − 2 bridges | If some edge is not a bridge, it lies on a cycle, and contracting that cycle's 3 or more vertices leaves at most n − 3 bridges. | Proof given |
| 60 | More than n − 2 cut vertices (n ≥ 2) | In a component with an edge, the two ends of a longest path are not cut vertices; in any other component, no vertex is. | Proof given |
| 61 | Not complete, with toughness > κ/2 | A smallest separator leaves at least two components. | Proof given |
| 62 | Algebraic connectivity μ₂ > κ, unless complete | Fiedler's theorem. | Fiedler |

### 2.4 Cliques, independence and coloring

| # | No graph has … | Because | Source |
|---|---|---|---|
| 63 | m > (1 − 1/ω) n²/2 | Turán's theorem, in terms of the clique number ω. Triangle-free gives Mantel's bound m ≤ n²/4. | TuranThm |
| 64 | Fewer than (4m/3n)(m − n²/4) triangles | Two adjacent vertices share at least dᵤ + dᵥ − n neighbors; sum over the edges and use M₁ ≥ 4m²/n. | Proof given |
| 65 | More than (√2/3) m^(3/2) triangles | The number of triangles is Σλᵢ³/6 ≤ λ₁ · 2m/6, and λ₁ ≤ √(2m). | Proof given |
| 66 | No 4-cycle, and m > n(1 + √(4n−3))/4 | Each pair of vertices has at most one common neighbor, so Σ d(d−1)/2 ≤ n(n−1)/2. | Proof given |
| 67 | ω < s, α < t and n ≥ R(s, t), where R(3,3) = 6, R(3,4) = 9, R(3,5) = 14, R(3,6) = 18, R(3,7) = 23, R(3,8) = 28, R(3,9) = 36, R(4,4) = 18, R(4,5) = 25 | Ramsey numbers. These are all the two-color clique values known exactly with s, t ≥ 3; the larger ones are computer results. | Ramsey |
| 68 | α < n²/(2m + n) | Caro–Wei: in a random order, the vertices that come before all their neighbors are independent, and there are Σ 1/(d+1) of them on average. By convexity this is at least n/(2m/n + 1). | Proof given |
| 69 | Triangle-free, Δ ≤ 3 and α < 5n/14 | Staton's theorem. The generalized Petersen graph P(7, 2) has α = 5 and n = 14, so the bound is reached. | Staton |
| 70 | α + τ ≠ n, or ν + ρ ≠ n with no isolated vertex | Gallai's identities. A set is independent exactly when its complement covers every edge. For ν + ρ: add one edge per unmatched vertex to a maximum matching; conversely, a smallest edge cover consists of n − ρ stars, and one edge from each is a matching. | Proof given |
| 71 | ω > χ | The vertices of a clique need different colors. | Proof given |
| 72 | α · χ < n | Each color class is independent. The same argument bounds the fractional chromatic number. | Proof given |
| 73 | χ > d + 1, where d is the degeneracy | Color greedily in a degeneracy order. Since d ≤ Δ, also χ ≤ Δ + 1. | Proof given |
| 74 | Connected with χ = Δ + 1, unless complete or an odd cycle | Brooks' theorem. | Brooks |
| 75 | m < χ(χ−1)/2 | In a coloring with χ colors, some edge joins each pair of colors. | Proof given |
| 76 | χ(G) + χ(Ḡ) < 2√n or > n + 1, or χ(G) · χ(Ḡ) < n or > ((n+1)/2)² | Nordhaus–Gaddum theorem. α(G) ≤ χ(Ḡ) gives the product ≥ n, and the sum follows. For the upper bounds, the degeneracies of G and Ḡ add to at most n − 1: two subgraphs with these minimum degrees share a vertex, or are disjoint and need d + 1 vertices each. | Proof given |
| 77 | Triangle-free with χ ≥ 4 and n < 11, or χ ≥ 5 and n < 22 | The Grötzsch graph is the smallest triangle-free graph with χ = 4; Jensen and Royle found the value 22 by computer. | TriangleFreeChi |
| 78 | No K₅ minor and χ ≥ 5, or no K₆ minor and χ ≥ 6 | Hadwiger's conjecture for 5 colors (Wagner, with the four color theorem) and 6 colors (Robertson, Seymour and Thomas). Beyond that it is open. | HadwigerSurvey |
| 79 | Perfect with α · ω < n | Lovász: a graph is perfect exactly when every induced subgraph H satisfies α(H) · ω(H) ≥ \|H\|. | PerfectGraph |
| 80 | Perfect with χ(Ḡ) ≠ α | Weak perfect graph theorem: the complement of a perfect graph is perfect. | PerfectGraph |
| 81 | χ′ < Δ or χ′ > Δ + 1 | Vizing's theorem. | EdgeColoring |
| 82 | Bipartite with χ′ ≠ Δ | Kőnig's edge-coloring theorem. | EdgeColoring |
| 83 | χ′ = Δ and m > Δ⌊n/2⌋ | Each color is a matching, with at most ⌊n/2⌋ edges. So a regular graph with an edge and odd n is class 2. | Proof given |
| 84 | Regular of degree k ≥ 2, class 1, and a bridge | Any two color classes together form disjoint cycles, so every edge lies on a cycle. | Proof given |

### 2.5 Matchings and domination

| # | No graph has … | Because | Source |
|---|---|---|---|
| 85 | Deficiency n − 2ν even with n odd, or odd with n even | A matching covers an even number of vertices. So a perfect matching needs even n. | Proof given |
| 86 | τ < ν or τ > 2ν | A cover needs one endpoint of each matching edge, and all endpoints of a maximal matching form a cover. | Proof given |
| 87 | Bipartite with τ ≠ ν | Kőnig's theorem. | Konig |
| 88 | Bipartite and k-regular with k ≥ 1, without a perfect matching | Hall's condition holds: k\|S\| edges leave S, and each neighbor receives at most k. So n is even. | Proof given |
| 89 | Cubic and bridgeless without a perfect matching | Petersen's theorem. | PetersenThm |
| 90 | k-regular with k ≥ 1, even n, λ ≥ k − 1 and no perfect matching | If an odd component left by removing S sent fewer than k edges to S, parity would allow at most k − 2 of them. So each sends at least k, and Tutte's condition follows. | Proof given |
| 91 | Connected and claw-free with even n and no perfect matching | Sumner; Las Vergnas. | ClawFree |
| 92 | γ < n/(Δ+1) or γ > n − Δ | A vertex dominates at most Δ + 1 vertices, and one of degree Δ replaces its Δ neighbors. | Proof given |
| 93 | δ ≥ 1 and γ > n/2 | Ore: the complement of a minimal dominating set also dominates. | Proof given |
| 94 | Connected, δ ≥ 2, n ≥ 8 and γ > 2n/5 | McCuaig and Shepherd. There are exactly seven exceptions, all with n ≤ 7. | McCuaigShepherd |
| 95 | δ ≥ 3 and γ > 3n/8 | Reed's theorem. | ReedDomination |
| 96 | γ ≥ 2 and m > (n−γ)(n−γ+2)/2 | Vizing's bound. | VizingDomination |
| 97 | Connected with γ < (D+1)/3, where D is the diameter | A dominating vertex covers at most 3 vertices of a shortest path. | Proof given |
| 98 | γ > α, or γ > ν with no isolated vertex | A maximal independent set dominates. For ν, take from each edge of a maximum matching an end that has an unmatched neighbor, or either end if neither has one. Both ends cannot have different unmatched neighbors, or the matching could grow, so the chosen ends dominate. | Proof given |
| 99 | Δ ≥ 2 and a feedback vertex set of fewer than (m − n + 1)/(Δ − 1) vertices | Removing S deletes at most Δ\|S\| edges and leaves a forest, with at most n − \|S\| − 1 edges. | Proof given |
| 200 | No isolated vertex and γ_R < γ + γ_P, where γ_R is the Roman and γ_P the power domination number | Among the Roman dominating functions of least weight take one with the fewest 1s (Cockayne and others). The vertices of value 1 and 2 dominate. Those of value 2 alone observe everything: a vertex of value 1 has a neighbor of value 0, whose other neighbors all have value 0 or 2, so it is forced. | Proof given |
| 201 | Connected with n ≥ 2 and 2γ_R < γ + γ_c + 2, where γ_c is the connected domination number | With a vertices of value 1 and b of value 2 as in row 200, γ_R = a + 2b and γ ≤ a + b. Joining the b vertices of value 2 costs at most 2 vertices per step, plus a vertex of value 1 when a step passes through it; one more vertex for each remaining vertex of value 1 gives γ_c ≤ a + 3b − 2. | Proof given |
| 202 | γ_R > i + γ′, where i is the independent and γ′ the edge domination number | Take a smallest independent dominating set I and a smallest maximal matching M. Give 2 to the vertices of I on M and 1 to the others. Only edges of M without an end in I can still have undefended ends. By Kőnig's argument each of them can be repaired at a cost of 1: raise a vertex of I to 2, or give 2 to an end and 0 to a neighbor of it in I. | Proof given |
| 203 | im > γ′, or γ′ > im + f, where im is the induced matching number and f the feedback vertex number | One edge cannot meet two edges of an induced matching. In a forest, take the edge from the second to the third vertex of a longest path into the dominating set and the first edge into the induced matching, delete both of its ends' edges and repeat: so γ′ = im. Each vertex of a feedback vertex set adds at most one edge. | Proof given |
| 204 | No isolated vertex and γ_t > γ + im, where γ_t is the total domination number | Let D be a smallest dominating set. Match as many vertices s of D without a neighbor in D as possible to neighbors w, so that no s or w is adjacent to the w of another pair. These edges form an induced matching. Add the vertices w, and replace every unmatched s that has no neighbor among them by one of its neighbors. | Proof given |
| 205 | Connected with n ≥ 2 and γ_c > γ_R + im − 2 | Merge the vertices of value 2 into clusters with disjoint closed neighborhoods and join the clusters one at a time. A step that costs 2 vertices instead of 1 adds an edge to an induced matching, and a well-chosen first cluster gives one more edge or can be dropped. The details are in the Lean proof. | Proof given |
| 206 | γ_R < γ or γ_R > 2γ | The vertices of value 1 and 2 dominate. Conversely, give 2 to a smallest dominating set. | Proof given |
| 207 | An isolated vertex and 2ν = n | A matching does not cover an isolated vertex. | Proof given |
| 208 | n < c(δ + 1), where c is the number of components | Every component contains a vertex and its δ or more neighbors. | Proof given |
| 209 | An edge and α + γ ≥ n + c, where c is the number of components | The vertices outside a largest independent set, together with the isolated vertices, dominate. At least one component has an edge, so at most c − 1 vertices are isolated. | Proof given |
| 210 | An edge and γ ≥ ν + c, where c is the number of components | In the components with edges, ν vertices dominate (row 98). At most c − 1 vertices are isolated. | Proof given |
| 211 | ω = 2ν + 1 and Δ > 2ν | A clique with 2ν + 1 vertices has a matching with ν edges that misses any chosen vertex. An edge that leaves the clique at that vertex would make the matching larger, so the clique is a component. Every other component is a single vertex. | Proof given |
| 212 | γ = 1, ω ≤ 2 and ν ≥ 2 | The neighbors of a dominating vertex are pairwise non-adjacent, so the graph is a star. | Proof given |

### 2.6 Hamiltonicity and snarks

| # | No graph has … | Because | Source |
|---|---|---|---|
| 100 | n ≥ 3, δ ≥ n/2, and not Hamiltonian | Dirac's theorem. Ore: it is enough that every two non-adjacent vertices have degree sum at least n. | OreHamilton |
| 101 | n ≥ 3, m ≥ (n−1)(n−2)/2 + 2, and not Hamiltonian | Follows from Ore's theorem: non-adjacent u, v with dᵤ + dᵥ ≤ n − 1 leave at most (n−2)(n−3)/2 + n − 1 edges. | Proof given |
| 102 | n ≥ 3, α ≤ κ, and not Hamiltonian | Chvátal–Erdős theorem. If a longest cycle misses a component H of the rest, H has at least κ neighbors on the cycle; their successors together with a vertex of H would be κ + 1 independent vertices. | ChvatalErdos |
| 103 | 2-connected, k-regular with n ≤ 3k, and not Hamiltonian | Jackson's theorem. | JacksonHam |
| 104 | Planar, 4-connected, and not Hamiltonian | Tutte's theorem. | TuttePlanar |
| 105 | Planar, cubic, 3-connected, not Hamiltonian, and n < 38 | Holton and McKay; 38 vertices suffice. | HoltonMcKay |
| 106 | Hamiltonian with n ≥ 3 and toughness < 1; in particular with a cut vertex or a bridge | Removing s vertices from a cycle leaves at most s pieces. | Proof given |
| 107 | Hamiltonian with α > n/2, or bipartite and Hamiltonian with odd n | A cycle on n vertices has no independent set of more than n/2, and an odd cycle is not bipartite. | Proof given |
| 108 | Traceable with deficiency n − 2ν ≥ 2 | Every other edge of the path is a matching that misses at most one vertex. | Proof given |
| 109 | Hypohamiltonian with n < 10 or n ∈ {11, 12, 14, 17} | The Petersen graph is the smallest. Aldred, McKay and Wormald excluded 17, the last open case; every other order occurs. | Hypohamiltonian |
| 110 | Hamiltonian, cubic, and class 2 | The cycle has even length n; color it with two colors and the remaining perfect matching with the third. So no snark is Hamiltonian. | Proof given |
| 111 | A planar snark | Tait: a bridgeless cubic planar graph is 3-edge-colorable exactly when its faces can be 4-colored, so this follows from the four color theorem. | Snark |
| 112 | A snark of girth at least 5 with n < 18, except the Petersen graph | Here a snark is a bridgeless cubic class 2 graph; without the girth condition, every even order from 10 up occurs. | SnarkOrders |

### 2.7 Planarity and surfaces

| # | No graph has … | Because | Source |
|---|---|---|---|
| 113 | Planar with n ≥ 3 and m > 3n − 6; without triangles, m > 2n − 4; with finite girth g, m > g(n−2)/(g−2) | Euler's formula n − m + f ≥ 2, with every face bounded by at least g edges. | Proof given |
| 114 | Planar with δ ≥ 6; with δ ≥ 4 and no triangle; or with δ ≥ 3 and girth ≥ 6 | The edge bounds above, against 2m ≥ δn. So κ, λ and the degeneracy of a planar graph are at most 5. | Proof given |
| 115 | Planar with δ = 5 and n < 12 or n = 13 | The icosahedron is the smallest such graph. For n = 13 the edge count forces a triangulation with one vertex of degree 6 and twelve of degree 5; its dual would be a fullerene with 22 vertices, which does not exist. | Fullerene22 |
| 116 | Planar, 4-regular with n = 7, or 5-regular with n = 14 | The complement of a 4-regular graph on 7 vertices is a 7-cycle, or a triangle and a 4-cycle; neither complement is planar. The case n = 14 takes a longer argument. | PlanarRegular |
| 117 | A graph on n ≥ 9 vertices, planar together with its complement | Battle, Harary and Kodama; Tutte. For n ≥ 11 the edge count alone excludes it. | Biplanar |
| 118 | Planar with χ ≥ 5 | Four color theorem. | FourColor |
| 119 | Planar and triangle-free with χ ≥ 4 | Grötzsch's theorem. | Grotzsch |
| 120 | Planar with Δ ≥ 7 and class 2 | Vizing for Δ ≥ 8; Sanders and Zhao, and Zhang, for Δ = 7. Class 2 occurs for Δ from 2 to 5; Δ = 6 is open. | PlanarClass |
| 121 | Planar with list chromatic number ≥ 6 | Thomassen's theorem; 5 occurs. | PlanarChoose |
| 122 | Planar with acyclic chromatic number ≥ 6 | Borodin's theorem; 5 occurs. | PlanarAcyclic |
| 123 | Planar with cop number ≥ 4 | Aigner and Fromme; 3 occurs. | PlanarCops |
| 124 | Planar with book thickness ≥ 5 | Yannakakis; 4 occurs. | PlanarBook |
| 125 | Planar with boxicity ≥ 4 | Thomassen's theorem. | ThomassenBox |
| 126 | Planar with twin-width ≥ 9 | Hliněný and Jedelský; 7 occurs. | PlanarTwin |
| 127 | Outerplanar or series-parallel with n ≥ 2 and m > 2n − 3, with δ ≥ 3, or with χ ≥ 4 | These graphs have treewidth at most 2, so the bounds for treewidth in 2.8 apply with t = 2. | Proof given |
| 128 | Genus g with n ≥ 3 and m > 3n − 6 + 6g | Euler's formula on the surface: n − m + f ≥ 2 − 2g. | Proof given |
| 129 | Genus g ≥ 1 with χ > ⌊(7 + √(1 + 48g))/2⌋ | Heawood's bound: by Euler's formula, some vertex of a color-critical subgraph has small degree. Ringel and Youngs showed that the bound is reached. | Heawood |
| 130 | n ≥ 3 and crossing number < m − 3n + 6 | Remove one edge per crossing to get a planar graph. Skewness obeys the same bound. | Proof given |
| 131 | m > 7n and crossing number < m³/(29n²) | Crossing lemma, with Ackerman's constant 29. | CrossingLemma |
| 132 | n ≥ 3 and m > t(3n − 6), where t is the thickness | Each of the t planar layers has at most 3n − 6 edges. | Proof given |
| 133 | n ≥ 2 and boxicity > n/2 | Roberts' theorem; reached by the complement of a perfect matching. | Roberts |

### 2.8 Widths and processes

| # | No graph has … | Because | Source |
|---|---|---|---|
| 134 | Degeneracy > treewidth, treewidth > pathwidth, or pathwidth > treedepth − 1 | In a tree decomposition of width t, some vertex lies only in one bag, so it has at most t neighbors. A path decomposition is a tree decomposition, and the root-to-leaf paths of an elimination forest are the bags of a path decomposition. | Proof given |
| 135 | ω > t + 1, χ > t + 1, or m > tn − t(t+1)/2, where t is the treewidth | The degeneracy is at most t; for ω, a clique always lies in one bag. | Proof given |
| 136 | Hadwiger number > treewidth + 1 | Treewidth does not grow when taking minors, and K_k has treewidth k − 1. | Proof given |
| 137 | Pathwidth > bandwidth, or bandwidth < Δ/2 | Consecutive vertices of the best ordering give the bags. The neighbors of a vertex lie within distance b on its two sides. | Proof given |
| 138 | Branchwidth b ≥ 2 and treewidth t with b > t + 1 or t + 1 > ⌊3b/2⌋ | Robertson and Seymour. | BranchTW |
| 139 | Rank-width r and clique-width c with r > c or c > 2^(r+1) − 1 | Oum and Seymour. | RankWidthBounds |
| 140 | δ > Z or pathwidth > Z, where Z is the zero forcing number | The first force needs a colored vertex with all neighbors but one colored. For pathwidth, follow the Z chains of forces: the newest vertex of every chain, plus the vertex forced next, form bags of Z + 1 vertices. | Proof given |
| 141 | Minimum rank < n − Z | A null vector that vanishes on a zero forcing set is zero, so the nullity is at most Z. | Proof given |
| 142 | Girth ≥ 5 and cop number < δ | Aigner and Fromme: no cop can guard two neighbors of the robber's vertex. | CopGirth |
| 143 | Connected with cop number ≥ 3 and n < 10 | Baird and others: the Petersen graph is the unique smallest. | CopOrder |

### 2.9 Eigenvalues

| # | No graph has … | Because | Source |
|---|---|---|---|
| 144 | λ₁ < 2m/n, λ₁ < √Δ, or λ₁ > Δ | Test the vector of ones and the star at a vertex of degree Δ; no row of A sums to more than Δ. With M₁ the first Zagreb index, also λ₁ ≥ √(M₁/n). | Proof given |
| 145 | λ₁ > (√(8m+1) − 1)/2 | Stanley's bound; equality exactly for a complete graph, plus isolated vertices. | StanleyBound |
| 146 | No isolated vertex and λ₁ > √(2m − n + 1) | Hong's bound. | HongBound |
| 147 | λ₁² > 2m(1 − 1/ω) | Nikiforov's theorem. Triangle-free gives λ₁ ≤ √m, and with λ₁ ≥ 2m/n it implies Turán's bound. | NikiforovSurvey |
| 148 | ω < n/(n − λ₁) | Wilf's clique bound. | WilfClique |
| 149 | χ > λ₁ + 1 | Wilf's coloring bound: a subgraph with δ ≥ χ − 1 exists, and λ₁ is at least its average degree. | Proof given |
| 150 | An edge and χ < 1 − λ₁/λₙ | Hoffman's coloring bound. | HoffmanChi |
| 151 | An edge and χ < 1 + max(n⁺/n⁻, n⁻/n⁺), with n⁺ and n⁻ the numbers of positive and negative eigenvalues | Elphick and Wocjan. | ElphickWocjan |
| 152 | α > n⁰ + min(n⁺, n⁻), with n⁰ the nullity | Cvetković's inertia bound: an independent set gives a zero submatrix, and interlacing limits its size. | Proof given |
| 153 | k-regular with k ≥ 1 and α > −nλₙ/(k − λₙ) | Hoffman's ratio bound. | HoffmanRatio |
| 154 | Bipartite without a symmetric spectrum, or the reverse; or connected, not bipartite, with λₙ = −λ₁ | Changing signs on one side maps λ to −λ. In the other direction, a symmetric spectrum has Σλᵢᵏ = 0 for every odd k, so there is no closed walk of odd length. | Proof given |
| 155 | Connected with diameter D and at most D distinct eigenvalues | The powers I, A, …, Aᴰ are linearly independent, since Aⁱ is the first to be nonzero at some pair at distance i. | Proof given |
| 156 | Connected and regular with exactly 3 distinct eigenvalues, and not strongly regular; or strongly regular, connected, with another number of them | A² is a combination of A, I and the all-ones matrix J. | Proof given |
| 157 | Nullity n − 1 | A symmetric matrix with zero diagonal and an edge has a 2 × 2 minor equal to −1, so its rank is not 1. | Proof given |
| 158 | Laplacian: μ₂ > nδ/(n−1), μₙ > n, μₙ > max(dᵤ + dᵥ) over edges, or, with an edge, μₙ < Δ + 1 | For μ₂, test the vector that is 1 at a vertex of least degree, minus its mean (Fiedler). μₙ ≤ n because the complement has eigenvalues n − μᵢ. The degree bound is due to Anderson and Morley, so μₙ ≤ 2Δ; the star gives the last one. | LaplacianSurvey |
| 159 | Connected with μ₂ < 4/(nD), where D is the diameter | McKay; proof in Mohar. | McKayDiameter |
| 160 | Cheeger constant h < μ₂/2 or h > √(2Δμ₂) (n ≥ 2) | Mohar's discrete Cheeger inequalities. | Cheeger |
| 161 | Connected and k-regular with diameter D ≥ 4 and λ₂ < 2√(k−1) − (2√(k−1) − 1)/(⌊D/2⌋ − 1) | Alon–Boppana bound, in Nilli's form. So for fixed k and any ε > 0, only finitely many k-regular graphs have λ₂ < 2√(k−1) − ε. | AlonBoppana |
| 162 | Energy < 2√m, > √(2mn), or > n(1 + √n)/2 | McClelland for the second, Koolen and Moulton for the third. For the first, the eigenvalues sum to 0, so the energy squared is at least 2Σλᵢ² = 4m. | EnergyBounds |
| 163 | Estrada index < √(n² + 4m) | De la Peña, Gutman and Rada. | EstradaBounds |
| 164 | Connected and cubic with only integer eigenvalues, unless n ∈ {4, 6, 8, 10, 12, 20, 24, 30} | Bussemaker and Cvetković; Schwenk. There are exactly 13 such graphs. | IntegralCubic |
| 165 | Connected with Kirchhoff index > Wiener index or < n − 1 | Resistance is at most distance. For the lower bound, the index is n Σ 1/μᵢ over the n − 1 nonzero eigenvalues, whose sum is 2m ≤ n(n−1). | Proof given |
| 166 | More than nⁿ⁻² spanning trees, or more than (1/n)(2m/(n−1))ⁿ⁻¹ (n ≥ 2) | Cayley's formula for the complete graph; the second is the matrix-tree theorem with the inequality of means. | Proof given |
| 167 | Every two vertices have exactly one common neighbor, and no vertex is universal | Friendship theorem (Erdős, Rényi and Sós): only triangles sharing one vertex remain. For n > 3 no such graph is regular. | Friendship |
| 168 | Connected with μ₂ < 2λ(1 − cos(π/n)), where λ is the edge connectivity (n ≥ 2) | Fiedler's lower bound; the path shows that it is sharp. | Fiedler |

### 2.10 Strongly regular and distance-regular graphs

srg(n, k, a, c) denotes a k-regular graph on n vertices in which adjacent vertices have a common neighbors and non-adjacent vertices have c, with 0 < c < k < n − 1. Its eigenvalues are k > r > s.

| # | No graph has … | Because | Source |
|---|---|---|---|
| 169 | k(k − a − 1) ≠ (n − k − 1)c | Count the edges between the neighbors and the non-neighbors of a vertex. | Proof given |
| 170 | ((n−1) ∓ (2k + (n−1)(a−c))/√((a−c)² + 4(k−c)))/2 not both nonnegative integers | They are the multiplicities of the two eigenvalues other than k. | Proof given |
| 171 | 2k + (n−1)(a−c) = 0 (a conference graph) with n not a sum of two squares | Then n ≡ 1 mod 4 as well. For example, n = 21 and n = 33 are impossible. | SRG |
| 172 | With eigenvalues k > r > s: (r+1)(k + r + 2rs) > (k + r)(s+1)² or (s+1)(k + s + 2rs) > (k + s)(r+1)² | Krein conditions. | SRG |
| 173 | n > f(f+3)/2, where f > 1 is the multiplicity of r or s | Absolute bound (Delsarte, Goethals and Seidel), for a connected graph with connected complement. | SRG |
| 174 | srg(49, 16, 3, 6), srg(57, 14, 1, 4), srg(75, 32, 10, 16), srg(76, 30, 8, 14) and srg(95, 40, 12, 20) | Each passes all the tests above and was excluded separately, some by computer. | SRGcases |
| 175 | Connected, cubic and distance-regular, unless n ∈ {4, 6, 8, 10, 14, 18, 20, 28, 30, 90, 102, 126} | Biggs, Boshier and Shawe-Taylor. There are exactly 13 such graphs. | DRGCubic |

### 2.11 Symmetry

| # | No graph has … | Because | Source |
|---|---|---|---|
| 176 | Self-complementary with n ≡ 2 or 3 (mod 4), or m ≠ n(n−1)/4 | The graph and its complement share the n(n−1)/2 pairs equally. | Proof given |
| 177 | Self-complementary, n ≥ 2, disconnected or with a diameter other than 2 or 3 | One of a graph and its complement is connected, and diameter ≥ 4 forces diameter ≤ 2 in the complement. | Proof given |
| 178 | Self-complementary and regular with n ≢ 1 (mod 4) | The degree is (n−1)/2, so n is odd. | Proof given |
| 179 | Asymmetric with 2 ≤ n ≤ 5; asymmetric and regular with 2 ≤ n ≤ 9; asymmetric and cubic with 2 ≤ n ≤ 10 | Erdős and Rényi; Baron and Imrich. The five asymmetric cubic graphs on 12 vertices, one of them the Frucht graph, are the smallest. | Asymmetric |
| 180 | n ≥ 3 and all adjacency eigenvalues distinct, with an automorphism of order above 2 or vertex-transitive | Automorphisms commute with A, so they act as ±1 on each eigenvector and have order at most 2. If they are also transitive, G is a Cayley graph of Z₂ʳ; its n eigenvalues are integers of the same parity between −k and k, so n ≤ k + 1, and complete graphs with n ≥ 3 repeat −1. The first part is due to Mowshowitz and to Petersdorf and Sachs. | Proof given |
| 181 | Vertex-transitive and not regular | An automorphism preserves degrees. | Proof given |
| 182 | Vertex-transitive, connected, k-regular with k ≥ 2, with λ < k or κ < 2(k+1)/3 | Mader; Watkins. | VTConn |
| 183 | Vertex-transitive and connected with deficiency n − 2ν ≥ 2 | Such a graph has a perfect matching if n is even, and one missing any chosen vertex if n is odd. | VTMatching |
| 184 | Edge-transitive, without isolated vertices, neither vertex-transitive nor bipartite | The orbits of the two ends of one edge cover the graph; if they differ, they are the two sides. | Proof given |
| 185 | Regular, edge-transitive, not vertex-transitive, with n < 20, or with n = 2p or 2p² for a prime p | Folkman's theorem. | Folkman |
| 186 | Connected, cubic, arc-transitive with more than 48n automorphisms | Tutte: the stabilizer of a vertex has order 3 · 2ˢ⁻¹ with s ≤ 5. | TutteArc |

### 2.12 Chemical indices

| # | No graph has … | Because | Source |
|---|---|---|---|
| 187 | Hyper-Zagreb ≠ F + 2M₂, or first Zagreb coindex ≠ 2m(n−1) − M₁ | Expand (dᵤ + dᵥ)². In the second, a vertex of degree d has n − 1 − d non-neighbors. | Proof given |
| 188 | Randić index > n/2, or < √(n−1) with no isolated vertex | 1/√(ab) ≤ (1/a + 1/b)/2, which sums to at most n/2. The lower bound is due to Bollobás and Erdős, with equality for stars. | Randic |
| 189 | Harmonic index > Randić index, GA index > m, or Sombor index outside [M₁/√2, M₁) | For each edge: 2/(a+b) ≤ 1/√(ab), 2√(ab) ≤ a+b, and (a+b)/√2 ≤ √(a²+b²) < a+b. | Proof given |

### 2.13 Graph classes

| # | No graph has … | Because | Source |
|---|---|---|---|
| 190 | Forest, but not bipartite, chordal and outerplanar; or bipartite and chordal, but not a forest | A chordal graph with a cycle has a triangle. | Proof given |
| 191 | Outerplanar, not series-parallel; or series-parallel, not planar | Excluded minors: K₄ and K₂,₃ for outerplanar, K₄ for series-parallel, K₅ and K₃,₃ for planar. | Kuratowski |
| 192 | Planar with K₅ or K₃,₃ as a subgraph; or not planar with neither as a minor | Kuratowski; Wagner. | Kuratowski |
| 193 | Threshold but not both split and a cograph, or the reverse | Forbidden induced subgraphs: 2K₂, C₄, P₄ for threshold; 2K₂, C₄, C₅ for split; P₄ for cograph. | SplitGraph |
| 194 | Split, but the graph or its complement not chordal; or both chordal, but not split | Földes and Hammer. | SplitGraph |
| 195 | Bipartite, chordal or a cograph, but not perfect | None of the three contains an odd hole or an odd antihole. | Proof given |
| 196 | Interval but not chordal, or a line graph with an induced claw | In a claw K₁,₃ the center edge has only two ends to share with three disjoint edges. | Proof given |
| 197 | Triangle-free and claw-free with Δ ≥ 3; or co-bipartite with an induced claw | Three neighbors contain an edge or are independent. A co-bipartite graph has α ≤ 2. | Proof given |
| 198 | Connected and paw-free with a triangle, but not complete multipartite | Olariu's theorem. So it is a cograph. | PawFree |
| 199 | Connected and strongly regular but not distance-regular; or distance-regular but not walk-regular; or walk-regular but not regular | Each definition fixes the counts that the next one needs. | Proof given |

## What this means for findagraph

The solver uses 180 of the 212 rows. Before a search, the command line and the web app check the query against them and refuse an impossible one, with the row, the theorem and the steps. The check combines rows: a connected 4-regular graph on 20 vertices with χ = 5 is refused by rows 24 and 74 together.

How it works (`src/theory.rs`): every property starts with the range of values it could have. The requirements, the rows and about 350 definitions that link the properties, such as "bipartite graphs have even girth", then remove values until nothing changes. If some property has no value left, no graph matches. The check takes about 10 milliseconds. It is not complete: when it finds no contradiction, a search starts, and the graph may still not exist.

A comparison is taken as exact, so "spectral radius > maximum degree" is refused even though rounding can make a computed spectral radius exceed the degree. A number with more than six decimals is taken as rounded, to within 10⁻⁹.

If a formula in Appendix A tests only part of its row, the solver uses that part. The other 32 rows are about parameters that the query language has no name for, so no query can break them yet:

| Rows | Missing parameter |
|---|---|
| 15 | Shannon capacity, Lovász theta |
| 16 | Fractional and circular chromatic number |
| 17 | Flow number |
| 46, 48 | Circumference |
| 47 | Length of a longest path |
| 61 | Toughness |
| 78, 136 | Hadwiger number (largest complete minor) |
| 109 | Hypohamiltonian |
| 121, 122 | List and acyclic chromatic number |
| 123, 142, 143 | Cop number |
| 124 | Book thickness |
| 125, 133 | Boxicity |
| 126 | Twin-width |
| 128, 129 | Genus |
| 130, 131 | Crossing number |
| 132 | Thickness |
| 134, 135, 137, 138, 139 | Treewidth, pathwidth, bandwidth, branchwidth, rank-width, clique-width |
| 140, 141 | Zero forcing number, minimum rank |
| 160 | Cheeger constant |

[VISION.md](../VISION.md) asks for impossibility claims backed by Lean. Twenty-four rows have a Lean proof of the row or a special case, named in Appendix A. The proofs of rows 200 to 206 use Mathlib and are in `lean/mathlib/Impossible` and described in a [case study](domination-case-study.md); rows 207 to 212 come from the [rules for combinations of nine parameters](parameter-combinations.md), which say exactly which values can occur together; the others are in `lean/Findagraph`, where the two planar ones take Euler's formula as a hypothesis. The rows marked `short` are the natural next ones to formalize.

## How the rows were checked

- **P**: the argument is in the row (115 rows).
- **S**: the statement was read in the source linked in Appendix B, which is often a later paper, a survey or Wikipedia rather than the original. For the parameter sets 49 and 57 in row 174, only the titles of the papers were read.
- **T8**: the row's test formula was evaluated on all 13,598 graphs with up to 8 vertices, without a counterexample (162 rows). The formulas were also run on 522 further graphs with up to 40 vertices, such as cages, snarks, Paley graphs and random planar and regular graphs. The formulas of rows 5, 28, 166, 167, 179 to 186 and 196, and the Albertson part of row 6, came later; they were run on 316 other graphs with up to 40 vertices instead.
- **T7**: a separate computation on all 1,252 graphs with up to 7 vertices found no counterexample (10 rows).

Testing on small graphs catches misquoted theorems; it does not prove them. Rows whose first possible cases are larger than 8 vertices carry no T mark. Some formulas test only part of their row.

## Reading this file by machine

Appendix A holds one pipe table. `tests/impossible_graphs.rs` parses it, checks that it agrees with the tables above and with the parameter catalog, and evaluates every formula on small graphs.

| Column | Format |
|---|---|
| `#` | Permanent row number, the same as above. A new row takes the next unused number, wherever it goes. |
| `parameters` | Comma-separated numbers from the [parameter catalog](graph-parameters.md). |
| `depth` | `short` (elementary argument, given in the row), `theorem` (a published theorem), or `deep` (a long or computer-assisted proof). |
| `checked` | Comma-separated marks from the previous section. |
| `lean` | Theorems in `lean/Findagraph` or `lean/mathlib/Impossible` that prove the row or a special case, or `-`. |
| `test` | A formula in the query language that is true only for a counterexample, or `-` if the engine lacks a parameter it needs. Small constants such as 1e-6 absorb rounding; the solver uses the exact formula in `src/theory_data.rs`. |
| `solver` | `yes` if the solver uses the row to refuse queries, or `-`. |

## Appendix A: machine-readable list

| # | parameters | depth | checked | lean | test | solver |
|---|---|---|---|---|---|---|
| 1 | 21, 22 | short | P, T8 | degSum_even | `degree_sum % 2 == 1` | yes |
| 2 | 22 | short | P, T7 | - | - | yes |
| 3 | 22 | theorem | S | - | - | yes |
| 4 | 39 | short | P, T8 | - | `girth < 3` | yes |
| 5 | 13 | short | P, T8 | - | `num_spanning_trees == 2` | yes |
| 6 | 186, 188, 190, 197 | short | P, T8 | - | `first_zagreb_index % 2 == 1 or forgotten_index % 2 == 1 or hyper_zagreb_index % 2 == 1 or albertson_index % 2 == 1` | yes |
| 7 | 185 | theorem | S, T8 | - | `is_connected and (wiener_index == 2 or wiener_index == 5)` | yes |
| 8 | 142, 143, 144, 145, 146, 154, 155 | short | P | - | - | yes |
| 9 | 144 | theorem | S, T8 | - | `(spectral_radius > 1e-6 and spectral_radius < 1 - 1e-6) or (spectral_radius > 1 + 1e-6 and spectral_radius < sqrt(2) - 1e-6) or (spectral_radius > sqrt(2) + 1e-6 and spectral_radius < (1 + sqrt(5))/2 - 1e-6)` | yes |
| 10 | 146 | short | P, T8 | - | `(smallest_eigenvalue < -1e-6 and smallest_eigenvalue > -1 + 1e-6) or (smallest_eigenvalue < -1 - 1e-6 and smallest_eigenvalue > -sqrt(2) + 1e-6)` | yes |
| 11 | 145 | short | P, T8 | - | `order >= 2 and second_eigenvalue < -1e-6 and abs(second_eigenvalue + 1) > 1e-6` | yes |
| 12 | 155 | short | P, T8 | - | `(laplacian_largest > 1e-6 and laplacian_largest < 2 - 1e-6) or (laplacian_largest > 2 + 1e-6 and laplacian_largest < 3 - 1e-6)` | yes |
| 13 | 149 | theorem | S, T8 | - | `abs(graph_energy - round(graph_energy)) < 1e-7 and round(graph_energy) % 2 == 1` | yes |
| 14 | 149 | theorem | S, T8 | - | `graph_energy > 0.5 and abs(graph_energy^2 - round(graph_energy^2)) < 1e-8 and round(graph_energy^2) % 2 == 1` | yes |
| 15 | 67, 68 | short | P | - | - | - |
| 16 | 104, 106 | short | P | - | - | - |
| 17 | 112 | deep | S | - | - | - |
| 18 | 50, 186 | theorem | P, S, T8 | - | `is_connected and (first_zagreb_index == 4 or first_zagreb_index == 8)` | yes |
| 19 | 50, 187 | theorem | P, S, T8 | - | `is_connected and (second_zagreb_index == 2 or second_zagreb_index == 3 or second_zagreb_index == 5 or second_zagreb_index == 6 or second_zagreb_index == 7 or second_zagreb_index == 10 or second_zagreb_index == 11 or second_zagreb_index == 13 or second_zagreb_index == 15 or second_zagreb_index == 17)` | yes |
| 20 | 1, 2 | short | P, T8 | max_edges_bound | `size > order*(order-1)/2` | yes |
| 21 | 1, 19, 31 | short | P, T8 | regular_handshaking_parity, regular_lt_n | `is_regular and (order*max_degree % 2 == 1 or max_degree >= order)` | yes |
| 22 | 1, 2, 4, 50 | short | P, T8 | - | `size < order - num_components` | yes |
| 23 | 1, 2, 4 | short | P, T8 | - | `size > (order-num_components)*(order-num_components+1)/2` | yes |
| 24 | 1, 2, 18, 19, 20 | short | P, T8 | max_degree_edge_bound | `order >= 1 and (min_degree > 2*size/order + 1e-9 or max_degree < 2*size/order - 1e-9)` | yes |
| 25 | 1, 18, 19, 23, 26, 27 | short | P, T8 | - | `order >= 2 and degree_span > order - 2` | yes |
| 26 | 1, 27 | short | P, T8 | - | `order >= 2 and num_universal == order - 1` | yes |
| 27 | 1, 2, 28 | short | P, T8 | - | `size > degeneracy*order - degeneracy*(degeneracy+1)/2` | yes |
| 28 | 1, 2, 29 | theorem | S, T8 | - | `order >= 1 and size > arboricity*(order-1)` | yes |
| 29 | 19, 25, 210 | short | P, T8 | - | `is_tree and num_leaves < max_degree` | yes |
| 30 | 1, 2, 186 | short | P, T8 | - | `order >= 1 and first_zagreb_index < 4*size^2/order - 1e-6` | yes |
| 31 | 1, 2, 186 | theorem | S, T8 | - | `order >= 2 and first_zagreb_index > size*(2*size/(order-1) + order - 2) + 1e-6` | yes |
| 32 | 34, 35 | short | P, T8 | - | `diameter > 2*radius or radius > diameter` | yes |
| 33 | 35, 39 | short | P, T8 | - | `is_connected and not is_forest and girth > 2*diameter + 1` | yes |
| 34 | 50 | short | P, T8 | - | `is_self_complementary and not is_connected` | yes |
| 35 | 1, 2, 35 | theorem | S, T8 | - | `diameter >= 1 and size > diameter + (order-diameter-1)*(order-diameter+4)/2` | yes |
| 36 | 1, 18, 35 | theorem | S, T8 | - | `is_connected and min_degree >= 2 and diameter > 3*order/(min_degree+1) - 1 + 1e-9` | yes |
| 37 | 1, 35, 53 | short | P, T8 | - | `diameter >= 1 and order < vertex_connectivity*(diameter-1) + 2` | yes |
| 38 | 1, 19, 35 | short | P, T8 | moore_diam_two_bound | `max_degree >= 3 and order > 1 + max_degree*((max_degree-1)^diameter - 1)/(max_degree-2) + 1e-6` | yes |
| 39 | 1, 18, 39 | short | P, T8 | moore_girth5_bound | `min_degree >= 3 and ((girth % 2 == 1 and order < 1 + min_degree*((min_degree-1)^((girth-1)/2) - 1)/(min_degree-2) - 1e-6) or (girth % 2 == 0 and order < 2*((min_degree-1)^(girth/2) - 1)/(min_degree-2) - 1e-6))` | yes |
| 40 | 19, 35, 39 | theorem | S | - | `diameter == 2 and girth == 5 and max_degree != 2 and max_degree != 3 and max_degree != 7 and max_degree != 57` | yes |
| 41 | 18, 35, 39 | deep | S | - | `diameter >= 3 and girth == 2*diameter + 1 and min_degree >= 3` | yes |
| 42 | 18, 31, 35, 39, 212 | deep | S, T8 | - | `is_bipartite and girth == 2*diameter and min_degree >= 3 and ((diameter != 2 and diameter != 3 and diameter != 4 and diameter != 6 and diameter != 8) or (diameter == 8 and is_regular))` | yes |
| 43 | 1, 19, 35 | theorem | S, T8 | - | `diameter == 2 and order == max_degree^2 and order != 4` | yes |
| 44 | 1, 32, 39 | deep | S | - | `is_cubic and ((girth >= 5 and order < 10) or (girth >= 6 and order < 14) or (girth >= 7 and order < 24) or (girth >= 8 and order < 30) or (girth >= 9 and order < 58) or (girth >= 10 and order < 70) or (girth >= 11 and order < 112) or (girth >= 12 and order < 126))` | yes |
| 45 | 1, 31, 39 | deep | S | - | `is_regular and girth >= 5 and ((max_degree == 4 and order < 19) or (max_degree == 5 and order < 30) or (max_degree == 6 and order < 40) or (max_degree == 7 and order < 50))` | yes |
| 46 | 1, 2, 41 | theorem | S, T7 | - | - | - |
| 47 | 1, 2, 42 | theorem | S, T7 | - | - | - |
| 48 | 1, 18, 41, 53 | theorem | S, T7 | - | - | - |
| 49 | 1, 2, 185 | short | P, T8 | - | `is_connected and (wiener_index < order*(order-1) - size or wiener_index > (order^3 - order)/6)` | yes |
| 50 | 185, 210 | deep | S, T8 | - | `is_tree and (wiener_index == 2 or wiener_index == 3 or wiener_index == 5 or wiener_index == 6 or wiener_index == 7 or wiener_index == 8 or wiener_index == 11 or wiener_index == 12 or wiener_index == 13 or wiener_index == 14 or wiener_index == 15 or wiener_index == 17 or wiener_index == 19 or wiener_index == 21 or wiener_index == 22 or wiener_index == 23 or wiener_index == 24 or wiener_index == 26 or wiener_index == 27 or wiener_index == 30 or wiener_index == 33 or wiener_index == 34 or wiener_index == 37 or wiener_index == 38 or wiener_index == 39 or wiener_index == 41 or wiener_index == 43 or wiener_index == 45 or wiener_index == 47 or wiener_index == 51 or wiener_index == 53 or wiener_index == 55 or wiener_index == 60 or wiener_index == 61 or wiener_index == 69 or wiener_index == 73 or wiener_index == 77 or wiener_index == 78 or wiener_index == 83 or wiener_index == 85 or wiener_index == 87 or wiener_index == 89 or wiener_index == 91 or wiener_index == 99 or wiener_index == 101 or wiener_index == 106 or wiener_index == 113 or wiener_index == 147 or wiener_index == 159)` | yes |
| 51 | 18, 53, 54 | short | P, T8 | - | `order >= 2 and (vertex_connectivity > edge_connectivity or edge_connectivity > min_degree)` | yes |
| 52 | 1, 18, 53, 209 | short | P, T8 | - | `not is_complete and vertex_connectivity < 2*min_degree + 2 - order` | yes |
| 53 | 1, 18, 54 | theorem | S, T8 | - | `order >= 2 and min_degree >= floor(order/2) and edge_connectivity < min_degree` | yes |
| 54 | 18, 35, 54 | theorem | S, T8 | - | `order >= 2 and diameter <= 2 and edge_connectivity < min_degree` | yes |
| 55 | 32, 53, 54 | short | P, T8 | - | `is_cubic and vertex_connectivity != edge_connectivity` | yes |
| 56 | 33, 52, 56, 215 | short | P, T8 | - | `is_eulerian and num_bridges >= 1` | yes |
| 57 | 31, 56, 212 | short | P, T8 | - | `is_bipartite and is_regular and max_degree >= 2 and num_bridges >= 1` | yes |
| 58 | 1, 31, 56 | short | P, T8 | - | `is_regular and num_bridges >= 1 and max_degree != 1 and (max_degree % 2 == 0 or order < 2*max_degree + 4)` | yes |
| 59 | 1, 50, 56 | short | P, T8 | - | `is_connected and num_bridges == order - 2` | yes |
| 60 | 1, 57 | short | P, T8 | - | `order >= 2 and num_articulation_points > order - 2` | yes |
| 61 | 53, 58, 209 | short | P, T7 | - | - | - |
| 62 | 53, 154, 209 | theorem | S, T8 | - | `not is_complete and algebraic_connectivity > vertex_connectivity + 1e-6` | yes |
| 63 | 1, 2, 64, 233 | theorem | S, T8 | mantel_div_four | `order >= 1 and size > (1 - 1/clique_number)*order^2/2 + 1e-9` | yes |
| 64 | 1, 2, 7 | short | P, T8 | - | `order >= 1 and num_triangles < 4*size/(3*order)*(size - order^2/4) - 1e-9` | yes |
| 65 | 2, 7 | short | P, T8 | - | `num_triangles > sqrt(2)/3*size^1.5 + 1e-6` | yes |
| 66 | 1, 2, 8, 234 | short | P, T8 | - | `is_c4_free and size > order*(1 + sqrt(4*order - 3))/4 + 1e-9` | yes |
| 67 | 1, 64, 65, 80 | deep | S, T8 | - | `(clique_number < 3 and ((independence_number < 3 and order >= 6) or (independence_number < 4 and order >= 9) or (independence_number < 5 and order >= 14) or (independence_number < 6 and order >= 18) or (independence_number < 7 and order >= 23) or (independence_number < 8 and order >= 28) or (independence_number < 9 and order >= 36))) or (clique_number < 4 and ((independence_number < 4 and order >= 18) or (independence_number < 5 and order >= 25)))` | yes |
| 68 | 1, 2, 65 | short | P, T8 | - | `order >= 1 and independence_number < order^2/(2*size + order) - 1e-9` | yes |
| 69 | 1, 19, 65, 233 | deep | S, T8 | - | `is_triangle_free and max_degree <= 3 and independence_number < 5*order/14 - 1e-9` | yes |
| 70 | 1, 26, 65, 69, 73, 74 | short | P, T8 | - | `independence_number + min_vertex_cover_size != order or (order >= 1 and num_isolated == 0 and max_matching_size + min_edge_cover_size != order)` | yes |
| 71 | 64, 94 | short | P, T8 | clique_le_colors | `clique_number > chromatic_number` | yes |
| 72 | 1, 65, 94, 104 | short | P, T8 | - | `independence_number*chromatic_number < order` | yes |
| 73 | 19, 28, 94, 103 | short | P, T8 | greedy_coloring_bound | `chromatic_number > degeneracy + 1` | yes |
| 74 | 19, 94, 209 | theorem | S, T8 | - | `is_connected and chromatic_number == max_degree + 1 and not is_complete and max_degree != 2` | yes |
| 75 | 2, 94 | short | P, T8 | - | `size < chromatic_number*(chromatic_number-1)/2` | yes |
| 76 | 1, 75, 94, 95, 96 | short | P, T8 | - | `order >= 1 and (nordhaus_gaddum_sum < 2*sqrt(order) - 1e-9 or nordhaus_gaddum_sum > order + 1 or nordhaus_gaddum_prod < order or nordhaus_gaddum_prod > ((order+1)/2)^2 + 1e-9)` | yes |
| 77 | 1, 94, 233 | deep | S | - | `is_triangle_free and ((chromatic_number >= 4 and order < 11) or (chromatic_number >= 5 and order < 22))` | yes |
| 78 | 79, 94 | deep | S | - | - | - |
| 79 | 1, 64, 65, 223 | theorem | S, T8 | - | `is_perfect_small and independence_number*clique_number < order` | yes |
| 80 | 65, 75, 223 | theorem | S, T8 | - | `is_perfect_small and complement_chromatic_number != independence_number` | yes |
| 81 | 19, 97 | theorem | S, T8 | - | `chromatic_index < max_degree or chromatic_index > max_degree + 1` | yes |
| 82 | 19, 97, 99, 212 | theorem | S, T8 | - | `is_bipartite and chromatic_index != max_degree` | yes |
| 83 | 1, 2, 19, 31, 97, 98 | short | P, T8 | - | `chromatic_index == max_degree and size > max_degree*floor(order/2)` | yes |
| 84 | 31, 56, 98 | short | P, T8 | - | `is_regular and max_degree >= 2 and is_class_1 and num_bridges >= 1` | yes |
| 85 | 1, 69, 70, 71 | short | P, T8 | - | `(order - matching_deficiency) % 2 != 0` | yes |
| 86 | 69, 73 | short | P, T8 | - | `min_vertex_cover_size < max_matching_size or min_vertex_cover_size > 2*max_matching_size` | yes |
| 87 | 69, 73, 212 | theorem | S, T8 | - | `is_bipartite and min_vertex_cover_size != max_matching_size` | yes |
| 88 | 1, 31, 71, 212 | short | P, T8 | bipartite_regular_even_n | `is_bipartite and is_regular and max_degree >= 1 and not has_perfect_matching` | yes |
| 89 | 32, 52, 71 | theorem | S, T8 | - | `is_cubic and is_bridgeless and not has_perfect_matching` | yes |
| 90 | 1, 31, 54, 71 | short | P, T8 | - | `is_regular and is_connected and order % 2 == 0 and order >= 2 and edge_connectivity >= max_degree - 1 and not has_perfect_matching` | yes |
| 91 | 1, 50, 71, 236 | theorem | S, T8 | - | `is_connected and is_claw_free and order % 2 == 0 and not has_perfect_matching` | yes |
| 92 | 1, 19, 82 | short | P, T8 | - | `order >= 1 and (domination_number < order/(max_degree+1) - 1e-9 or domination_number > order - max_degree)` | yes |
| 93 | 1, 18, 26, 82 | short | P, T8 | - | `min_degree >= 1 and domination_number > order/2` | yes |
| 94 | 1, 18, 82 | deep | S, T8 | - | `is_connected and min_degree >= 2 and order >= 8 and domination_number > 2*order/5 + 1e-9` | yes |
| 95 | 1, 18, 82 | deep | S, T8 | - | `min_degree >= 3 and domination_number > 3*order/8 + 1e-9` | yes |
| 96 | 1, 2, 82 | theorem | S, T8 | - | `domination_number >= 2 and size > (order-domination_number)*(order-domination_number+2)/2` | yes |
| 97 | 35, 82 | short | P, T8 | - | `domination_number < (diameter+1)/3 - 1e-9` | yes |
| 98 | 26, 65, 69, 82 | short | P, T8 | - | `domination_number > independence_number or (min_degree >= 1 and domination_number > max_matching_size)` | yes |
| 99 | 1, 2, 19, 77 | short | P, T8 | - | `max_degree >= 2 and feedback_vertex_set_size < (size - order + 1)/(max_degree - 1) - 1e-9` | yes |
| 100 | 1, 18, 217 | theorem | S, T8 | - | `order >= 3 and min_degree >= order/2 and not is_hamiltonian` | yes |
| 101 | 1, 2, 217 | short | P, T8 | - | `order >= 3 and size >= (order-1)*(order-2)/2 + 2 and not is_hamiltonian` | yes |
| 102 | 1, 53, 65, 217 | theorem | P, S, T8 | - | `order >= 3 and independence_number <= vertex_connectivity and not is_hamiltonian` | yes |
| 103 | 1, 31, 53, 217 | deep | S, T8 | - | `is_regular and order >= 3 and vertex_connectivity >= 2 and order <= 3*max_degree and not is_hamiltonian` | yes |
| 104 | 53, 217, 220 | deep | S, T8 | - | `is_planar and vertex_connectivity >= 4 and not is_hamiltonian` | yes |
| 105 | 1, 32, 53, 217, 220 | deep | S, T8 | - | `is_planar and is_cubic and vertex_connectivity >= 3 and not is_hamiltonian and order < 38` | yes |
| 106 | 51, 56, 57, 58, 217 | short | P, T8 | - | `is_hamiltonian and order >= 3 and (num_articulation_points >= 1 or num_bridges >= 1 or vertex_connectivity < 2)` | yes |
| 107 | 1, 65, 212, 217 | short | P, T8 | - | `order >= 3 and is_hamiltonian and (independence_number > order/2 or (is_bipartite and order % 2 == 1))` | yes |
| 108 | 70, 218 | short | P, T8 | - | `is_traceable and matching_deficiency >= 2` | yes |
| 109 | 1, 219 | deep | S | - | - | - |
| 110 | 32, 99, 217, 232 | short | P, T8 | - | `is_hamiltonian and is_cubic and is_class_2` | yes |
| 111 | 52, 97, 220, 232 | deep | S | - | `is_planar and is_snark` | yes |
| 112 | 1, 39, 232 | deep | S | - | `is_snark and girth >= 5 and order < 18 and order != 10` | yes |
| 113 | 1, 2, 39, 220, 233 | short | P, T8 | euler_planar_bound, euler_planar_triangle_free_bound | `is_planar and order >= 3 and (size > 3*order - 6 or (is_triangle_free and size > 2*order - 4) or (not is_forest and size > girth*(order-2)/(girth-2) + 1e-9))` | yes |
| 114 | 18, 28, 39, 53, 54, 220, 233 | short | P, T8 | - | `is_planar and (degeneracy >= 6 or (is_triangle_free and degeneracy >= 4) or (girth >= 6 and min_degree >= 3))` | yes |
| 115 | 1, 18, 220 | theorem | S | - | `is_planar and min_degree >= 5 and (order < 12 or order == 13)` | yes |
| 116 | 1, 31, 33, 220 | theorem | S, T8 | - | `is_planar and is_regular and ((max_degree == 4 and order == 7) or (max_degree == 5 and order == 14))` | yes |
| 117 | 1, 220 | deep | S | - | `is_planar and is_self_complementary and order >= 9` | yes |
| 118 | 94, 220 | deep | S, T8 | - | `is_planar and chromatic_number >= 5` | yes |
| 119 | 94, 220, 233 | deep | S, T8 | - | `is_planar and is_triangle_free and chromatic_number >= 4` | yes |
| 120 | 19, 99, 220 | deep | S, T8 | - | `is_planar and max_degree >= 7 and is_class_2` | yes |
| 121 | 101, 220 | theorem | S | - | - | - |
| 122 | 107, 220 | deep | S | - | - | - |
| 123 | 92, 220 | theorem | S | - | - | - |
| 124 | 137, 220 | deep | S | - | - | - |
| 125 | 139, 220 | theorem | S | - | - | - |
| 126 | 125, 220 | deep | S | - | - | - |
| 127 | 1, 2, 18, 94, 221, 222 | short | P, T8 | - | `(is_outerplanar or is_series_parallel) and order >= 2 and (size > 2*order - 3 or degeneracy >= 3 or chromatic_number >= 4)` | yes |
| 128 | 1, 2, 131 | short | P | - | - | - |
| 129 | 94, 131 | theorem | S | - | - | - |
| 130 | 1, 2, 133, 135 | short | P | - | - | - |
| 131 | 1, 2, 133 | deep | S | - | - | - |
| 132 | 1, 2, 136 | short | P | - | - | - |
| 133 | 1, 139 | theorem | S | - | - | - |
| 134 | 28, 115, 116, 117 | short | P, T7 | - | - | - |
| 135 | 1, 2, 64, 94, 115 | short | P, T7 | - | - | - |
| 136 | 79, 115 | short | P | - | - | - |
| 137 | 19, 116, 121 | short | P, T7 | - | - | - |
| 138 | 115, 118 | theorem | S | - | - | - |
| 139 | 122, 123 | theorem | S | - | - | - |
| 140 | 18, 90, 116 | short | P, T7 | - | - | - |
| 141 | 1, 90, 159 | short | P | - | - | - |
| 142 | 18, 39, 92 | theorem | S | - | - | - |
| 143 | 1, 92 | deep | S | - | - | - |
| 144 | 1, 2, 19, 144, 186 | short | P, T8 | - | `order >= 1 and (spectral_radius < 2*size/order - 1e-6 or spectral_radius < sqrt(max_degree) - 1e-6 or spectral_radius > max_degree + 1e-6 or spectral_radius < sqrt(first_zagreb_index/order) - 1e-6)` | yes |
| 145 | 2, 144 | theorem | S, T8 | - | `spectral_radius > (sqrt(8*size + 1) - 1)/2 + 1e-6` | yes |
| 146 | 1, 2, 26, 144 | theorem | S, T8 | - | `min_degree >= 1 and spectral_radius > sqrt(2*size - order + 1) + 1e-6` | yes |
| 147 | 2, 64, 144, 233 | theorem | S, T8 | - | `spectral_radius^2 > 2*size*(1 - 1/clique_number) + 1e-6` | yes |
| 148 | 1, 64, 144 | theorem | S, T8 | - | `order >= 1 and clique_number < order/(order - spectral_radius) - 1e-6` | yes |
| 149 | 94, 144 | short | P, T8 | - | `chromatic_number > spectral_radius + 1 + 1e-6` | yes |
| 150 | 94, 144, 146 | theorem | S, T8 | - | `size >= 1 and chromatic_number < 1 - spectral_radius/smallest_eigenvalue - 1e-6` | yes |
| 151 | 94, 150, 151 | theorem | S, T8 | - | `size >= 1 and (num_positive_eigenvalues > (chromatic_number-1)*num_negative_eigenvalues or num_negative_eigenvalues > (chromatic_number-1)*num_positive_eigenvalues)` | yes |
| 152 | 65, 150, 151, 152 | short | P, T8 | - | `independence_number > num_zero_eigenvalues + min(num_positive_eigenvalues, num_negative_eigenvalues)` | yes |
| 153 | 1, 31, 65, 146 | theorem | S, T8 | - | `is_regular and size >= 1 and independence_number > -order*smallest_eigenvalue/(max_degree - smallest_eigenvalue) + 1e-6` | yes |
| 154 | 50, 144, 146, 161, 212 | short | P, T8 | - | `is_bipartite != is_symmetric_spectrum or (is_connected and size >= 1 and not is_bipartite and abs(smallest_eigenvalue + spectral_radius) < 1e-7)` | yes |
| 155 | 35, 153 | short | P, T8 | - | `num_distinct_eigenvalues <= diameter` | yes |
| 156 | 31, 50, 153, 182 | short | P, T8 | - | `is_connected and is_regular and not is_complete and ((num_distinct_eigenvalues == 3) != is_strongly_regular)` | yes |
| 157 | 1, 152 | short | P, T8 | - | `num_zero_eigenvalues == order - 1 and order >= 2` | yes |
| 158 | 1, 18, 19, 154, 155 | theorem | S, T8 | - | `(order >= 2 and algebraic_connectivity > order*min_degree/(order-1) + 1e-6) or laplacian_largest > order + 1e-6 or laplacian_largest > 2*max_degree + 1e-6 or (size >= 1 and laplacian_largest < max_degree + 1 - 1e-6)` | yes |
| 159 | 1, 35, 154 | theorem | S, T8 | - | `diameter >= 1 and algebraic_connectivity < 4/(order*diameter) - 1e-6` | yes |
| 160 | 1, 19, 61, 154 | theorem | S, T7 | - | - | - |
| 161 | 31, 35, 145, 162 | theorem | S, T8 | - | `is_connected and is_regular and diameter >= 4 and second_eigenvalue < 2*sqrt(max_degree - 1) - (2*sqrt(max_degree - 1) - 1)/(floor(diameter/2) - 1) - 1e-6` | yes |
| 162 | 1, 2, 149 | theorem | S, T8 | - | `graph_energy < 2*sqrt(size) - 1e-6 or graph_energy > sqrt(2*size*order) + 1e-6 or graph_energy > order*(1 + sqrt(order))/2 + 1e-6` | yes |
| 163 | 1, 2, 157 | theorem | S, T8 | - | `estrada_index < sqrt(order^2 + 4*size) - 1e-6` | yes |
| 164 | 1, 32, 50, 160 | deep | S, T8 | - | `is_connected and is_cubic and is_integral_spectrum and order != 4 and order != 6 and order != 8 and order != 10 and order != 12 and order != 20 and order != 24 and order != 30` | yes |
| 165 | 1, 158, 185 | short | P, T8 | - | `is_connected and (kirchhoff_index > wiener_index + 1e-6 or kirchhoff_index < order - 1 - 1e-6)` | yes |
| 166 | 1, 2, 13, 143 | short | P, T8 | - | `order >= 2 and (num_spanning_trees > order^(order-2)*(1 + 1e-9) or num_spanning_trees > (2*size/(order-1))^(order-1)/order*(1 + 1e-9))` | yes |
| 167 | 27, 31 | theorem | S, T8 | - | `order >= 2 and is_c4_free and first_zagreb_index - 2*size == order*(order-1) and num_universal == 0` | yes |
| 168 | 1, 54, 154 | theorem | S, T8 | - | `order >= 2 and algebraic_connectivity < 2*edge_connectivity*(9.8696/(2*order^2) - 97.4092/(24*order^4)) - 1e-6` | yes |
| 169 | 1, 31, 182 | short | P | - | - | yes |
| 170 | 142, 182 | short | P | - | - | yes |
| 171 | 1, 182 | theorem | S | - | - | yes |
| 172 | 142, 182 | theorem | S | - | - | yes |
| 173 | 1, 182 | theorem | S | - | - | yes |
| 174 | 182 | deep | S | - | - | yes |
| 175 | 1, 32, 183 | deep | S, T8 | - | `is_connected and is_cubic and is_distance_regular and order != 4 and order != 6 and order != 8 and order != 10 and order != 14 and order != 18 and order != 20 and order != 28 and order != 30 and order != 90 and order != 102 and order != 126` | yes |
| 176 | 1, 2, 181 | short | P, T8 | - | `is_self_complementary and (order % 4 == 2 or order % 4 == 3 or size != order*(order-1)/4)` | yes |
| 177 | 35, 50, 181 | short | P, T8 | - | `is_self_complementary and order >= 2 and (not is_connected or diameter < 2 or diameter > 3)` | yes |
| 178 | 1, 31, 181 | short | P, T8 | - | `is_self_complementary and is_regular and order % 4 != 1` | yes |
| 179 | 1, 31, 32, 176 | theorem | S, T8 | - | `is_asymmetric and order >= 2 and (order <= 5 or (is_regular and order <= 9) or (is_cubic and order <= 10))` | yes |
| 180 | 153, 171, 177 | short | P, T8 | - | `order >= 3 and num_distinct_eigenvalues == order and (is_vertex_transitive or automorphism_group_order % 3 == 0 or automorphism_group_order % 5 == 0 or automorphism_group_order % 7 == 0)` | yes |
| 181 | 31, 177 | short | P, T8 | - | `is_vertex_transitive and not is_regular` | yes |
| 182 | 31, 53, 54, 177 | theorem | S, T8 | - | `is_vertex_transitive and is_connected and max_degree >= 2 and (edge_connectivity < max_degree or 3*vertex_connectivity < 2*(max_degree+1))` | yes |
| 183 | 50, 70, 177 | theorem | S, T8 | - | `is_vertex_transitive and is_connected and matching_deficiency >= 2` | yes |
| 184 | 26, 177, 178, 212 | short | P, T8 | - | `is_edge_transitive and min_degree >= 1 and not is_vertex_transitive and not is_bipartite` | yes |
| 185 | 1, 31, 177, 178 | deep | S, T8 | - | `is_regular and is_edge_transitive and not is_vertex_transitive and (order < 20 or order == 22 or order == 26 or order == 34 or order == 38 or order == 46 or order == 50 or order == 58 or order == 62 or order == 74 or order == 82 or order == 86 or order == 94 or order == 98)` | yes |
| 186 | 1, 32, 171, 179 | deep | S, T8 | - | `is_connected and is_cubic and is_arc_transitive and automorphism_group_order > 48*order` | yes |
| 187 | 1, 2, 186, 187, 188, 189, 190 | short | P, T8 | - | `hyper_zagreb_index != forgotten_index + 2*second_zagreb_index or zagreb_coindex_m1 != 2*size*(order-1) - first_zagreb_index` | yes |
| 188 | 1, 26, 191 | theorem | S, T8 | - | `randic_index > order/2 + 1e-9 or (min_degree >= 1 and randic_index < sqrt(order-1) - 1e-9)` | yes |
| 189 | 2, 186, 191, 193, 195, 196 | short | P, T8 | - | `harmonic_index > randic_index + 1e-9 or ga_index > size + 1e-9 or sombor_index < first_zagreb_index/sqrt(2) - 1e-6 or (size >= 1 and sombor_index >= first_zagreb_index)` | yes |
| 190 | 211, 212, 221, 224 | short | P, T8 | - | `(is_forest and not (is_bipartite and is_chordal and is_outerplanar)) or (is_bipartite and is_chordal and not is_forest)` | yes |
| 191 | 220, 221, 222 | theorem | S, T8 | - | `(is_outerplanar and not is_series_parallel) or (is_series_parallel and not is_planar)` | yes |
| 192 | 220, 241, 242 | theorem | S, T8 | - | `is_planar and not (is_k5_subgraph_free and is_k33_subgraph_free)` | yes |
| 193 | 226, 227, 228 | theorem | S, T8 | - | `is_threshold != (is_split and is_cograph)` | yes |
| 194 | 224, 226 | theorem | S, T8 | - | `is_split and not is_chordal` | yes |
| 195 | 212, 223, 224, 228 | short | P, T8 | - | `(is_bipartite or is_chordal or is_cograph) and not is_perfect_small` | yes |
| 196 | 224, 225, 230, 236 | short | P, T8 | - | `(is_interval and not is_chordal) or (is_line_graph and not is_claw_free)` | yes |
| 197 | 19, 214, 233, 236 | short | P, T8 | - | `(is_triangle_free and is_claw_free and max_degree >= 3) or (is_co_bipartite and not is_claw_free)` | yes |
| 198 | 50, 228, 233, 238 | theorem | S, T8 | - | `is_connected and is_paw_free and not is_triangle_free and not is_cograph` | yes |
| 199 | 31, 182, 183, 184 | short | P, T8 | - | `(is_connected and is_strongly_regular and not is_distance_regular) or (is_distance_regular and not is_walk_regular_small) or (is_walk_regular_small and not is_regular)` | yes |
| 200 | 26, 82, 87, 278 | short | P, T8 | domNum_add_powerDomNum_le_romanNum | `min_degree >= 1 and roman_domination_number < domination_number + power_domination_number` | yes |
| 201 | 1, 27, 82, 84, 87 | short | P, T8 | domNum_add_connDomNum_add_two_le | `is_connected and order >= 2 and 2*roman_domination_number < domination_number + connected_domination_number + 2` | yes |
| 202 | 85, 86, 87 | short | P, T8 | romanNum_le_indepDomNum_add_edgeDomNum | `roman_domination_number > independent_domination_number + edge_domination_number` | yes |
| 203 | 72, 77, 86 | short | P, T8 | inducedMatchingNum_le_edgeDomNum, edgeDomNum_le_inducedMatchingNum_add_feedbackNum | `induced_matching_number > edge_domination_number or edge_domination_number > induced_matching_number + feedback_vertex_set_size` | yes |
| 204 | 26, 72, 82, 83 | short | P, T8 | totalDomNum_le_domNum_add_inducedMatchingNum | `min_degree >= 1 and total_domination_number > domination_number + induced_matching_number` | yes |
| 205 | 1, 27, 72, 84, 87 | deep | P, T8 | connDomNum_add_two_le_romanNum_add | `is_connected and order >= 2 and connected_domination_number > roman_domination_number + induced_matching_number - 2` | yes |
| 206 | 82, 87 | short | P, T8 | domNum_le_romanNum, romanNum_le_two_mul_domNum | `roman_domination_number < domination_number or roman_domination_number > 2*domination_number` | yes |
| 207 | 18, 69 | short | P, T8 | two_mul_ν_lt | `min_degree == 0 and 2*max_matching_size >= order` | yes |
| 208 | 1, 4, 18 | short | P, T8 | c_mul_le | `order < num_components*(min_degree + 1)` | yes |
| 209 | 1, 4, 65, 82 | short | P, T8 | α_add_γ_lt | `size >= 1 and independence_number + domination_number >= order + num_components` | yes |
| 210 | 4, 69, 82 | short | P, T8 | γ_lt_c_add_ν | `size >= 1 and domination_number >= max_matching_size + num_components` | yes |
| 211 | 19, 64, 69 | short | P, T8 | Δ_eq_of_ω | `clique_number == 2*max_matching_size + 1 and max_degree > 2*max_matching_size` | yes |
| 212 | 64, 69, 82 | short | P, T8 | ν_le_one | `domination_number == 1 and clique_number <= 2 and max_matching_size >= 2` | yes |

## Appendix B: references

"Read at" is where the statement was read for this page. An original paper without a link is cited as that source cites it.

| key | original | link | read at |
|---|---|---|---|
| AlonBoppana | Nilli, On the second eigenvalue of a graph, 1991 | <https://doi.org/10.1016/0012-365x(91)90112-f> | <https://arxiv.org/abs/2512.09680> |
| Asymmetric | Erdős and Rényi, Asymmetric graphs, 1963; Baron and Imrich, Asymmetrische reguläre Graphen, 1969 | <https://doi.org/10.1007/bf01895716> | <https://en.wikipedia.org/wiki/Asymmetric_graph> |
| BapatPati | Bapat and Pati, Energy of a graph is never an odd integer, 2004 | - | <https://doi.org/10.2298/aadm0801118p> |
| Biplanar | Battle, Harary and Kodama, Every planar graph with nine points has a nonplanar complement, 1962; Tutte, The non-biplanar character of the complete 9-graph, 1963 | <https://doi.org/10.1090/s0002-9904-1962-10850-7> | <https://en.wikipedia.org/wiki/Thickness_(graph_theory)> |
| BranchTW | Robertson and Seymour, Graph minors X, 1991 | <https://doi.org/10.1016/0095-8956(91)90061-n> | <https://arxiv.org/abs/1312.3401> |
| Brooks | Brooks, On colouring the nodes of a network, 1941 | <https://doi.org/10.1017/s030500410002168x> | <https://arxiv.org/abs/1403.0479> |
| Cages | Exoo and Jajcay, Dynamic cage survey | <https://doi.org/10.37236/37> | <https://en.wikipedia.org/wiki/Cage_(graph_theory)> |
| Chartrand | Chartrand, A graph-theoretic approach to a communications problem, 1966 | <https://doi.org/10.1137/0114065> | <https://arxiv.org/abs/1711.08890> |
| Cheeger | Mohar, Isoperimetric numbers of graphs, 1989 | <https://doi.org/10.1016/0095-8956(89)90029-4> | <https://arxiv.org/abs/2606.12751> |
| ChvatalErdos | Chvátal and Erdős, A note on Hamiltonian circuits, 1972 | <https://doi.org/10.1016/0012-365x(72)90079-9> | <https://arxiv.org/abs/1604.00888> |
| ClawFree | Sumner, Graphs with 1-factors, 1974; Las Vergnas, 1975 | <https://doi.org/10.1090/s0002-9939-1974-0323648-6> | <https://en.wikipedia.org/wiki/Claw-free_graph> |
| CopGirth | Aigner and Fromme, A game of cops and robbers, 1984 | <https://doi.org/10.1016/0166-218x(84)90073-8> | <https://en.wikipedia.org/wiki/Cop_number> |
| CopOrder | Baird, Beveridge, Bonato, Codenotti and others, On the minimum order of k-cop-win graphs, 2014 | <https://doi.org/10.55016/ojs/cdm.v9i1.62207> | <https://arxiv.org/abs/1308.2841> |
| CrossingLemma | Ackerman, On topological graphs with at most four crossings per edge, 2019 | <https://doi.org/10.1016/j.comgeo.2019.101574> | <https://arxiv.org/abs/1509.01932> |
| Damerell | Bannai and Ito, On finite Moore graphs, 1973; Damerell, On Moore graphs, 1973 | - | <https://en.wikipedia.org/wiki/Moore_graph> |
| DeCaen | De Caen, An upper bound on the sum of squares of degrees in a graph, 1998 | <https://doi.org/10.1016/s0012-365x(97)00213-6> | <https://arxiv.org/abs/math/0608660> |
| DiracCycles | Dirac, Some theorems on abstract graphs, 1952 | - | <https://arxiv.org/abs/2510.26233> |
| DRGCubic | Biggs, Boshier and Shawe-Taylor, Cubic distance-regular graphs, 1986 | <https://doi.org/10.1112/jlms/s2-33.3.385> | <https://doi.org/10.1112/jlms/s2-33.3.385> |
| EdgeColoring | Vizing, 1964; Kőnig, 1916 | - | <https://en.wikipedia.org/wiki/Edge_coloring> |
| EFH | Erdős, Fajtlowicz and Hoffman, Maximum degree in graphs of diameter 2, 1980 | <https://doi.org/10.1002/net.3230100109> | <https://doi.org/10.1002/net.3230100109> |
| ElphickWocjan | Elphick and Wocjan, An inertial lower bound for the chromatic number of a graph, 2017 | - | <https://arxiv.org/abs/1605.01978> |
| EnergyBounds | McClelland, 1971; Koolen and Moulton, Maximal energy graphs, 2001 | <https://doi.org/10.1006/aama.2000.0705> | <https://arxiv.org/abs/math/0603725> |
| EPPT | Erdős, Pach, Pollack and Tuza, Radius, diameter, and minimum degree, 1989 | <https://doi.org/10.1016/0095-8956(89)90066-x> | <https://arxiv.org/abs/2611.03169> |
| ErdosGallai | Erdős and Gallai, 1960; Tripathi, Venugopalan and West, A short constructive proof, 2010 | <https://doi.org/10.1016/j.disc.2009.09.023> | <https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Gallai_theorem> |
| ErdosGallaiPaths | Erdős and Gallai, On maximal paths and circuits of graphs, 1959 | <https://doi.org/10.1007/bf02024498> | <https://arxiv.org/abs/2107.01416> |
| EstradaBounds | De la Peña, Gutman and Rada, Estimating the Estrada index, 2007 | <https://doi.org/10.1016/j.laa.2007.06.020> | <https://arxiv.org/abs/1810.04120> |
| FeitHigman | Feit and Higman, The nonexistence of certain generalized polygons, 1964 | <https://doi.org/10.1016/0021-8693(64)90028-6> | <https://en.wikipedia.org/wiki/Generalized_polygon> |
| Fiedler | Fiedler, Algebraic connectivity of graphs, 1973 | <https://doi.org/10.21136/cmj.1973.101168> | <https://arxiv.org/abs/1111.2897> |
| Folkman | Folkman, Regular line-symmetric graphs, 1967 | <https://doi.org/10.1016/s0021-9800(67)80069-3> | <https://arxiv.org/abs/1206.2033> |
| FourColor | Appel and Haken, 1977; Robertson, Sanders, Seymour and Thomas, 1997 | - | <https://en.wikipedia.org/wiki/Planar_graph> |
| Friendship | Erdős, Rényi and Sós, On a problem of graph theory, 1966 | - | <https://en.wikipedia.org/wiki/Friendship_graph> |
| Frucht | Frucht, Herstellung von Graphen mit vorgegebener abstrakter Gruppe, 1939 | - | <https://en.wikipedia.org/wiki/Frucht%27s_theorem> |
| Fullerene22 | Grünbaum and Motzkin, 1963 | - | <https://en.wikipedia.org/wiki/Fullerene> |
| Grotzsch | Grötzsch, 1959 | - | <https://en.wikipedia.org/wiki/Gr%C3%B6tzsch%27s_theorem> |
| HadwigerSurvey | Wagner, 1937; Robertson, Seymour and Thomas, Hadwiger's conjecture for K6-free graphs, 1993 | - | <https://en.wikipedia.org/wiki/Hadwiger_conjecture_(graph_theory)> |
| Heawood | Heawood, 1890; Ringel and Youngs, Solution of the Heawood map-coloring problem, 1968 | <https://doi.org/10.1073/pnas.60.2.438> | <https://en.wikipedia.org/wiki/Heawood_conjecture> |
| HoffmanChi | Hoffman, On eigenvalues and colorings of graphs, 1970 | - | <https://arxiv.org/abs/1210.7844> |
| HoffmanRatio | Haemers, Hoffman's ratio bound, 2021 | <https://doi.org/10.1016/j.laa.2021.02.010> | <https://arxiv.org/abs/2102.05529> |
| HoffmanSingleton | Hoffman and Singleton, On Moore graphs with diameters 2 and 3, 1960 | - | <https://en.wikipedia.org/wiki/Moore_graph> |
| HoltonMcKay | Holton and McKay, The smallest non-hamiltonian 3-connected cubic planar graphs have 38 vertices, 1988 | <https://doi.org/10.1016/0095-8956(88)90075-5> | <https://arxiv.org/abs/2101.00943> |
| HongBound | Hong, A bound on the spectral radius of graphs, 1988 | - | <https://arxiv.org/abs/2305.10290> |
| Hypohamiltonian | Aldred, McKay and Wormald, Small hypohamiltonian graphs, 1997 | - | <https://mathworld.wolfram.com/HypohamiltonianGraph.html> |
| IntegralCubic | Bussemaker and Cvetković, 1976; Schwenk, Exactly thirteen connected cubic graphs have integral spectra, 1978 | <https://doi.org/10.1007/bfb0070407> | <https://arxiv.org/abs/1011.6133> |
| InverseWiener | Gutman and Yeh, The sum of all distances in bipartite graphs, 1995 | - | <https://en.wikipedia.org/wiki/Wiener_index> |
| InverseWienerTrees | Wagner, A class of trees and its Wiener index, 2006; Wang and Yu, All but 49 numbers are Wiener indices of trees, 2006 | <https://doi.org/10.1007/s10440-006-9037-2> | <https://en.wikipedia.org/wiki/Wiener_index> |
| InverseZagreb | Inverse problem for Zagreb indices, 2018 | <https://doi.org/10.1007/s10910-018-0970-x> | <https://ijmc.kashanu.ac.ir/article_5269.html> |
| JacksonHam | Jackson, Hamilton cycles in regular 2-connected graphs, 1980 | <https://doi.org/10.1016/0095-8956(80)90042-8> | <https://arxiv.org/abs/1204.6457> |
| Konig | Kőnig, 1931 | - | <https://en.wikipedia.org/wiki/K%C5%91nig%27s_theorem_(graph_theory)> |
| Kuratowski | Kuratowski, 1930; Wagner, 1937 | - | <https://en.wikipedia.org/wiki/Planar_graph> |
| LaplacianSurvey | Fiedler, 1973; Anderson and Morley, Eigenvalues of the Laplacian of a graph, 1985 | <https://doi.org/10.1080/03081088508817681> | <https://arxiv.org/abs/1111.2897> |
| McCuaigShepherd | McCuaig and Shepherd, Domination in graphs with minimum degree two, 1989 | <https://doi.org/10.1002/jgt.3190130610> | <https://doi.org/10.1002/jgt.3190130610> |
| McKayDiameter | Mohar, Eigenvalues, diameter, and mean distance in graphs, 1991 | <https://doi.org/10.1007/bf01789463> | <https://www.math.ucdavis.edu/~saito/data/LapEig/mohar-diameter.pdf> |
| NashWilliams | Nash-Williams, Decomposition of finite graphs into forests, 1964 | <https://doi.org/10.1112/jlms/s1-39.1.12> | <https://arxiv.org/abs/1007.0316> |
| NikiforovSurvey | Nikiforov, Some inequalities for the largest eigenvalue of a graph, 2002 | <https://doi.org/10.1017/s0963548301004928> | <https://arxiv.org/abs/1107.1121> |
| OreDiameter | Ore, Diameters in graphs, 1968 | - | <https://arxiv.org/abs/2203.06978> |
| OreHamilton | Dirac, 1952; Ore, Note on Hamilton circuits, 1960 | - | <https://en.wikipedia.org/wiki/Ore%27s_theorem> |
| PawFree | Olariu, Paw-free graphs, 1988 | <https://doi.org/10.1016/0020-0190(88)90143-3> | <https://arxiv.org/abs/1911.03683> |
| PerfectGraph | Lovász, A characterization of perfect graphs, 1972 | <https://doi.org/10.1016/0095-8956(72)90045-7> | <https://en.wikipedia.org/wiki/Perfect_graph> |
| PetersenThm | Petersen, Die Theorie der regulären graphs, 1891 | - | <https://en.wikipedia.org/wiki/Petersen%27s_theorem> |
| PirzadaGutman | Pirzada and Gutman, Energy of a graph is never the square root of an odd integer, 2008 | <https://doi.org/10.2298/aadm0801118p> | <https://doi.org/10.2298/aadm0801118p> |
| PlanarAcyclic | Borodin, On acyclic colorings of planar graphs, 1979 | <https://doi.org/10.1016/0012-365x(79)90077-3> | <https://en.wikipedia.org/wiki/Acyclic_coloring> |
| PlanarBook | Yannakakis, Embedding planar graphs in four pages, 1989 | <https://doi.org/10.1016/0022-0000(89)90032-9> | <https://en.wikipedia.org/wiki/Book_embedding> |
| PlanarChoose | Thomassen, Every planar graph is 5-choosable, 1994 | <https://doi.org/10.1006/jctb.1994.1062> | <https://en.wikipedia.org/wiki/List_coloring> |
| PlanarClass | Vizing, 1965; Zhang, 2000; Sanders and Zhao, Planar graphs of maximum degree seven are class I, 2001 | <https://doi.org/10.1006/jctb.2001.2047> | <https://en.wikipedia.org/wiki/Edge_coloring> |
| PlanarCops | Aigner and Fromme, A game of cops and robbers, 1984 | <https://doi.org/10.1016/0166-218x(84)90073-8> | <https://en.wikipedia.org/wiki/Cop_number> |
| PlanarRegular | Schmeichel and Hakimi, On planar graphical degree sequences, 1977 | <https://doi.org/10.1137/0132048> | <https://users.math.msu.edu/users/magyarp/Math881-2006/RegularPlanar.pdf> |
| PlanarTwin | Hliněný and Jedelský, Twin-width of planar graphs is at most 8, 2025 | <https://doi.org/10.1137/23m1623823> | <https://arxiv.org/abs/2210.08620> |
| Plesnik | Plesník, 1975; Hellwig and Volkmann, Maximally edge-connected and vertex-connected graphs and digraphs: a survey, 2008 | <https://doi.org/10.1016/j.disc.2007.06.035> | <https://arxiv.org/abs/0803.3057> |
| Ramsey | Radziszowski, Small Ramsey numbers | <https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS1> | <https://en.wikipedia.org/wiki/Ramsey%27s_theorem> |
| Randic | Bollobás and Erdős, Graphs of extremal weights, 1998 | - | <https://arxiv.org/abs/1705.05963> |
| RankWidthBounds | Oum and Seymour, Approximating clique-width and branch-width, 2006 | <https://doi.org/10.1016/j.jctb.2005.10.006> | <https://arxiv.org/abs/1601.03800> |
| ReedDomination | Reed, Paths, stars and the number three, 1996 | <https://doi.org/10.1017/s0963548300002042> | <https://doi.org/10.1017/s0963548300002042> |
| Roberts | Roberts, On the boxicity and cubicity of a graph, 1969 | - | <https://arxiv.org/abs/0712.2688> |
| Salez | Salez, Every totally real algebraic integer is a tree eigenvalue, 2015 | <https://doi.org/10.1016/j.jctb.2014.09.001> | <https://arxiv.org/abs/1302.4423> |
| Seymour | Seymour, Nowhere-zero 6-flows, 1981 | <https://doi.org/10.1016/0095-8956(81)90058-7> | <https://arxiv.org/abs/2302.08625> |
| Smith | Smith, Some properties of the spectrum of a graph, 1970 | - | <https://arxiv.org/abs/2002.06082> |
| Snark | Tait, 1880 | - | <https://en.wikipedia.org/wiki/Snark_(graph_theory)> |
| SnarkOrders | Brinkmann, Goedgebeur, Hägglund and Markström, Generation and properties of snarks, 2013 | <https://doi.org/10.1016/j.jctb.2013.05.001> | <https://arxiv.org/abs/1206.6690> |
| SplitGraph | Földes and Hammer, Split graphs, 1977; Chvátal and Hammer, 1977 | - | <https://en.wikipedia.org/wiki/Split_graph> <https://en.wikipedia.org/wiki/Threshold_graph> |
| SRG | Scott, 1973; Delsarte, Goethals and Seidel, 1977; Brouwer and Van Lint, Strongly regular graphs and partial geometries, 1984 | <https://ir.cwi.nl/pub/1817/1817D.pdf> | <https://arxiv.org/abs/1812.05353> |
| SRGcases | Bussemaker, Haemers, Mathon and Wilbrink, 1989 (49); Wilbrink and Brouwer, 1983 (57); Azarija and Marc (75 and 95); Bondarenko, Prymak and Radchenko (76) | <https://doi.org/10.1016/s0195-6698(89)80014-9> | <https://arxiv.org/abs/1509.05933> <https://arxiv.org/abs/1603.02032> <https://arxiv.org/abs/1410.6748> |
| StanleyBound | Stanley, A bound on the spectral radius of graphs with e edges, 1987 | <https://doi.org/10.1016/0024-3795(87)90172-8> | <https://arxiv.org/abs/1208.1958> |
| Staton | Staton, Some Ramsey-type numbers and the independence ratio, 1979 | <https://doi.org/10.1090/s0002-9947-1979-0546922-6> | <https://arxiv.org/abs/1301.5296> |
| ThomassenBox | Thomassen, Interval representations of planar graphs, 1986 | <https://doi.org/10.1016/0095-8956(86)90061-4> | <https://arxiv.org/abs/cs/0605013> |
| TriangleFreeChi | Chvátal, The minimality of the Mycielski graph, 1974; Jensen and Royle, Small graphs with chromatic number 5: a computer search, 1995 | <https://doi.org/10.1002/jgt.3190190111> | <https://arxiv.org/abs/1707.07581> |
| TuranThm | Turán, 1941 | - | <https://en.wikipedia.org/wiki/Tur%C3%A1n%27s_theorem> |
| TutteArc | Tutte, A family of cubical graphs, 1947 | <https://doi.org/10.1017/s0305004100023720> | <https://arxiv.org/abs/1010.2546> |
| TuttePlanar | Tutte, A theorem on planar graphs, 1956 | <https://doi.org/10.1090/s0002-9947-1956-0081471-8> | <https://en.wikipedia.org/wiki/Hamiltonian_path> |
| VizingDomination | Vizing, A bound on the external stability number of a graph, 1965 | - | <https://arxiv.org/abs/2511.01719> |
| VTConn | Mader, 1971; Watkins, Connectivity of transitive graphs, 1970 | <https://doi.org/10.1016/s0021-9800(70)80005-9> | <https://en.wikipedia.org/wiki/Vertex-transitive_graph> |
| VTMatching | Godsil and Royle, Algebraic Graph Theory, 2001, section 3.5 | - | <https://arxiv.org/abs/1409.2117> |
| WilfClique | Wilf, Spectral bounds for the clique and independence numbers of graphs, 1986 | <https://doi.org/10.1016/0095-8956(86)90069-9> | <https://arxiv.org/abs/1107.1121> |
