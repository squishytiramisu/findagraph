# Ten conjectures to attack

These ten are where the search for counterexamples starts. For each one a single finite graph (or pair of graphs) would settle it, no such graph is known, and somebody has given a reason to doubt the statement. The reason is quoted in our own words with its source, because "suspected to be false" means something different for each of them. The numbers are those of the [list of open problems](OPEN_PROBLEMS.md), where the status of each is kept. All were checked on 29 December 2026.

| | Conjecture | A counterexample | Who doubts it, and why | What is ruled out |
|---|---|---|---|---|
| 1 | [Earth–Moon](OPEN_PROBLEMS.md): 9 colours are enough for a union of two planar graphs (79) | Two planar graphs on the same vertices whose union needs 10 colours | Gethner conjectured in 2018 that the answer is 11 ([Wikipedia](https://en.wikipedia.org/wiki/Earth%E2%80%93Moon_problem)) | Independence number 2 ([2609.28102](https://arxiv.org/abs/2609.28102)). Independence number 3 on 28 vertices is claimed in an [unrefereed note](https://rstation.ai/problems/earth_moon) |
| 2 | Erdős–Gyárfás: minimum degree 3 forces a cycle whose length is a power of 2 (70) | Such a graph without one | The authors of the question expected a counterexample ([Erdős Problem 64](https://www.erdosproblems.com/64)). Their stronger belief, that no minimum degree is enough, is refuted (Liu and Montgomery) | Up to 40 vertices, bipartite up to 66, cubic up to 48 ([2609.28594](https://arxiv.org/abs/2609.28594)) |
| 3 | Vizing: γ(G □ H) ≥ γ(G) γ(H) (115) | Two graphs whose product is dominated by fewer vertices | A few researchers suspect it is false, because very different families of graphs reach equality ([survey](https://doi.org/10.1002/jgt.20565), last section) | One graph with γ ≤ 3 |
| 4 | Lovász: connected vertex-transitive graphs have a Hamiltonian path (86) | One without | Babai conjectured the opposite: infinitely many Cayley graphs whose longest cycle misses a fixed share of the vertices ([2603.08675](https://arxiv.org/abs/2603.08675), introduction) | Dense Cayley graphs; cycles of length n^(1−o(1)) always exist ([2609.38135](https://arxiv.org/abs/2609.38135)) |
| 5 | Berge–Fulkerson: six perfect matchings cover each edge of a bridgeless cubic graph twice (98) | A snark without them | It followed from the Petersen colouring conjecture, which is now disproved. The authors say that it might be false as well ([2608.10028](https://arxiv.org/abs/2608.10028)) | See our results T1 and T13 |
| 6 | 5-cycle double cover: five even subgraphs cover each edge of a bridgeless graph twice | A snark without them | The same source, in the same sentence | |
| 7 | Reconstruction: a graph is determined by its vertex-deleted subgraphs (103) | Two graphs with the same ones | Stockmeyer, who disproved it for directed graphs, asked for more serious attempts at counterexamples ([Wikipedia](https://en.wikipedia.org/wiki/New_digraph_reconstruction_conjecture)) | Up to 13 vertices ([2102.01942](https://arxiv.org/abs/2102.01942)) |
| 8 | Six colours are enough for the plane (26 is the step before it) | A unit-distance graph that needs 7 colours | Soifer conjectures that the plane needs 7 ([article](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/soifer.pdf)) | Even a graph that needs 6 is only [reported to exist](https://mathworld.wolfram.com/Hadwiger-NelsonProblem.html), without an example |
| 9 | Minimally t-tough graphs have minimum degree at most c·t, for some constant c | For a given c, a minimally tough graph above it. The record is c = 6 | The authors who ask the question conjecture that no constant works ([2505.08131](https://arxiv.org/abs/2505.08131), section 4) | |
| 10 | Fan–Raspaud: three perfect matchings of a bridgeless cubic graph have no common edge (99) | A snark where every three share one | The weakest case here: nobody was found who doubts it directly. It is a consequence of number 5, so it lost the same support | See our results on it |

A single graph refutes numbers 1 to 8 and 10. Number 9 is refuted only by a sequence of graphs, so a single graph can only raise the record.

## Searches so far

All were made on 29 December 2026. None found a counterexample, and none proves that there is none: these are random searches, not exhaustive ones.

**Earth–Moon (1).** The best known unions of two planar graphs have at most 2 independent vertices for every 17 vertices. A union on 26 vertices without 4 independent ones, or on 35 without 5, would have a smaller share. That is a step towards 10 colours, not a counterexample yet: both need 9. Neither was found.

| Vertices | Sets to avoid | Steps | Fewest sets left |
|---|---|---|---|
| 26 | 4 independent vertices | 3.6 · 10¹⁰ | 2 |
| 35 | 5 independent vertices | 8 · 10⁹ | 327; an earlier program with another cooling schedule reached 18 |

The same search finds graphs with 25 vertices and no 4 independent ones, but only in some runs. They need 9 colours, which was known.

**Erdős–Gyárfás (2).** Let f(k) be the smallest number of vertices of a cubic graph without cycles of length 4, 8, ..., 2^k. The conjecture is false for cubic graphs exactly if f(k) < 2^(k+1) for some k. Known are f(3) = 24, 54 ≤ f(4) ≤ 78 ([2609.04686](https://arxiv.org/abs/2609.04686)) and f(5) ≤ 370 ([preprint](https://doi.org/10.5281/zenodo.23886386), not refereed). Without the condition that the graph is cubic, 72 vertices are enough for k = 4 ([data](https://doi.org/10.5281/zenodo.24649874), not refereed). So a counterexample is far from anything known, and a smaller graph for one k would be progress.

Cubic graphs with a rotation were searched on 54 to 78 vertices, for 40 pairs of a number of vertices and a block size, with 170 s of processor time for each, after a two-hour search of processor time with an earlier program. None without cycles of length 4, 8 and 16 was found. With 90 vertices and blocks of 6 there is one, which takes 0.6 s, and with 96 vertices and blocks of 12 another. The known graph with 78 vertices was not found this way, so the result for smaller graphs is weak evidence.

The known records are made by putting pieces in place of the vertices of a small cubic graph. The engine now searches among such graphs, with all pieces of up to 9 vertices with three ends and at most one vertex of degree 4. It finds graphs of both record sizes from a plain query: `n=78, regular=3, no_cycles=4+8+16` takes about 6 s, and `n=72, min_degree=3, no_cycles=4+8+16` about 20 s. The same queries for cubic graphs on 70, 72, 74 and 76 vertices, and for smallest degree 3 on 64, 66 and 68 to 71 vertices, ran for 112 s each on two threads and found nothing. So a smaller graph probably needs other pieces, with more than three ends or more vertices of large degree. A separate program cut parts of up to 15 vertices out of both record graphs and filled the holes again, about 800,000 times with success, and never ended with fewer vertices.

**Vizing (3).** A first program changed two graphs with 8 to 14 vertices and domination number at least 4, and a set of 15 vertices of their product, all at once. At least one vertex of the product was always left undominated. With 16 vertices the same program dominates products of graphs with 8 and 9 vertices within seconds, as Vizing's conjecture allows. This program is not part of the engine yet.

**Berge–Fulkerson, 5-cycle double cover and Fan–Raspaud (5, 6 and 10).** These were not searched at random. The engine lists what the open edges of all pieces of cubic graphs can look like, as long as only a few edges are open at a time. The list is finite, so the answer is exact: Berge–Fulkerson and Fan–Raspaud hold for all bridgeless cubic graphs with carving width at most 5, and 5-cycle double covers exist up to width 6. The method and its proof are in [Cubic multipoles](../docs/cubic-multipoles.md#7-all-graphs-of-small-carving-width). A counterexample has a larger width. For the first and the last conjecture with width 6 the list was still growing after several minutes.

## What the engine needs for them

The aim is not code for one conjecture, but abilities that the next query can use as well.

| Ability | For |
|---|---|
| Search among unions of planar graphs | 1 |
| Keep the number of independent sets and cliques up to date while edges change | 1, and Ramsey graphs (58 to 60) |
| Forbid a set of cycle lengths, including long ones (`no_cycles=`) | 2 |
| All pieces of cubic graphs with few open edges (`--closure`) | 5, 6 and 10 |
| Search among graphs with a rotation (`rotation=`) | 2 and 4 |
| Search among graphs made of small pieces | 2, and snarks (5, 6 and 10) |
| Domination of large products | 3 |
| Search among lifts and Cayley graphs of any group | 2, 4 and 9 |
| Several threads | all |
