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
| 9 | Minimally t-tough graphs have minimum degree at most c·t, for some constant c | For a given c, a minimally tough graph above it. The record was c = 6. **Settled: no c works**, see below | The authors who ask the question conjecture that no constant works ([2505.08131](https://arxiv.org/abs/2505.08131), section 4) | |
| 10 | Fan–Raspaud: three perfect matchings of a bridgeless cubic graph have no common edge (99) | A snark where every three share one | The weakest case here: nobody was found who doubts it directly. It is a consequence of number 5, so it lost the same support | See our results on it |

A single graph refutes numbers 1 to 8 and 10. Number 9 is refuted only by a sequence of graphs, so a single graph can only raise the record.

## Searches so far

All were made on 29 December 2026. One of them led to a disproof, of number 9. The others found no counterexample. Unless stated otherwise they are random searches, which do not prove that there is none.

**Earth–Moon (1).** The best known unions of two planar graphs have at most 2 independent vertices for every 17 vertices. A union on 26 vertices without 4 independent ones, or on 35 without 5, would have a smaller share. That is a step towards 10 colours, not a counterexample yet: both need 9. Neither was found.

| Vertices | Sets to avoid | Steps | Fewest sets left |
|---|---|---|---|
| 26 | 4 independent vertices | 3.6 · 10¹⁰ | 2 |
| 35 | 5 independent vertices | 8 · 10⁹ | 327; an earlier program with another cooling schedule reached 18 |

The same search finds graphs with 25 vertices and no 4 independent ones, but only in some runs. They need 9 colours, which was known.

**Erdős–Gyárfás (2).** Let f(k) be the smallest number of vertices of a cubic graph without cycles of length 4, 8, ..., 2^k. The conjecture is false for cubic graphs exactly if f(k) < 2^(k+1) for some k. Known are f(3) = 24, 54 ≤ f(4) ≤ 78 ([2609.04686](https://arxiv.org/abs/2609.04686)) and f(5) ≤ 370 ([preprint](https://doi.org/10.5281/zenodo.23886386), not refereed). Without the condition that the graph is cubic, 72 vertices are enough for k = 4 ([data](https://doi.org/10.5281/zenodo.24649874), not refereed). So a counterexample is far from anything known, and a smaller graph for one k would be progress.

Cubic graphs with a rotation were searched on 54 to 78 vertices, for 40 pairs of a number of vertices and a block size, with 170 s of processor time for each, after a two-hour search of processor time with an earlier program. None without cycles of length 4, 8 and 16 was found. With 90 vertices and blocks of 6 there is one, which takes 0.6 s, and with 96 vertices and blocks of 12 another. The known graph with 78 vertices was not found this way, so the result for smaller graphs is weak evidence.

The known records are made by putting pieces in place of the vertices of a small cubic graph. The engine now searches among such graphs, with all pieces of up to 9 vertices with three ends and at most one vertex of degree 4. It finds graphs of both record sizes from a plain query: `n=78, regular=3, no_cycles=4+8+16` takes about 6 s, and `n=72, min_degree=3, no_cycles=4+8+16` about 20 s. The same queries for cubic graphs on 70, 72, 74 and 76 vertices, and for smallest degree 3 on 64, 66 and 68 to 71 vertices, ran for 112 s each on two threads and found nothing. So a smaller graph probably needs other pieces, with more than three ends or more vertices of large degree. A separate program cut parts of up to 15 vertices out of both record graphs and filled the holes again, about 800,000 times with success, and never ended with fewer vertices.

A separate program searched cubic graphs with other groups of symmetries, 625 groups in all, among them many that are not commutative. On 54 to 94 vertices it found none without cycles of length 4, 8 and 16 in 19 minutes of processor time, and with 96 vertices it found one. For k = 5 the engine ran on 340, 366 and 370 vertices for 75 s each on six threads, beside other work, and found nothing.

**Vizing (3).** A first program changed two graphs with 8 to 14 vertices and domination number at least 4, and a set of 15 vertices of their product, all at once. At least one vertex of the product was always left undominated. With 16 vertices the same program dominates products of graphs with 8 and 9 vertices within seconds, as Vizing's conjecture allows. This program is not part of the engine yet.

If all vertices of both graphs have the same degree, there is little room for a counterexample. For all pairs of the 1,058 circulant graphs with 8 to 26 vertices, at most five different distances and domination number at least 4, the inequality already follows from counting how many vertices one vertex dominates. A second program therefore took 400,000 random graphs with 10 to 26 vertices that have a rotation but different degrees. For all of them the domination number is at least 4 and exceeds the number of vertices with pairwise disjoint closed neighbourhoods by 2 or more, because otherwise a known theorem may apply. In about 410,000 attempts with random pairs, a set with one vertex less than γ(G) γ(H) always left at least 4 vertices of the product undominated.

**Berge–Fulkerson, 5-cycle double cover and Fan–Raspaud (5, 6 and 10).** These were not searched at random. The engine lists what the open edges of all pieces of cubic graphs can look like, as long as only a few edges are open at a time. The list is finite, so the answer is exact: Berge–Fulkerson and Fan–Raspaud hold for all bridgeless cubic graphs with carving width at most 5, and 5-cycle double covers exist up to width 6. The method and its proof are in [Cubic multipoles](../docs/cubic-multipoles.md#7-all-graphs-of-small-carving-width). A counterexample has a larger width. For the first and the last conjecture with width 6 the list was still growing after several minutes.

**Minimally tough graphs (9): settled.** No constant works. For every rational t > 3, minimally t-tough graphs can have any minimum degree. This is [proved in Lean](../docs/minimally-tough-graphs.md). Small graphs show it as well: one with 82 vertices has ratio 6.79, where the record was 6. The idea came from a search among circulant graphs in which every edge is critical for the independence number: the best graphs of each size had one pattern. The engine can now do this search from a plain query: `n=41, rotation=41, regular=14, alpha=8, num_noncritical_edges==0` finds the graph behind the one with 82 vertices in 0.25 s.

**Lovász (4).** A separate program made random permutation groups and took the orbits of pairs as edges, which gives vertex-transitive graphs. It tried about 680 connected ones of degree 3 to 6 with 20 to 3,960 vertices, and found a Hamiltonian path in each. Only 34 of them were cubic, so this is a small sample. It is not part of the engine yet.

**Reconstruction (7).** A first program climbed towards pairs of graphs with many equal vertex-deleted subgraphs. With 14 to 18 vertices it reached 3 or 4 equal ones, while pairs with 8 to 10 are known for these sizes. So this search is too weak to say anything, and it needs another idea: start from the known pairs.

**Plane colouring (8): not searched.** A unit-distance graph that needs 7 colours has thousands of vertices: more than 6,197 by Pritikin (1998), at least 6,993 with a later improvement by Parts ([2501.18527](https://arxiv.org/abs/2501.18527)), and more than 18,132 by a [preprint](https://globalresearchspace.com/space?star=W7253632519) that is not refereed. No graph that needs 6 colours has been written down either. So the search on this computer would have no realistic chance.

**Petersen colouring, as a test.** This conjecture is disproved, so it shows what `--closure` can find. With width 5 the engine finds a counterexample by itself within half an hour. A separate program that sorts the pieces by their number of vertices finds that a counterexample of carving width at most 5 has more than 100 vertices (one program only). The [known one](https://arxiv.org/abs/2608.10028) with 52 vertices therefore has a larger width.

## Second hunt: problems by Hungarian mathematicians

Made on 30 December 2026 with ten Claude agents, five that searched and five that proved, built and checked. The famous conjectures are still open. Four results came out of it, all in the [catalog](../results/README.md).

| Problem | What was done | Result |
|---|---|---|
| Lovász 1975: some r − 1 vertices lower the matching number of an r-partite hypergraph | Search among families of words with a symmetry of the parts, then SAT | Known to be false for r = 3 and 4. **Much smaller counterexamples, and explicit ones for r = 5, 6, 7 and 9**, proved in Lean ([T26](../docs/lovasz-ryser.md)). r = 8 is impossible for the most symmetric constructions of this kind, and r = 10 gave no answer |
| Caro, Petruševski, Škrekovski, Tuza: odd independent sets in outerplanar graphs | All pieces of outerplanar graphs, with tables of best values | **Answered: n/7 is right** ([T27](../docs/odd-independent-sets.md)) |
| Erdős–Gyárfás | All pieces up to a carving width, described by the lengths of their paths | **No counterexample up to width 5, or 6 for cubic graphs** ([T28](../docs/cubic-multipoles.md#cycle-lengths-instead-of-labels)) |
| Longest cycles without a common vertex | Two copies of a known graph for longest paths | **Six instead of seven** ([T29](../docs/six-longest-cycles.md)) |
| Longest paths without a common vertex | For each small skeleton, all choices of edge lengths at once | Nothing for 3, 4 or 5 paths. No cubic skeleton with up to 16 vertices works even for 6 paths. The test is exact, except that for 6 paths it uses rounded arithmetic |
| Tuza: all triangles can be destroyed with 2ν edges | All graphs with up to 10 vertices, circulant graphs with 11 to 24 vertices and at most 128 edges, 1.4 million random symmetric graphs with 12 to 16 vertices | Nothing. The best ratio other than edge-disjoint unions of K₄ and K₅ is 13/7, with 13 vertices |
| Gallai: ⌈n/2⌉ paths | All connected graphs with 5 to 10 vertices | Nothing |
| Ryser, and Gyárfás on covers by monochromatic components | Reading only | Not searched |

Five more questions from recent papers were checked for small graphs with one program each, without a counterexample:

- **Majority C-colourings** ([2604.20752](https://arxiv.org/abs/2604.20752)): in a graph where every edge matters, deleting an edge never lowers the number of colours for one edge and raises it for another. True for up to 10 vertices.
- **4-crumby colourings of subcubic graphs** ([2609.30893](https://arxiv.org/abs/2609.30893)): they exist for up to 13 vertices.
- **Components of radius 1 or 2 in cubic graphs** (same paper): true for 20 vertices. Up to 18 was known.
- **Strong majority edge colourings of Eulerian graphs with 3 colours** ([2607.00212](https://arxiv.org/abs/2607.00212)): true for up to 10 vertices.
- **Majority C-colourings of torus grids** ([2608.27669](https://arxiv.org/abs/2608.27669)): the formula is right for seven sizes. 7 × 9 and 7 × 14 gave no answer.

**What worked.** Two of the four results came from describing small pieces completely and joining them, not from random search. Such a list ends in a counterexample or in a proof for all sizes. The engine can now do this for cycle lengths (`--closure no_cycles=...`). The same with tables of best values, as for outerplanar graphs, is not in the engine yet.

## What the engine needs for them

The aim is not code for one conjecture, but abilities that the next query can use as well.

| Ability | For |
|---|---|
| Search among unions of planar graphs | 1 |
| Keep the number of independent sets and cliques up to date while edges change | 1, and Ramsey graphs (58 to 60) |
| Forbid a set of cycle lengths, including long ones (`no_cycles=`) | 2 |
| All pieces of cubic graphs with few open edges (`--closure`) | 5, 6 and 10 |
| All pieces with few open edges by the lengths of their paths (`--closure no_cycles=`) | 2 |
| All pieces with tables of best values | domination and independence questions |
| Search among graphs with a rotation (`rotation=`) | 2 and 4 |
| Search among graphs made of small pieces | 2, and snarks (5, 6 and 10) |
| Domination of large products | 3 |
| Search among lifts and Cayley graphs of any group | 2, 4 and 9 |
| Several threads | all |
