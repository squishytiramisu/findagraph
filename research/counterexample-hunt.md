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

## What the engine needs for them

The aim is not code for one conjecture, but abilities that the next query can use as well.

| Ability | For |
|---|---|
| Search among unions of planar graphs | 1 |
| Keep the number of independent sets and cliques up to date while edges change | 1, and Ramsey graphs (58 to 60) |
| Forbid a set of cycle lengths, including long ones | 2 |
| Domination of large products | 3 |
| Search among lifts and Cayley graphs of any group | 2, 4 and 9 |
| Several threads | all |
