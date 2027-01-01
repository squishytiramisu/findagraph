# Performance

`cargo run --release --example speed` runs 55 requests of the kind that the web page sends: named graphs such as the McGee graph, large sparse graphs, impossible requests, and all formula presets at 10 and 24 vertices. Each runs with 10 seeds and the default 18,000 steps. The time covers everything from the text of the request to the checked graph or the proof. Measured in December 2026 on one thread of a cloud machine, with about 10% difference between runs:

| | |
|---|---|
| All 550 runs, native | 1.3 s |
| All 550 runs, WebAssembly in Node | 1.8 s |
| Runs answered | 540 |
| Requests answered with every seed | 54 of 55 |
| Median time of a request | 0.55 ms |

## What makes it fast

### Prove and search in turns

Of 2,203 random contradictions, 2,194 follow from plain propagation of theorems, which takes about 0.2 ms. Only 9 need the slow phase that tries values one by one. So `src/search/portfolio.rs` alternates: a few search steps, the quick proof, a longer search, and the deep proof only for a request that is still open after 3,000 steps. A request takes about as long as the easier of the two ways to settle it.

Inside the prover (`src/proof/theory.rs`), what holds for all graphs with `n` vertices is worked out once per `n` and kept, rules that this already settles are dropped, and only rules that read a changed value run again.

### Let the theorems choose the search space

If the quick proof finds no contradiction, it ends with bounds on every property. If they fix the degree, the search uses only moves that keep degrees, even if the request never says "regular". If they imply that the graph is bipartite, no edge inside a side is ever tried. Bounds on edges, degrees, girth and diameter restrict the moves or enter the penalty.

### Search among symmetric graphs too

Beside the ordinary space, the search tries graphs with a rotation: 1 to 6 equal cycles of vertices, perhaps with one fixed vertex. A move adds or removes a whole orbit of edges. On 17 vertices with one cycle there are 8 orbits, so 256 graphs instead of `2^136`. The ordinary space keeps half of the steps.

### Unions of planar graphs

It is NP-hard to tell whether a graph is a union of two planar graphs, so it cannot be checked at every step. For `thickness<=2` the search holds the two planar graphs instead ([layers.rs](../src/search/layers.rs)). Both are triangulations, and a step flips one edge of one of them, which takes a table lookup. The union always has the property, and the answer lists the planar graphs, so that it is easy to check.

Together with the counts of independent sets below, one thread tries 9 to 25 million steps per second on 17 to 25 vertices. A union of two planar graphs on 24 vertices with no four independent ones takes 0.05 s. It needs at least 8 colours.

### Regular graphs with a rotation

If all degrees are the same and the query has one of the two words below, the symmetric search exchanges the ends of whole orbits of edges, so that the degrees and the rotation both stay ([lifts.rs](../src/search/lifts.rs)). `rotation=6` asks for a rotation that divides the vertices into blocks of 6, and `no_cycles=4+8+16` forbids cycles of these lengths. Their number is kept up to date: a changed edge closes the paths between its ends, and each path is put together from two halves. A cubic graph on 24 vertices without cycles of length 4 or 8 takes less than 0.1 s, and one on 90 vertices without cycles of length 4, 8 or 16 takes 0.6 s.

A query can also contain any formula over the parameters, written without spaces. `num_noncritical_edges` counts the edges whose removal leaves the independence number unchanged. So `n=41, rotation=41, regular=14, alpha=8, num_noncritical_edges==0` asks for a very symmetric graph in which every edge matters. It takes 0.25 s, and the first answer is the graph behind the [minimally tough graph](minimally-tough-graphs.md) with 82 vertices.

### Graphs made of pieces

A graph without cycles of length 4, 8 or 16 can be put together from small pieces: take a small cubic graph and replace each vertex by a piece with three ends. A cycle passes through a piece at most once, so only the lengths of the paths between its ends matter ([pieces.rs](../src/search/pieces.rs)). The engine lists the possible pieces itself. For cycles of length 4, 8 and 16, all of those with up to 9 vertices have 1, 3, 7 or 8. It then searches for the small graph and the choice of pieces together, in many short attempts, which takes one or two microseconds per step.

If a query has `no_cycles` and a smallest degree of 3, this search gets as much time as the ordinary one. The smallest known cubic graph without these cycles has 78 vertices ([Exoo](https://arxiv.org/abs/1403.5636)), and `n=78, regular=3, no_cycles=4+8+16` finds one in about 6 s on three threads. If some degrees may be larger, the smallest known one has 72 vertices ([Tušar](https://doi.org/10.5281/zenodo.24649874)), and `n=72, min_degree=3, no_cycles=4+8+16` finds one in about 20 s on four threads.

### Decide first, then measure

Simulated annealing accepts a worse graph with a probability that depends on how much worse it is. Usually one measures the graph and then draws a random number. Drawing the number first gives the same distribution, and turns it into the largest penalty that would pass. Requirements are checked from cheap to expensive, and the step ends as soon as the sum passes the limit (`src/search/anneal.rs`).

### Do not work anything out twice

- A hash of the edge set, updated with one exclusive-or per edge, finds the penalties of graphs seen before. At low temperature the search proposes the same neighbors again and again.
- Requirements share values: one breadth-first search serves diameter, radius and Wiener index, and one eigenvalue computation serves all spectral properties (`src/search/facts.rs`).
- Counts of short cycles are updated from the edge that changed. If short cycles are forbidden, half of the moves take an edge that lies on one.
- The best graph is restored from a list of changes, not copied at each improvement.

Bounds on the clique number and the independence number work the same way. The search counts the sets that are too large, and a changed edge only affects those that contain both of its ends. The count also tells two graphs apart whose largest sets have the same size.

### Dense graphs: vertex sets instead of partitions

The Tutte polynomial, reliability, colorings and flows are all values of the Potts model, a sum over ways to split the vertices into classes. The engine computes it by a [fold](categorical-engine.md) whose states are partitions of the open vertices. Their number grows faster than exponentially with the width, which is nearly `n` on a dense graph.

`src/cat/subsets.rs` uses vertex sets instead. The sum over splits into `q` classes is a `q`-th power in the algebra of disjoint unions. A zeta transform by set size turns that into `2^(n-1)` powers of short polynomials, at `n^2` operations each (Björklund, Husfeldt, Kaski and Koivisto, 2007). Fixing one vertex as the root divides out one factor `q`, so `q = 0` is an ordinary case, and that is the one that gives reliability. The signs would ruin floating point, so the arithmetic is modulo primes and the result is exact.

Which method wins cannot be known in advance. The fold starts, and stops once it has cost about as much as the other would.

| Random graph | Value | Time |
|---|---|---|
| 16 vertices, 60% of the edges | `reliability(0.5)` | 0.05 s |
| 18 vertices, 50% | `reliability(0.5)` | 0.30 s |
| 20 vertices, 60% | `reliability(0.5)` | 3.9 s |
| 20 vertices, 60% | `tutte(1,2)` | 2.3 s |

Compiling WebAssembly with SIMD and full link-time optimization was measured and gave no gain.

## What is still slow

- **5-regular with diameter 2 on 24 vertices** is the one benchmark request that is not answered in the default 18,000 steps. None of 10 runs found it. The command line, with more steps, finds it in about 0.1 s.
- **Skewness** can take minutes on dense graphs from about 12 vertices.
- **Tutte and reliability** still need the fold beyond 21 vertices, so dense graphs of that size remain out of reach.
- **Formulas that count colorings or homomorphisms** cost about 0.1 ms per step at 24 vertices.
- **No running time is proved.**
