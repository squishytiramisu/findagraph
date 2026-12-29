# Performance case study

December 2026. How findagraph became about ten times faster on whole requests, what each idea contributed, and where it is still slow.

## Result

The benchmark has 55 requests of the kind the web page sends: named classics such as the McGee graph, large sparse graphs, impossible requests, and all formula presets at 10 and 24 vertices. Each runs with 10 seeds, so there are 550 runs. The time covers everything from the text of the request to the checked graph or the proof.

| | Before | After |
|---|---|---|
| All 550 runs, native | 14.1 s | 1.3 s |
| All 550 runs, WebAssembly in Node | 17.8 s | 1.8 s |
| Runs answered | 418 | 540 |
| Requests answered with every seed | 40 of 55 | 54 of 55 |
| Median time of a request | 6.1 ms | 0.55 ms |
| Requests with a median below 1 ms | 4 of 55 | 33 of 55 |
| `T(1, 2)` of a random graph with 20 vertices and 60% of the edges | 37 s | 2.3 s |

Compared request by request, the typical speedup is 16 times. Several requests that always failed now take 1 to 8 ms: 17 vertices without a clique or independent set of size 4, snarks, triangle-free graphs that need 4 colors, and strongly regular graphs.

Run it with `cargo run --release --example speed`. Times are from one 4-core cloud machine and vary by about 10% between runs. Nothing uses more than one thread.

## Where the time went

The first measurements contradicted the obvious guess, which was that evaluating properties is slow.

1. **Every request paid 3 to 5 ms for a failed proof.** Before searching, the theorem prover tried to show that the request is impossible. If it was possible, the prover always used up its whole work limit first. That was most of the time of an easy request.
2. **Hard requests failed because of where they searched, not how fast.** Speeding up a step 10 times does not help a search that has the wrong moves.
3. **Most steps are rejected**, and each rejected step still paid for a full evaluation.

So most of the gain comes from doing less, and only a small part from doing the same work faster.

## The ideas

### 1. Prove and search in turns

Of 2,203 random contradictions, 2,194 follow from plain propagation of theorems, which takes about 0.2 ms. Only 9 need the slow phase that tries values one by one. The prover is now split accordingly (`src/theory.rs`), and `src/portfolio.rs` alternates: a few search steps, the quick proof, a longer search, and the deep proof only for a request that is still open after 3,000 steps. A request takes about as long as the easier of the two ways to settle it.

Inside the prover, what holds for all graphs with `n` vertices is worked out once per `n` and kept, rules that this already settles are dropped, and only rules that read a changed value run again. On 6,000 random requests, the new prover refutes the same ones as the old, with the same explanations.

### 2. Let the theorems choose the search space

The quick proof is not wasted if it finds no contradiction. It ends with bounds on every property, and those say what all matching graphs have in common. If they fix the degree, the search uses only moves that keep degrees, even if the request never says "regular". If they imply that the graph is bipartite, no edge inside a side is ever tried. Bounds on edges, degrees, girth and diameter restrict the moves or give the search a smoother slope to follow.

### 3. Search among symmetric graphs too

Extreme graphs are often symmetric, and there are far fewer symmetric graphs. Beside the ordinary space, the search tries graphs with a rotation: 1 to 6 equal cycles of vertices, perhaps with one fixed vertex. A move adds or removes a whole orbit of edges. On 17 vertices with one cycle there are only 8 orbits, so 256 graphs, instead of `2^136`. This is no lookup table: it knows nothing about any particular graph, and the ordinary space keeps half of the steps.

### Unions of planar graphs

It is NP-hard to tell whether a graph is a union of two planar graphs, so it cannot be checked at every step. For `thickness<=2` the search holds the two planar graphs instead ([layers.rs](../src/layers.rs)). Both are triangulations, and a step flips one edge of one of them, which takes a table lookup. The union always has the property, and the answer lists the planar graphs, so that it is easy to check.

Together with the counts of independent sets below, one thread tries 9 to 25 million steps per second on 17 to 25 vertices. A union of two planar graphs on 24 vertices with no four independent ones takes 0.05 s. It needs at least 8 colours.

### Regular graphs with a rotation

If all degrees are the same and the query has one of the two words below, the symmetric search exchanges the ends of whole orbits of edges, so that the degrees and the rotation both stay ([lifts.rs](../src/lifts.rs)). `rotation=6` asks for a rotation that divides the vertices into blocks of 6, and `no_cycles=4+8+16` forbids cycles of these lengths. Their number is kept up to date: a changed edge closes the paths between its ends, and each path is put together from two halves. A cubic graph on 24 vertices without cycles of length 4 or 8 takes less than 0.1 s, and one on 90 vertices without cycles of length 4, 8 or 16 takes 0.6 s.

A query can also contain any formula over the parameters, written without spaces. `num_noncritical_edges` counts the edges whose removal leaves the independence number unchanged. So `n=41, rotation=41, regular=14, alpha=8, num_noncritical_edges==0` asks for a very symmetric graph in which every edge matters. It takes 0.25 s, and the first answer is the graph behind the [minimally tough graph](minimally-tough-graphs.md) with 82 vertices.

### Graphs made of pieces

A graph without cycles of length 4, 8 or 16 can be put together from small pieces: take a small cubic graph and replace each vertex by a piece with three ends. A cycle passes through a piece at most once, so only the lengths of the paths between its ends matter ([pieces.rs](../src/pieces.rs)). The engine lists the possible pieces itself. For cycles of length 4, 8 and 16, all of those with up to 9 vertices have 1, 3, 7 or 8. It then searches for the small graph and the choice of pieces together, in many short attempts, which takes one or two microseconds per step.

If a query has `no_cycles` and a smallest degree of 3, this search gets as much time as the ordinary one. The smallest known cubic graph without these cycles has 78 vertices ([Exoo](https://arxiv.org/abs/1403.5636)), and `n=78, regular=3, no_cycles=4+8+16` finds one in about 6 s on three threads. If some degrees may be larger, the smallest known one has 72 vertices ([Tušar](https://doi.org/10.5281/zenodo.24649874)), and `n=72, min_degree=3, no_cycles=4+8+16` finds one in about 20 s on four threads.

### 4. Decide first, then measure

Simulated annealing accepts a worse graph with a probability that depends on how much worse it is. Usually one measures the graph and then draws a random number. Drawing the number first gives the same distribution, and turns it into the largest penalty that would pass. Requirements are checked from cheap to expensive, and the step ends as soon as the sum passes the limit (`src/anneal.rs`).

### 5. Do not work anything out twice

- A hash of the edge set, updated with one exclusive-or per edge, finds the penalties of graphs seen before. At low temperature the search proposes the same neighbors again and again.
- Requirements share values: one breadth-first search serves diameter, radius and Wiener index, and one eigenvalue computation serves all spectral properties (`src/facts.rs`).
- Counts of short cycles are updated from the edge that changed. If short cycles are forbidden, half of the moves take an edge that lies on one.
- The best graph is restored from a list of changes, not copied at each improvement.

Bounds on the clique number and the independence number work the same way. The search counts the sets that are too large, and a changed edge only affects those that contain both of its ends. The count also shows the way much better than the size of the largest set. The slowest of ten searches for a graph that shows R(4,4) > 17 went from 5.9 ms to 0.55 ms.

### 6. A different exponent for dense graphs

The Tutte polynomial, reliability, colorings and flows are all values of the Potts model, a sum over ways to split the vertices into classes. The engine computes it by a [fold](categorical-engine.md) whose states are partitions of the open vertices. Their number grows faster than exponentially with the width, which is nearly `n` on a dense graph.

`src/cat/subsets.rs` uses vertex sets instead. The sum over splits into `q` classes is a `q`-th power in the algebra of disjoint unions. A zeta transform by set size turns that into `2^(n-1)` powers of short polynomials, at `n^2` operations each (Björklund, Husfeldt, Kaski and Koivisto, 2007). Fixing one vertex as the root divides out one factor `q`, so `q = 0` is an ordinary case, and that is the one that gives reliability. The signs would ruin floating point, so the arithmetic is modulo primes and the result is exact.

Which method wins cannot be known in advance. The fold starts, and stops once it has cost about as much as the other would.

| Random graph, `reliability(0.5)` | Before | After |
|---|---|---|
| 16 vertices, 60% of the edges | 0.33 s | 0.05 s |
| 18 vertices, 50% | 2.4 s | 0.30 s |
| 20 vertices, 60% | more than 40 s | 3.9 s |

These times, and the one for `T(1, 2)` above, were measured while other work was running, for both columns.

### 7. Small things that add up

Names of properties are looked up in hash tables. Products of small whole numbers skip the exact arithmetic. The last polynomial step runs on 8 vertex sets side by side. Compiling WebAssembly with SIMD and full link-time optimization was measured as well: no gain, so the build stays as it was.

## How the answers were checked

- 17,459 values of all properties on 77 graphs are identical to those of the old engine.
- Graphs found for the formula presets and for 24 command line requests were evaluated again by the **old** program, and no violation was found.
- The new counting method matches deletion and contraction on small graphs, and the fold on dense ones.
- Every graph is still verified from scratch before it is reported, whatever the shortcuts said.
- All tests pass, in optimized and unoptimized builds.

## What is still slow

- **5-regular with diameter 2 on 24 vertices** is the one benchmark request that is not answered in the default 18,000 steps. It succeeded in 1 of 10 runs before and in none now. The command line, with more steps, finds it in about 0.1 s.
- **4-regular with girth 5 on 19 vertices** went from 4.5 to 5.7 ms, because the only such graph, the Robertson graph, is outside most of the added spaces.
- **Skewness, maximum modularity, rank-width and vertex integrity** are unchanged. Skewness can take minutes on dense graphs from about 12 vertices.
- **Tutte and reliability** still need the fold beyond 21 vertices, so dense graphs of that size remain out of reach.
- **Formulas that count colorings or homomorphisms** cost about 0.1 ms per step at 24 vertices.
- The speed is measured, not proved. VISION.md asks for proofs that the algorithm is fast, and there are none yet.
