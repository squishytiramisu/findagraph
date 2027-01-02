# findagraph

Theorems about graphs, many of them proved in Lean 4, and a fast engine that finds a graph with the properties you ask for or proves that none exists.

**[Results](https://squishytiramisu.github.io/findagraph/results/)** · **[Find a graph in the browser](https://squishytiramisu.github.io/findagraph/)** · **[Documents](https://squishytiramisu.github.io/findagraph/docs/)**

<p align="center">
  <a href="https://squishytiramisu.github.io/findagraph/#g6=~%3F%40Q%3F%3F%3FC%40%3FG%3F_%40%3F%40%3F%3F_%3FGC%40%3FoCB_GF_GFoCB%7B%40%3F~_GF%7D%3F_%5E%7B%40%3F~%7B%40%3F~%7D%3F_%5E~_GB~%7B%40%3FN~oC%3F%5E~_G%3F%5E~_G%3FN~oC%3FB~%7B%40%3F%3F%5E~_GC%40~%7D%3F_GB~%7B%40%3FGB~%7B%40%3FC%40~%7D%3F_%40%3F%5E~_G%3FGB~%7B%40%3F%3F_N~oC%3F%40%3F%5E~_G%3F%40%3F%5E~_G%3F%3F_N~oC%3F%3FGB~%7B%40%3F%3F%40%3F%5E~_G%3F%3FC%40~%7D%3F_%3F%3FGB~%7B%40%3F_%3FGB~%7B%40%3FO%3FC%40~%7D%3F_C%3F%40%3F%5E~_G%3F_%3FGB~%7B%40%3FA%3F%3F_N~oC%3FC%3F%40%3F%5E~_G%3FC%3F%40%3F%5E~_G%3FA%3F%3F_N~oCA%3F_%3FGB~%7B%40%3FoC%3F%40%3F%5E~_GF%3FO%3FC%40~%7D%3F_%5D%3F_%3FGB~%7B%40%3F%7D%3F_%3FGB~%7B%40%3F~%3FO%3FC%40~%7D%3F_%5EoC%3F%40%3F%5E~_GF%7D%3F_%3FGB~%7B%40%3F~wA%3F%3F_N~oCB~oC%3F%40%3F%5E~_GF~oC%3F%40%3F%5E~_GF~wA%3F%3F_N~oC%40~%7D%3F_%3FGB~%7B%40%3FN~oC%3F%40%3F%5E~_G%3F~~%3FO%3FC%40~%7D%3F_%40~%7D%3F_%3FGB~%7B%40%3F%40~%7D%3F_%3FGB~%7B%40%3F%3F~~%3FO%3FC%40~%7D%3F_%3FN~oC%3F%40%3F%5E~_GC%40~%7D%3F_%3FGB~%7B%40%3FOF~wA%3F%3F_N~oC%3F_N~oC%3F%40%3F%5E~_G%3F_N~oC%3F%40%3F%5E~_G%3FOF~wA%3F%3F_N~oC%3FC%40~%7D%3F_%3FGB~%7B%40%3F%3F_N~oC%3F%40%3F%5E~_G%3F"><img src="docs/tough-graph-82.svg" width="640" alt="A graph with 82 vertices on two rings and 1,148 edges, colored by their distance around the ring"></a>
</p>

A graph found here: 82 vertices, each with 28 neighbours. Its toughness is 33/8, and deleting any of its 1,148 edges lowers it ([T25](https://squishytiramisu.github.io/findagraph/results/t25/)). Click the picture to open the graph in the browser.

## Results

<!-- results:start, written by `cargo run --release -p findagraph-site -- lists` -->

136 results were proved or computed in this project, 124 of them in Lean. 94 are exact rules, and some are formal proofs of known theorems, which are marked as known. **[Search all results](https://squishytiramisu.github.io/findagraph/results/)** by name, parameter or symbol, or read the [complete list](results/README.md).

### Highlights

- **[A smallest counterexample to the Berge-Fulkerson conjecture does not contain the Petersen graph minus three disjoint edges](https://squishytiramisu.github.io/findagraph/results/t1/)**<br>
  Let G be a counterexample to the Berge-Fulkerson conjecture with the fewest vertices among all bridgeless cubic multigraphs. Then G does not contain the Petersen graph minus three pairwise disjoint edges as a subgraph, induced or not. *Proved in Lean · No earlier statement found*
- **[Small counterexamples to Lovász's strong form of Ryser's conjecture](https://squishytiramisu.github.io/findagraph/results/t26/)**<br>
  For r = 3, 4, 5, 6, 7 and 9 there is an r-partite r-uniform hypergraph in which no r − 1 vertices can be deleted to lower the matching number. These have 15, 20, 30, 42, 56 and 90 vertices. For r = 3, 4 and 5 no such hypergraph has fewer vertices. *Proved in Lean · No earlier statement found*
- **[Every outerplanar graph has an odd independent set of at least n/7 vertices](https://squishytiramisu.github.io/findagraph/results/t27/)**<br>
  Every outerplanar graph with n vertices has an independent set S with at least n/7 vertices such that every vertex outside S has no neighbour in S or an odd number of them. The constant 1/7 is best possible. *Checked by computer · No earlier statement found*
- **[The connected domination number is at most the Roman domination number plus the induced matching number minus 2](https://squishytiramisu.github.io/findagraph/results/i205/)**<br>
  Every connected graph with at least two vertices satisfies γ\_c ≤ γ\_R + im − 2, where γ\_c is the connected domination number, γ\_R the Roman domination number and im the induced matching number. *Proved in Lean · No earlier statement found*
- **[The total domination number is at most the domination number plus the induced matching number](https://squishytiramisu.github.io/findagraph/results/i204/)**<br>
  Every graph without isolated vertices satisfies γ\_t ≤ γ + im, where γ\_t is the total domination number, γ the domination number and im the induced matching number. *Proved in Lean · No earlier statement found*
- **[The Roman domination number is at most the independent domination number plus the edge domination number](https://squishytiramisu.github.io/findagraph/results/i202/)**<br>
  Every graph satisfies γ\_R ≤ i + γ′, where γ\_R is the Roman domination number, i the independent domination number and γ′ the edge domination number. *Proved in Lean · No earlier statement found*
- **[The connected domination number is at most 2γ + im − 2](https://squishytiramisu.github.io/findagraph/results/t3/)**<br>
  Every connected graph with at least two vertices satisfies γ\_c ≤ 2γ + im − 2, where γ is the domination number, γ\_c the connected domination number and im the induced matching number. *Proved in Lean · No earlier statement found*
- **[In a forest, the smallest maximal matching and the largest induced matching have the same size](https://squishytiramisu.github.io/findagraph/results/t4/)**<br>
  Every finite forest satisfies γ′ = im, where γ′ is the edge domination number (the smallest size of a maximal matching) and im the induced matching number. *Proved in Lean · Follows from known work*
- **[Exact rules for 94 choices among nine graph parameters](https://squishytiramisu.github.io/findagraph/results/t5/)**<br>
  For all 9 single parameters, all 36 pairs and 49 of the 84 triples of order, components, minimum and maximum degree, clique, chromatic, independence, domination and matching number, there is a condition on the values that holds exactly when some graph has them. *Proved in Lean*
- **[A smallest counterexample to the Fan-Raspaud conjecture has girth at least 5](https://squishytiramisu.github.io/findagraph/results/t2/)**<br>
  Let G be a counterexample to the Fan-Raspaud conjecture with the fewest vertices among all connected bridgeless cubic multigraphs. Then G has no loop, no parallel edges, no triangle and no 4-cycle. *Proved in Lean*
- **[All combinations of nine parameters for graphs with up to 10 vertices](https://squishytiramisu.github.io/findagraph/results/t6/)**<br>
  The graphs with at most 10 vertices have exactly 4,042 different combinations of order, components, minimum and maximum degree, clique, chromatic, independence, domination and matching number. The table gives a graph for each of them. *Checked by computer*

### More results

| Result | Statement | Status |
|---|---|---|
| [T7](https://squishytiramisu.github.io/findagraph/results/t7/) | Five triples of parameters whose exact rule would settle an open problem | Proved on paper |
| [T8](https://squishytiramisu.github.io/findagraph/results/t8/) | A smallest counterexample to the Fan-Raspaud conjecture does not contain the Petersen graph minus two disjoint edges | Checked by computer |
| [T9](https://squishytiramisu.github.io/findagraph/results/t9/) | A smallest counterexample to the Fan-Raspaud conjecture does not contain the flower snark J5 minus two disjoint edges | Checked by computer |
| [T10](https://squishytiramisu.github.io/findagraph/results/t10/) | One way to remove three edges from the Petersen graph gives a reducible piece for the Fan-Raspaud conjecture | Checked by computer |
| [T11](https://squishytiramisu.github.io/findagraph/results/t11/) | No 40-vertex snark that four perfect matchings cannot cover was found | Partial search |
| [T12](https://squishytiramisu.github.io/findagraph/results/t12/) | Four perfect matchings cannot cover the Petersen graph | Proved in Lean, known theorem |
| [T13](https://squishytiramisu.github.io/findagraph/results/t13/) | The Berge-Fulkerson conjecture implies the Fan-Raspaud conjecture | Proved in Lean, known theorem |
| [T14](https://squishytiramisu.github.io/findagraph/results/t14/) | Four perfect matchings that cover a cubic graph give three with no common edge | Proved in Lean |
| [T15](https://squishytiramisu.github.io/findagraph/results/t15/) | Four perfect matchings that cover a cubic graph give a cycle cover of length 4m/3 | Proved in Lean, known theorem |
| [T16](https://squishytiramisu.github.io/findagraph/results/t16/) | The theorem of Duchet and Meyniel: the connected domination number is at most 3γ − 2 | Proved in Lean, known theorem |
| [T17](https://squishytiramisu.github.io/findagraph/results/t17/) | Some smallest edge dominating set is a matching | Proved in Lean, known theorem |
| [T18](https://squishytiramisu.github.io/findagraph/results/t18/) | A connected graph can have any clique number ω ≥ 2 and any chromatic number χ ≥ ω | Proved in Lean, known theorem |
| [T19](https://squishytiramisu.github.io/findagraph/results/t19/) | One fold computes counts, optima and decisions for every graph parameter given by an algebra | Proved in Lean |
| [T20](https://squishytiramisu.github.io/findagraph/results/t20/) | Cospans of labelled hypergraphs with injective right leg form a free symmetric monoidal category | Proved on paper |
| [T21](https://squishytiramisu.github.io/findagraph/results/t21/) | Pieces of cubic graphs can be replaced by containment or by Kempe swaps | Proved in Lean |
| [T22](https://squishytiramisu.github.io/findagraph/results/t22/) | A 2-switch keeps every degree | Proved in Lean, known theorem |
| [T23](https://squishytiramisu.github.io/findagraph/results/t23/) | Three conjectures on cubic graphs hold for small carving width | Checked by computer |
| [T24](https://squishytiramisu.github.io/findagraph/results/t24/) | Minimally tough graphs can have any minimum degree | Proved in Lean |
| [T25](https://squishytiramisu.github.io/findagraph/results/t25/) | Small minimally tough graphs whose degree is far above their toughness | Proved on paper |
| [T28](https://squishytiramisu.github.io/findagraph/results/t28/) | The Erdős–Gyárfás conjecture holds for small carving width | Checked by computer |
| [T29](https://squishytiramisu.github.io/findagraph/results/t29/) | Six longest cycles of a 2-connected graph can have no common vertex | Checked by computer |
| [I200](https://squishytiramisu.github.io/findagraph/results/i200/) | Domination number plus power domination number is at most the Roman domination number | Proved in Lean |
| [I201](https://squishytiramisu.github.io/findagraph/results/i201/) | Domination number plus connected domination number is at most twice the Roman domination number minus 2 | Proved in Lean |
| [I203](https://squishytiramisu.github.io/findagraph/results/i203/) | The edge domination number lies between the induced matching number and that number plus the feedback vertex number | Proved in Lean |
| [I206](https://squishytiramisu.github.io/findagraph/results/i206/) | The Roman domination number lies between the domination number and twice that number | Proved in Lean, known theorem |
| [I207](https://squishytiramisu.github.io/findagraph/results/i207/) | A graph with an isolated vertex has no perfect matching | Proved in Lean |
| [I208](https://squishytiramisu.github.io/findagraph/results/i208/) | A graph with c components and minimum degree δ has at least c(δ + 1) vertices | Proved in Lean |
| [I209](https://squishytiramisu.github.io/findagraph/results/i209/) | Independence number plus domination number is less than order plus components | Proved in Lean |
| [I210](https://squishytiramisu.github.io/findagraph/results/i210/) | The domination number is less than the matching number plus the number of components | Proved in Lean |
| [I211](https://squishytiramisu.github.io/findagraph/results/i211/) | A graph with clique number 2ν + 1 has maximum degree 2ν | Proved in Lean |
| [I212](https://squishytiramisu.github.io/findagraph/results/i212/) | A triangle-free graph with a dominating vertex has matching number at most 1 | Proved in Lean |

### Exact rules and known theorems

- **[94 exact rules](results/README.md#exact-rules)** say which values one, two or three graph parameters can have together. Each is proved in Lean in both directions.
- **[199 known theorems](results/README.md#known-theorems)** say which parameter values no graph has, each with its proof or its source. findagraph uses most of them to refuse impossible queries.

<!-- results:end -->

## The engine

Give findagraph any combination of graph properties and formulas. It answers with a graph, checked from scratch, or with a proof that no graph has them. If it reaches its limit first, it says so.

```sh
cargo run --release -- "n=10, regular=3, girth>=5"
cargo run --release -- "n=24, thickness<=2, alpha<=3, steps=50000000, threads=4"
cargo run --release -- "n=78, regular=3, no_cycles=4+8+16, steps=400000000, threads=4"
cargo run --release -- "n=41, rotation=41, regular=14, alpha=8, num_noncritical_edges==0"
cargo run --release -- --combination "clique_number=4, max_matching_size=1"
cargo run --release -- --closure no_cycles=4+8+16+32 5 min_degree=3
```

- It computes 248 of the 281 parameters in the [parameter catalog](docs/graph-parameters.md), for simple graphs and for directed, weighted, signed, edge-colored, multi-, hyper- and temporal graphs.
- It refuses impossible queries with the theorem and the steps.
- It is written in Rust without dependencies, and runs in the browser as WebAssembly.

| Topic | Document |
|---|---|
| Goals of the project | [VISION.md](VISION.md) |
| How the engine works | [ARCHITECTURE.md](ARCHITECTURE.md), [the compositional engine](docs/categorical-engine.md), [performance](docs/performance.md) |
| Open problems that one graph could settle, and which are solved | [List](research/OPEN_PROBLEMS.md), [how they depend on each other](research/OPEN_PROBLEM_LINKS.md), [the ten that are searched first](research/counterexample-hunt.md) |
| Domination parameters | [Impossible combinations](docs/domination-case-study.md) |
| Which parameter values occur together | [Exact rules](docs/parameter-combinations.md), [impossible graphs](docs/impossible-graphs.md) |
| Conjectures on cubic graphs | [Berge-Fulkerson](research/snark-cluster/reduce/berge-fulkerson.md) ([PDF](paper/berge-fulkerson.pdf)), [snarks](research/snark-cluster/README.md), [cubic multipoles](docs/cubic-multipoles.md) |

## Check the proofs

The Lean proofs are in [`lean/`](lean), and those that use Mathlib are in [`lean/mathlib/`](lean/mathlib). The build checks every proof, and it fails if a main theorem uses anything but the three standard axioms of Lean.

```sh
cd lean && lake build --wfail
cd mathlib && lake exe cache get && lake build --wfail
```

## Cite and reuse

Each [result page](https://squishytiramisu.github.io/findagraph/results/) has a ready citation. To cite the whole project, use the "Cite this repository" button on GitHub, which reads [CITATION.cff](CITATION.cff), or the DOI [10.5281/zenodo.25760006](https://doi.org/10.5281/zenodo.25760006), which always leads to the newest release.

This work is under the [Apache License 2.0](LICENSE). You may use, change and share it. If you share it, keep the license and the [notice](NOTICE) that names the author. If you use it in a publication, please cite it.
