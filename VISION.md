# Vision

findagraph takes any combination of graph properties and formulas and returns a graph that has them, or a proof that none exists. It should find graphs that no other tool finds, and the theorems behind it should be new and proved in Lean.

## Rules

1. **Any property is a constraint.** Formulas over properties restrict the search itself; they are not filters on its results. This holds for simple, directed, weighted, signed and edge-colored graphs, multigraphs, hypergraphs and temporal graphs, without a size limit that a user would notice.
2. **Comically fast.** Construct and move inside the space of graphs that already meet the hard constraints, instead of listing graphs or calling a SAT solver. No shortcut may know a benchmark's answer.
3. **Every answer is certified.** A graph comes with a check of each constraint from scratch. An impossibility comes with the theorems used. An unfinished search says how far it got.
4. **New mathematics in Lean 4.** This covers bounds, impossibility theorems and reductions, and in the end a proof that the construction algorithm is fast.
5. **Five kinds of question:** find one, enumerate, minimize or maximize, pairs of graphs such as cospectral ones, and counterexamples to a conjecture.
6. **One engine.** The command line and the web page are thin layers over the same query language and constraints, in Rust without dependencies.

## Not there yet

- Enumeration up to isomorphism.
- Maximizing or minimizing an invariant other than the number of vertices.
- Any proof about the running time of the search.
- Most topological parameters, such as genus and crossing number.
