# findagraph — Generative Engine Architecture

> Synthesized from the three parallel design tracks: **Algorithm Architect**, **Constraint Schema Designer**, and **Complexity & Benchmark Analyst**.

---

## 1. End-to-End Pipeline

```mermaid
flowchart LR
    Q["Query AST (vars, domain, where, mode)"] --> P["Conflict-Directed Bound Propagator"]
    P -- "contradiction" --> U["UNSAT + Minimal Conflict + Proof"]
    P -- "feasible" --> C["Move-Algebra Compiler"]
    C --> B["Direct Constructive Seeder (Tier 1)"]
    B --> S["Staged Annealing / MCMC + Co-Evolving Witness (Tier 2 Δ-evals)"]
    S --> V["Lazy Verifier & Certificate Builder (Tier 3)"]
    V -- "verified" --> R["Found + Witness + Certificates"]
    V -- "missing / budget hit" --> X["BudgetExhausted + BestSoFar"]
```

---

## 2. Orthogonal Graph Domain & Query AST

### `GraphDomain` (one capability record instead of parallel graph classes)
```ts
type GraphDomain = {
  incidence: "pair" | "hyper";      // pair = edges of arity 2; hyper = arbitrary vertex sets
  directed: boolean;
  loops: boolean;
  parallel: boolean;
  edgeData:
    | { kind: "none" }
    | { kind: "weight"; value: "int" | "real"; min?: number; max?: number }
    | { kind: "sign" }              // {-1, +1}
    | { kind: "color"; k: number }; // {0..k-1}
  vertexLabels?: boolean;
};
```

### `Query` & Expressions
- **Modes:** `find` | `enumerate` (`maxCount`, `upToIso`) | `extremal` (`min`/`max` `objective`) | `conjecture` (`assume: P, claim: Q` → compiles to `where ∧ P ∧ ¬Q`).
- **Graph references:** variables (`{ var: "G" }`) + transforms (`complement`, `dual`, `line`).
- **Expressions:**
  - `NumExpr`: literals, properties (`n, m, delta, chi, treewidth, ...`), arithmetic (`+ - * / mod abs neg`).
  - `BoolExpr`: comparisons (`= != < <= > >=`), `parity` (`even`/`odd`), boolean flags (`planar`, `bipartite`, ...), relational predicates (`isomorphic`, `cospectral`, `equal`), pattern containment (`subgraph`, `induced`, `minor`, `subdivision`), and `and`/`or`/`not`.

### `QueryResult` (always certified or explained)
- **`found`**: witnesses (`graphs` in graph6/sparse6/JSON + per-constraint `certificates` with `method` and `evidence`), optional `objectiveValue` & `exhaustive`.
- **`unsat`**: `reason`, `conflicting` minimal constraint subset, human-readable `derivation`.
- **`budget_exhausted`**: `limit` reached + `bestSoFar` (`graphs`, `violated`, `score`).

---

## 3. Core Algorithmic Architecture

The engine splits constraints into three execution tiers:

| Tier | Role | Key Techniques |
|---|---|---|
| **0. Pre-search** | Reject impossibilities fast | Inequality propagator: handshaking parity, Euler ($m \le 3n-6$ / $2n-4$), Mantel/Turán, Moore girth bounds, eigenvalue interlacing. Then `theory.rs` combines 167 results of [docs/impossible-graphs.md](docs/impossible-graphs.md) by narrowing the possible values of every property. |
| **1. Seeders (Hard Manifold $\mathcal{M}$)** | Construct starting graph inside the stiffest constraints in poly/linear time | Havel–Hakimi, Gale–Ryser, circulants ($k$-regular), Eulerian, bipartite, split/threshold, cographs (cotree), chordal/interval (PEO), planar triangulations/quadrangulations & outerplanar, Cayley/vertex-transitive, DAGs, tournaments. |
| **2. Move Algebra + Incremental $\Delta$-Evals** | Mutate *inside* $\mathcal{M}$ while minimizing soft penalties $E(G) = \sum w_i \phi_i(G)$ | **2-switches** ($O(1)$ degree/regularity/bipartite preservation), planar edge-flips/Pachner moves, ear additions ($\kappa \ge 2$), orbit-coupled toggles. **$\Delta$-evals:** bitset adjacency rows ($O(1)$–$O(\Delta)$ for $C_3$, $C_4$, claws, small forbidden subgraphs), Union-Find connectivity, capped BFS for girth/diameter. |
| **3. Expensive Global Invariants** | Avoid running NP-hard/spectral oracles per step | **Co-evolving witness annealing** over $(G, W)$ (coloring, independent set, cycle); **warm-started Lanczos / Rayleigh** updates for spectra; **lazy exact verification** only on near-feasible candidates or plateaus. |

### The search core

`portfolio.rs` answers every query. It alternates between proving and searching with growing budgets, and lets the bounds from `theory.rs` choose the space to search: all graphs within the bounds, graphs with fixed degrees, or graphs with a rotational symmetry. `anneal.rs` is the search itself, and `facts.rs` holds what it knows about its current graph, so that nothing is worked out twice. [docs/performance.md](docs/performance.md) explains the ideas and what each one gains; `cargo run --release --example speed` measures them.

### Parameters from one compositional engine

`src/cat/` treats a graph of any kind as a composite of three generators, a parameter as an algebra over them, and the question (count, optimum, polynomial value, decision, witness) as a semiring. Together with a shared search for widths, one for smallest sets, and constructions as functors, it computes 74 properties of simple graphs and 38 of directed, weighted, signed, edge-colored, multi-, hyper- and temporal graphs. [docs/categorical-engine.md](docs/categorical-engine.md) explains it, and `lean/Findagraph/Fold.lean` proves the method sound. The search evaluates its slow properties only once all others hold.

### Questions about all graphs of small carving width

`--closure` decides a question for graphs of every size at once. It joins small pieces with open edges in all ways and keeps only what matters about each: the labels that its open edges can have (`src/cat/multipole_closure.rs`), or the lengths of the paths between them (`src/cat/cycle_closure.rs`). A piece is dropped if another one can always take its place. If no new pieces appear, the answer holds for every graph up to that width. [docs/cubic-multipoles.md](docs/cubic-multipoles.md#7-all-graphs-of-small-carving-width) explains both.

### Four Novel Directions to Prototype First
1. **Move-Algebra Compiler** — compiles arbitrary constraint intersections into the tightest `(Builder, MoveSet, SoftEnergies)` pipeline.
2. **Co-Evolving Witness Annealing** — turns NP-hard constraints ($\chi$, Hamiltonicity, flows) into $O(1)$ local conflict penalties over joint $(G, W)$ states.
3. **Spectral–Combinatorial Hybrid Search** — combines 2-switches/flips with incremental Lanczos updates for expanders, Ramanujan-like graphs, and cospectral pairs.
4. **Conflict-Directed Bound Propagator** — symbolic inequality layer powering human-readable impossibility certificates and early pruning.

---

## 4. MVP Benchmark Suite (Easy → Research-Grade)

1. **Construct:** $n=12$, connected, 3-regular, bipartite.
2. **Impossibility proof:** planar, bipartite, $n=10, m=17$ *(expect: $m > 2n - 4$)*.
3. **2-switch:** $n=14$, 3-regular, triangle-free, girth $\ge 5$.
4. **Local + BFS:** $n=12$, diameter $=2$, $\Delta=4$, $C_3$-free.
5. **Surrogate:** $n=11$, $\chi=4$, $\omega=2$ *(Mycielski-like witness)*.
6. **Spectral:** $n=12$, connected, 3-regular, maximize spectral gap $\lambda_1 - \lambda_2$.
7. **Global NP:** $n=10$, cubic, bridgeless, $\chi'=4$ *(Petersen / snark)*.
8. **Relational + Extremal:** smallest $n$ with a pair of non-isomorphic cospectral connected graphs.
9. **Ramsey-style:** $n=13$, $\omega \le 2$, $\alpha \le 4$ *(witness for $R(3,5) > 13$)*.
10. **Research-Grade (Conjecture):** cubic, 3-connected, planar, non-Hamiltonian *(Tait counterexample, $n \le 38$)*.
