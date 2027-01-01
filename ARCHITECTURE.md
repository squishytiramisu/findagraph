# Architecture

```mermaid
flowchart LR
    Q["query/: text to Spec and formulas"] --> P["search/portfolio.rs"]
    P --> T["proof/: theorems narrow the values"]
    T -- contradiction --> U["Unsat, with the theorems used"]
    T -- bounds --> S["search/anneal.rs: search in the space the bounds allow"]
    S --> V["verify_spec: check every constraint from scratch"]
    V --> F["Found, with certificates"]
    S -- steps used up --> B["BudgetExhausted, with the best graph"]
```

| Folder in `src/` | Contents |
|---|---|
| `graph/` | `Graph`, whose adjacency rows are bit sets of a width chosen by the number of vertices (`with_row_type!`), graph6, starting graphs, isomorphism |
| `query/` | `Spec`, the formula language, the command line's and the web page's query text |
| `props/` | Properties with an algorithm of their own. `registry.rs` finds any property by name |
| `cat/` | Properties computed by four shared methods, and the seven other kinds of graphs: [the compositional engine](docs/categorical-engine.md) |
| `proof/` | `propagator.rs` checks a query, `theory.rs` applies the [impossibility theorems](docs/impossible-graphs.md), `joint.rs` holds the [rules for values that occur together](docs/parameter-combinations.md) |
| `search/` | `portfolio.rs` answers a query, `anneal.rs` is the search, `constraints.rs` has the penalties, and the rest are special spaces to search |
| `wasm/` | The functions that the web page calls |

## How a query is answered

`portfolio::find` alternates between searching and proving, with growing budgets. The bounds from `theory::bounds` choose the spaces to search:

| Space | Used when | File |
|---|---|---|
| All graphs within the bounds | Always | `anneal.rs` |
| Fixed degrees, changed by 2-switches | The query or the bounds fix them | `anneal.rs` |
| Graphs with a rotation | The query has at most 256 vertices | `portfolio.rs`, `lifts.rs` |
| Unions of planar triangulations | `thickness<=k` | `layers.rs`, `triangulation.rs` |
| Small pieces put in place of the vertices of a cubic graph | `no_cycles=` with minimum degree 3 | `pieces.rs` |

`facts.rs` keeps what is known about the current graph, so that properties share their work. Slow properties are evaluated only once all others hold. [Performance](docs/performance.md) has the measurements.

A counterexample search (`conjecture.rs`) is the same query with the negated claim added.

## Questions about all sizes at once

`--closure` joins small pieces with open edges in all ways and keeps only what matters about each: the labels its open edges can have (`cat/multipole/closure.rs`) or the lengths of the paths between them (`cat/cycle_closure.rs`). If no new piece appears, the answer holds for every graph up to that carving width. [Cubic multipoles](docs/cubic-multipoles.md#7-all-graphs-of-small-carving-width) has the argument.

## Adding things

- **A property:** write its evaluator in a `props/` module or a table in `cat/`, describe it in `props/info.rs`, and add its row to [graph-parameters.md](docs/graph-parameters.md). Formulas, search, command line and web page then have it.
- **A theorem that excludes graphs:** add a row to [impossible-graphs.md](docs/impossible-graphs.md) and to `proof/theory_data.rs`.
- **A search space:** add a variant of `Space` in `portfolio.rs` and the moves in `anneal.rs`.
- **A result:** see [results/README.md](results/README.md).

Tests compare the tables in `docs/` with the code.
