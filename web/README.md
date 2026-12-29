# findagraph web workbench

Zero-dependency, client-side graph workbench for GitHub Pages. Loads the Petersen graph by default.

The page is a thin client of the Rust engine, compiled to `findagraph.wasm`: the list of properties with their descriptions and arguments, every property value and spectrum, formulas (parsing, type checking, and evaluation), constructions, the searches, and the impossibility proofs all come from it. JavaScript draws, builds the example families, and reads and writes `graph6`. Without the engine, the page says that it did not load and only draws. Add a property in Rust (`src/registry.rs`, `src/property_info.rs`) and it appears here after a rebuild.

| File | Purpose |
| :--- | :--- |
| `app.js` | The page: query, constraints, canvas, certificate, inspector. `src/query.rs` parses and writes the query |
| `kinds.js` | The Kinds view: directed graphs, hypergraphs, and the others |
| `combinations.js` | The Combinations view: a table of which parameter values occur together |
| `wasm_bridge.js` | One function for each export of the engine |
| `props_client.js`, `props_worker.js` | Property values, in workers |
| `synth_client.js`, `synth_worker.js` | Searches, in a worker |
| `props_view.js`, `formula_input.js`, `format.js` | Property list, formula suggestions, number formatting |

## Local preview

ES modules require an HTTP server rather than `file://`. Run any static server from the repository root or `web/`:

```sh
python3 -m http.server 8000 --directory web
```

Then open `http://localhost:8000/`.

The **Results** link leads to pages that are not in this folder. [`site/`](../site) writes them from [`results/catalog.toml`](../results/catalog.toml), the tables in `docs/`, and the Lean files. The **Problems** link leads to the list of open problems, which comes from [`research/open-problems.toml`](../research/open-problems.toml). To preview the whole site as it is published, run this from the repository root:

```sh
cargo run --release -p findagraph-site -- pages /tmp/findagraph-site
cargo build --release -p findagraph-search --target wasm32-unknown-unknown
cp target/wasm32-unknown-unknown/release/findagraph_search.wasm /tmp/findagraph-site/results/search.wasm
python3 -m http.server 8000 --directory /tmp/findagraph-site
```

## Solver threading

The WASM solver runs in a module worker (`synth_worker.js`, driven by `synth_client.js`), so the page stays responsive during long searches. **Stop** terminates the worker and keeps the graph already on the canvas, because the solver only returns a graph when it finishes. If the worker cannot start, the search falls back to the page's main thread.

## Properties

Whatever the size of the graph, properties are computed by up to three module workers (`props_worker.js`, driven by `props_client.js`), which stay alive between graphs. Values appear as they finish, and those that the certificate needs come first. A property that takes more than 3 seconds is stopped and marked **slow ↻**; click it to compute it without a time limit. **too large** is different: the engine does not compute that property, or that construction, for a graph of this size, and more time would not help. **—** means that the property is not defined for the graph.

Some properties take arguments, such as the number of colors in `num_colorings(3)` or the graph in `homs_to(K3)`. The property list has a field for each argument, starting with the engine's default. The rules for what a field accepts come from the engine.

While a graph is edited, the property list keeps the previous values until the new ones arrive, for a fraction of a second at most. The certificate never does: it shows **?** until a value for the current graph is known.

## Formulas and constructions

Any property can be asked of a construction of the graph, in a formula or in the constraint picker: `chromatic_number(line(G)) <= 4`. The formula box suggests properties and constructions as you type. **Apply** replaces the graph on the canvas by a construction of it.

The formula presets are in `src/property_info.rs`, and a test checks that each one parses.

## Kinds

The Kinds view searches for and draws graphs that are more than a set of edges: directed, signed, weighted, edge-colored, and temporal graphs, multigraphs, and hypergraphs. Each kind has its own properties, and every property of a simple graph applies to the underlying simple graph. Choose the numbers of vertices and edges, a range for the labels, and a formula, then press **Find**. The search and the property values have their own workers.

The text form can be copied and loaded again. It is the kind, the number of vertices, and the edges:

```text
directed 4: 0>1 1>2 2>0 2>3
signed 4: 0-1:1 1-2:-1 2-3:1 0-3:1
multigraph 3: 0-1 0-1 1-2 2-2
hypergraph 5: 0-1-2 2-3-4 0-4
```

The kinds and their presets are in `src/wasm_kinds.rs`, and a test checks that each preset finds a graph.

## Large graphs

- The page accepts graphs of up to 16,000 vertices, the limit of the Rust engine.
- At most 60,000 edges are drawn. The title shows how many when some are left out.
- Permalinks work up to roughly 1,000 vertices. Copy the `graph6` text for larger graphs.

## Rebuilding the engine

After changing Rust code, run this from the repository root:

```sh
cargo build --release --lib --target wasm32-unknown-unknown
cp target/wasm32-unknown-unknown/release/findagraph.wasm web/
```

## GitHub Pages deployment

1. Push the repository to GitHub with `main` as the default branch.
2. In **Settings → Pages → Build and deployment**, set **Source** to **GitHub Actions**.
3. The workflow at [`.github/workflows/ci.yml`](../.github/workflows/ci.yml) adds the results pages to `./web` and deploys them on pushes to `main` and via manual `workflow_dispatch`, only after the Rust tests and Lean proofs pass.

All asset references use relative paths (`./styles.css`, `./app.js`, etc.) so the site works cleanly under project subpaths (`https://<user>.github.io/<repo>/`).

## Permalinks & shortcuts

- Share any graph via the URL hash: `#g6=<url-encoded graph6>`
- Keyboard shortcuts (when not focused in an input):
  - `f` — fit graph to viewport
  - `e` — toggle interactive edge-edit mode
  - `r` — re-run active layout
  - `g` — open `graph6` import/export dialog
  - `Escape` — clear vertex selection
