# findagraph web workbench

Zero-dependency, client-side graph workbench for GitHub Pages. Loads the Petersen graph by default.

The page is a thin client of the Rust engine, compiled to `findagraph.wasm`: the list of properties with their descriptions, every property value and spectrum, the searches, and the impossibility proofs all come from it. JavaScript draws the graph, builds the example families, reads and writes `graph6`, and compares the engine's values with the constraints. Without the engine, the page says that it did not load and only draws. Add a property in Rust (`src/registry.rs`, `src/property_info.rs`) and it appears here after a rebuild.

## Local preview

ES modules require an HTTP server rather than `file://`. Run any static server from the repository root or `web/`:

```sh
python3 -m http.server 8000 --directory web
```

Then open `http://localhost:8000/`.

Alternatives:

```sh
npx serve web
```

## Solver threading

The WASM solver runs in a module worker (`synth_worker.js`, driven by `synth_client.js`), so the page stays responsive during long searches. **Stop** terminates the worker and keeps the graph already on the canvas, because the solver only returns a graph when it finishes. If the worker cannot start, the search falls back to the page's main thread.

## Properties

Whatever the size of the graph, properties are computed by up to three module workers (`props_worker.js`, driven by `props_client.js`), which stay alive between graphs. Values appear as they finish, and those that the certificate needs come first. A property that takes more than 3 seconds is stopped and marked **slow ↻**; click it to compute it without a time limit.

While a graph is edited, the property list keeps the previous values until the new ones arrive, for a fraction of a second at most. The certificate never does: it shows **?** until a value for the current graph is known.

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
3. The workflow at [`.github/workflows/ci.yml`](../.github/workflows/ci.yml) deploys `./web` on pushes to `main` and via manual `workflow_dispatch`, only after the Rust tests and Lean proofs pass.

All asset references use relative paths (`./styles.css`, `./app.js`, etc.) so the site works cleanly under project subpaths (`https://<user>.github.io/<repo>/`).

## Permalinks & shortcuts

- Share any graph via the URL hash: `#g6=<url-encoded graph6>`
- Keyboard shortcuts (when not focused in an input):
  - `f` — fit graph to viewport
  - `e` — toggle interactive edge-edit mode
  - `r` — re-run active layout
  - `g` — open `graph6` import/export dialog
  - `Escape` — clear vertex selection
