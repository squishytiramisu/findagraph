# findagraph web workbench

Zero-dependency, client-side graph workbench for GitHub Pages. Loads the Petersen graph by default and runs invariant computation, eigensolvers, `graph6` import/export, and constraint-driven synthesis directly in the browser.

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

## Large graphs

The page accepts graphs of up to 16,000 vertices, the limit of the Rust engine. Above 24 vertices, properties are computed by a few module workers (`props_worker.js`, driven by `props_client.js`) and appear as they finish. A property that takes more than 3 seconds is stopped and marked **slow ↻**; click it to compute it without a time limit.

- Without the WASM engine, graphs are limited to 64 vertices.
- At most 60,000 edges are drawn. The title shows how many when some are left out.
- Permalinks work up to roughly 1,000 vertices. Copy the `graph6` text for larger graphs.

After changing Rust code, rebuild the engine from the repository root:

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
