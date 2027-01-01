# Web page

A thin client of the Rust engine. JavaScript draws graphs, builds the example families and reads graph6. Property values, formulas, queries, searches and proofs come from `findagraph.wasm`, which is not in the repository.

## Run it

From the repository root:

```sh
rustup target add wasm32-unknown-unknown
cargo build --release --lib --target wasm32-unknown-unknown
cp target/wasm32-unknown-unknown/release/findagraph.wasm web/
python3 -m http.server 8000 --directory web
```

To build the whole site with the results and problems pages:

```sh
cargo run --release -p findagraph-site -- pages /tmp/findagraph-site
cargo build --release -p findagraph-search --target wasm32-unknown-unknown
cp target/wasm32-unknown-unknown/release/findagraph_search.wasm /tmp/findagraph-site/results/search.wasm
python3 -m http.server 8000 --directory /tmp/findagraph-site
```

[CI](../.github/workflows/ci.yml) builds both and deploys `main` once the tests and the Lean proofs pass.

## Files

| File | Purpose |
| :--- | :--- |
| `app.js` | Query, constraints, canvas, certificate, inspector. `src/query.rs` parses and writes the query |
| `kinds.js` | Kinds view. The kinds and their presets are in `src/wasm/kinds.rs` |
| `combinations.js` | Combinations view |
| `wasm_bridge.js` | One function for each export of the engine |
| `props_client.js`, `props_worker.js` | Property values, in up to three workers |
| `synth_client.js`, `synth_worker.js` | Searches, in a worker. **Stop** ends the worker; the solver returns no partial graph |
| `google1e878e8fa340107a.html` | Proof of ownership for Google Search Console. Do not delete it |

## Behaviour to keep

- A property that takes more than 3 seconds is stopped and marked **slow ↻**; a click computes it without a limit. **too large** means that the engine cannot compute it at this size. **—** means that it is undefined for the graph.
- The certificate shows **?** until a value for the current graph is known, never an old value.
- At most 60,000 edges are drawn, and the title says so when some are left out.
- All addresses are relative, because the site is served from a subfolder.

Addresses: `#g6=<graph6>` opens a graph, up to about 1,000 vertices, and `#q=<query>` opens a query.
