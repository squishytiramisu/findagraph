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

## GitHub Pages deployment

1. Push the repository to GitHub with `main` as the default branch.
2. In **Settings → Pages → Build and deployment**, set **Source** to **GitHub Actions**.
3. The workflow at [`.github/workflows/pages.yml`](../.github/workflows/pages.yml) deploys `./web` on pushes to `main` and via manual `workflow_dispatch`.

All asset references use relative paths (`./styles.css`, `./app.js`, etc.) so the site works cleanly under project subpaths (`https://<user>.github.io/<repo>/`).

## Permalinks & shortcuts

- Share any graph via the URL hash: `#g6=<url-encoded graph6>`
- Keyboard shortcuts (when not focused in an input):
  - `f` — fit graph to viewport
  - `e` — toggle interactive edge-edit mode
  - `r` — re-run active layout
  - `g` — open `graph6` import/export dialog
  - `Escape` — clear vertex selection
