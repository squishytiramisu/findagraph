# findagraph — Vision

**Goal:** Build a pure-Rust engine (SDK/CLI first, web/WASM later) that takes **any combination of 100+ graph properties or formulas** and **rapidly synthesizes a matching graph**—or proves why none exists—aiming to find graphs **no other tool can**, backed by **new, Lean-verified math**.

## Core Rules

1. **100+ declarative properties & formulas (beyond House of Graphs):**
   - Structural, degree, connectivity/cuts/widths, cycles/distances, coloring/cliques/independence/flows, domination/matching/covering, planarity/topology/geometry, forbidden subgraphs/minors, symmetry, spectral/chemical indices.
   - Support **arbitrary arithmetic/boolean formulas** over properties as *input constraints*, not just post-filters.
   - Domains beyond simple graphs: **directed, weighted, signed, edge-colored, multigraphs, hypergraphs**, and **dynamic `n > 128`**.
2. **Novel, comically fast generative algorithms first:**
   - Replace brute-force lookup/SAT with **new, fast constructive methods**, **manifold-preserving moves** (2-switches, bipartite switches, planar flips), and **adaptive energy / co-evolving witness search**—no hardcoded benchmark shortcuts.
3. **New math, formalized and verified in Lean:**
   - Derive and formalize new theorems, fast feasibility bounds, and generative/reduction algorithms in **Lean** so speedups, witnesses, and impossibility claims are mathematically airtight.
4. **First-class query modes:**
   - *Find one*, *enumerate*, *extremal* (`min`/`max n` or invariant), *relational* (e.g., cospectral non-isomorphic pairs), and *conjecture / counterexample* ($P(G) \land \neg Q(G)$).
5. **Always certified or explained:**
   - Return a verified witness graph (e.g., `graph6` + per-constraint certificates), or a human-readable impossibility proof / conflict core (or the exact search bound reached).
6. **Composable architecture:**
   - Core Rust engine with zero bloat; CLI, SDK, and future web/WASM UI are thin layers over the same query AST and `Constraint` registry.

## Research Goal & Mathematical Contribution

The overarching goal of `findagraph` is to make a **significant, practical mathematical contribution to graph theory**:

- **Fast universal construction:** Design a general algorithm that takes **any combination of parameters / constraints** and constructs a matching graph insanely fast—going beyond ad-hoc heuristics and narrow family-specific generators.
- **Lean-verified new mathematics & speed proofs:** Formalize the underlying new mathematics in **Lean 4**, aiming not only to prove static structural bounds (soundness and impossibility), but to **prove that the constructive algorithm itself is fast** (rigorous runtime, step-count, reduction, or convergence guarantees).
