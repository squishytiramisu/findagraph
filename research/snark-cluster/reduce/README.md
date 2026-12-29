# Reducible configurations for #98 and #99

[results.md](results.md) lists every piece tried, and [certificates.json](certificates.json) has one certificate for each reduction. Both are written by `cargo run --release --example snark_reduce`. [Cubic multipoles](../../../docs/cubic-multipoles.md#6-reductions) defines the terms.

## What was found

- **Berge-Fulkerson (#98).** The Petersen graph minus any 3 disjoint edges is reducible. The 145 ways to choose the edges fall into 4 symmetry classes, and each class has a certificate. So a smallest counterexample does not contain this 10-vertex piece. Its 6 legs form a 6-edge cut, so this is not covered by the known fact that a smallest counterexample is cyclically 5-edge-connected.
- **Fan-Raspaud (#99).** The Petersen graph minus any 2 disjoint edges is reducible (75 pairs, 2 classes), and so is the flower snark J5 minus any 2 disjoint edges (28 classes). The Petersen graph minus 3 disjoint edges is reducible in 1 of the 4 classes, where each two of the edges lie on no common 5-cycle.

## How it was checked

`tests/multipole_oracle.rs` shares no code with the engine. It repeats all 4 classes for #98, both Petersen classes for #99, and 3 of the 28 classes for J5, including the only 2 whose relation is not the full set. The other J5 classes and the single 6-leg class for #99 were computed by the engine only.

[berge-fulkerson.md](berge-fulkerson.md) states the #98 result with its proof and the related literature. It is also proved in Lean, as `smallest_bergeFulkerson_counterexample_petersen_free` in `lean/mathlib/Impossible/BergeFulkerson.lean`. That proof does not use the certificates of the engine. It has its own tables, written by [make_lean_tables.py](make_lean_tables.py) and checked by Lean, and it uses one replacement with 6 vertices for all 4 classes. The reductions for #99 are not proved in Lean.

## What this does not show

- "Not reduced" means that no replacement below the order given in the table works. A larger replacement might.
- The literature was searched for the #98 result only. [berge-fulkerson.md](berge-fulkerson.md) says what was known before and what was read.
