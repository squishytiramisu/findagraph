# Cubic graph conjectures: #57, #98 and #99

Work on snarks without a cover by four perfect matchings (#57), the Berge-Fulkerson conjecture (#98) and the Fan-Raspaud conjecture (#99), with the engine described in [Cubic multipoles](../../docs/cubic-multipoles.md).

| Claim | Status | Evidence |
| --- | --- | --- |
| A smallest bridgeless cubic multigraph without a Fan-Raspaud triple (#99) has no cycle shorter than 5 | Proved in Lean | `smallest_fanRaspaud_counterexample_girth_ge_5` in `lean/mathlib/Impossible/PerfectMatchingCovers.lean` |
| The Petersen graph has no cover by four perfect matchings | Proved in Lean | `petersen_not_fourCoverable` in `lean/Findagraph/Multipole.lean` |
| A smallest counterexample to #98 does not contain the Petersen graph minus 3 disjoint edges | Proved in Lean | `smallest_bergeFulkerson_counterexample_petersen_free` in `lean/mathlib/Impossible/BergeFulkerson.lean`, two independent computations, and a [written proof with references](reduce/berge-fulkerson.md) |
| A smallest counterexample to #99 does not contain the Petersen graph minus 2 disjoint edges | Two independent computations | [reduce](reduce/README.md) |
| A smallest counterexample to #99 does not contain the flower snark J5 minus 2 disjoint edges | Two independent computations for 3 of 28 classes, one for the rest | [reduce](reduce/README.md) |
| The search for a snark on 40 vertices without a cover by four perfect matchings (#57) found none | Partial search, not a proof | [search](search/report.md) |

## What is known about problem 57

Karabáš and Máčajová ([arXiv 2605.09475](https://arxiv.org/abs/2605.09475)) write that among nontrivial snarks with at most 38 vertices only the Petersen graph and one graph with 34 vertices need more than four perfect matchings. They cite computer searches for this. So order 38 is reported settled, and order 40 is open as far as this work found.
