# Links between open problems

Provable dependencies among the 117 problems in [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md). Checked 29 December 2026.

Proofs flow **down** from a stronger statement; counterexamples flow **up** from a weaker one. This records verified links found — not a proof that no others exist. Items marked `†` rely on recalled literature rather than direct lookup in this pass.

## Summary

Each problem is counted once at its strongest link level:

| Level | Problems | Count |
| --- | --- | --- |
| Strict implication | #41, #42, #45, #46, #98, #99, #103, #104, #105, #106, #110 | 11 |
| Exact instance | #13, #15, #17 | 3 |
| General family only | #7, #18, #40, #43, #44, #51 | 6 |
| Restricted implication | #57, #75, #76, #85, #88, #94 | 6 |
| Bound transfer only | #10, #32, #58, #59, #60, #61, #64, #95 | 8 |
| **Any provable link** | | **34** |
| Technique cousins or standalone | all others | **83** |

## Strict implications

- **#105 ⇒ #103 ⇒ #104** (reconstruction). View a graph as a symmetric digraph; for `n ≥ 3` an undirected deck already determines each deleted vertex’s degree. A #103 counterexample refutes #105, and #103 implies #104.
- **#98 ⇒ #99** (Berge–Fulkerson ⇒ Fan–Raspaud). Any three of six double-covering perfect matchings share no common edge. A #99 counterexample refutes #98 with the same graph; the converse fails.
- **#110 ⇒ #106** (rainbow cycles ⇒ Caccetta–Häggkvist). On a digraph with minimum out-degree `≥ n/3` and no 2-cycles, colour each arc by its tail; any rainbow cycle has distinct tails and is therefore a directed cycle of length `≤ 3`. A #106 counterexample refutes #110.
- **#46 ⊇ #45** (weighing matrices contain Hadamard order 3628 at `w = 4m`). One-way: no Hadamard matrix of order 3628 refutes #46 at `(m, w) = (907, 3628)`, whereas finding 3628 does not settle #46, and failures with `w < 4m` do not affect #45.
- **#41 ⇒ #42** (existence). A Moore graph `(3250, 57, 0, 1)` would be the eighth triangle-free strongly regular graph. Ruling out an eighth rules out #41.

## Exact instances

- **#15 and #17 are exact instances of #13** (social golfer problem). `n` groups of `n` golfers for `w` weeks is equivalent to a `w`-net of order `n`, or `w − 2` MOLS(`n`):
  - **#15** (3 MOLS(10)) ⇔ 100 golfers, groups of 10, 5 weeks.
  - **#17** (projective plane of order 12) ⇔ 144 golfers, groups of 12, 13 weeks.
  - Both fall within #13’s 150-player range, but neither settles #13 in general.

## General family only

These link through the broader problem family, not the specific finite parameter sets listed:

- **#17 ⇔ (13, 6)-cage has 314 vertices** (family of #51, which does not list `(13, 6)`).
- **#18 ⇒ block-graph SRGs** `(85, 54, 33, 36)` and `(122, 66, 35, 36)` (complements `(85, 30, 11, 10)` and `(122, 55, 24, 25)`). Nonexistence of either SRG rules out the corresponding Steiner system.
- **#40, #41, #42, #44** are SRG existence questions, though none of their parameters appear among #43’s 11 listed sets. For #44, GQ exists ⇒ SRG exists; an SRG alone need not split into 5-cliques.
- **#41** is also a `(57, 5)` cage (family of #51) and a `(57, 2)` degree–diameter graph (family of #7, which lists `(4, 3)`).

## Restricted implications

- **#76 ⇒ #75 for class 1 graphs.** Colour vertices from `Δ + 2` colours; each edge retains at least `Δ = χ′` colours. If #76 holds, any #75 counterexample must be class 2. (#76 also gives `Δ + 3` total colouring generally.)
- **#94 and #99 → #57.** Four perfect matchings covering a cubic graph leave one doubly covered edge per vertex, so no edge lies in three (#99 holds), and the four even subgraphs `1 + xᵢ + xⱼ + xₖ (mod 2)` give a cycle cover of length `4m/3 < 7m/5` (#94 holds). Every #99 counterexample and every cubic #94 counterexample needs at least five perfect matchings.
- **#98 and #57.** #98 guarantees five perfect matchings suffice. A #57 snark needing six or more refutes #98; one needing exactly five does not.
- **#88 ⇒ #85** for `2k`-regular abelian Cayley graphs (at least when `4(k − 1) < n`): remove one edge per Hamiltonian cycle, chosen as a matching, to obtain `k + 1` linear forests.

## Bound transfers only

- **#58–#60 → #64:** `R(n, m) ≤ k(n, m) ≤ R(n, m, m)`.
- **#61 → #32:** `S(6) + 2 ≤ R₆(3)`, bounded recursively via `R₄(3)`. `R₄(3) ≤ 62` gives `S(6) ≤ 1836`; `R₄(3) = 51` would give `1506` (far above `538`).
- **#95 → #10†:** a nowhere-zero `k`-flow yields `⌊τ/k⌋` disjoint dijoins, so #95 would improve `τ/6` to `τ/5`.

## Highest-leverage targets

| Strategy | Targets |
| --- | --- |
| **Proof or existence** | **#105** (settles #103, #104); **#98** (#99); **#110** (#106); **#46** (full Hadamard); **#41** existing (#42) |
| **Counterexample or nonexistence** | **#104** (refutes #103, #105); **#99** (#98); **#106** (#110); **no Hadamard 3628** (#46); **only seven triangle-free SRGs** (#41) |
| **Single computation** | Snarks on 38 and 40 vertices: settles **#57** and tests **#94, #98, #99**. Cannot refute **#95** (smallest counterexample has girth `≥ 9`, so `≥ 58` vertices). |

## Checked, no direct implication

- **#98 → #94:** gives `22/15` (†), weaker than `7/5`.
- **#97 → #95 / #96:** 4-edge-connected graphs already have 4-flows.
- **#60 → #52:** #60 turns only on 40-vertex graphs (`α ≤ 9` only forces `χ ≥ 5`), not #52’s 32–39 range at `χ = 6`.
- **#88 / #87 → #86:** abelian Cayley Hamiltonicity is already proved (Chen–Quimpo†), and #87 assumes Hamiltonicity.
- **#79 → #80:** a 10-chromatic example sits far below #80’s open range (`r ≥ 30`).
- **#31** meets SRGs only at its extreme (`288` lines ⇒ SRG `(287, 126, 45, 63)`). **#37** is a Steiner-system partition cousin of **#18** (`S(k − 1, k, 2k)`).
