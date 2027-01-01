# Which combinations of parameters can a graph have?

Take some parameters of a graph and a value for each. Either some graph has these values together, or none does. This page answers the question for nine parameters and for every way to choose some of them: 511 choices, from single parameters to all nine at once.

| Symbol | Parameter | Symbol | Parameter | Symbol | Parameter |
|---|---|---|---|---|---|
| n | vertices | Δ | maximum degree | α | independence number |
| c | components | ω | clique number | γ | domination number |
| δ | minimum degree | χ | chromatic number | ν | matching number |

Graphs are finite and simple, with at least one vertex. The vertex cover number is n - α (Gallai), so every rule with n and α is also a rule about it.

## Results

1. **Exact rules for 94 choices, proved in Lean.** A rule is a condition that holds exactly when some graph has the values. It covers graphs of every size, and proves both directions: values that break it are impossible, and values that satisfy it occur. All 9 single parameters, all 36 pairs and 49 of the 84 triples have one.
2. **All 511 choices for graphs with up to 10 vertices, by computer.** The 4,042 combinations of all nine values that occur in the graphs of these sizes are listed in `src/proof/joint_table.txt`, each with a graph. Any other combination at these sizes is impossible. This part has no Lean proof.
3. **For 184 choices, an exact rule would settle an open problem**, such as the value of the Ramsey number R(5, 5).

The other 233 choices have no exact rule here, and no obstacle is recorded. Their status is not known to us, which is different from known to be open.

| Parameters in the choice | Choices | Exact rule | Needs an open problem | Not known here |
|---|---|---|---|---|
| 1 | 9 | 9 | 0 | 0 |
| 2 | 36 | 36 | 0 | 0 |
| 3 | 84 | 49 | 5 | 30 |
| 4 | 126 | 0 | 26 | 100 |
| 5 | 126 | 0 | 54 | 72 |
| 6 | 84 | 0 | 57 | 27 |
| 7 | 36 | 0 | 32 | 4 |
| 8 | 9 | 0 | 9 | 0 |
| 9 | 1 | 0 | 1 | 0 |
| all | 511 | 94 | 184 | 233 |

A choice without an exact rule still has many impossible values. Every rule for some of its parameters applies to it. For example, no graph has ω = 4 and ν = 1, whatever its other parameters are.

## Asking about a combination

```sh
findagraph --combination "clique_number=4, max_matching_size=1"
findagraph --combination "n=9, ω=3, α=3, γ=2"
```

The answer is *impossible*, with the rule or with a theorem of the [solver](impossible-graphs.md); *possible*, with a graph if one has at most 10 vertices; or *not decided*, with the reason. The Combinations view of the web page answers for a whole table at a time: two parameters run along the sides, and the others are fixed or left free. The program reads the rules from the statements in the Lean files.

## How to read the rules

∧ is *and*, ∨ is *or*, → is *implies*, ↔ is *exactly when*. Subtraction stops at 0. The rules are the statements in Lean, without changes.

## Single parameters

| Parameters | Rule |
|---|---|
| n | 1 ≤ n |
| c | 1 ≤ c |
| δ | 0 ≤ δ |
| Δ | 0 ≤ Δ |
| ω | 1 ≤ ω |
| χ | 1 ≤ χ |
| α | 1 ≤ α |
| γ | 1 ≤ γ |
| ν | 0 ≤ ν |

## Pairs

| Parameters | Rule |
|---|---|
| n, c | 1 ≤ c ∧ c ≤ n |
| n, δ | δ < n |
| n, Δ | Δ < n |
| n, ω | 1 ≤ ω ∧ ω ≤ n |
| n, χ | 1 ≤ χ ∧ χ ≤ n |
| n, α | 1 ≤ α ∧ α ≤ n |
| n, γ | 1 ≤ γ ∧ γ ≤ n |
| n, ν | 1 ≤ n ∧ 2 * ν ≤ n |
| c, δ | 1 ≤ c |
| c, Δ | 1 ≤ c |
| c, ω | 1 ≤ c ∧ 1 ≤ ω |
| c, χ | 1 ≤ c ∧ 1 ≤ χ |
| c, α | 1 ≤ c ∧ c ≤ α |
| c, γ | 1 ≤ c ∧ c ≤ γ |
| c, ν | 1 ≤ c |
| δ, Δ | δ ≤ Δ |
| δ, ω | 1 ≤ ω ∧ (ω = 1 → δ = 0) |
| δ, χ | 1 ≤ χ ∧ (χ = 1 → δ = 0) |
| δ, α | 1 ≤ α |
| δ, γ | 1 ≤ γ |
| δ, ν | δ ≤ 2 * ν |
| Δ, ω | 1 ≤ ω ∧ ω ≤ Δ + 1 ∧ (ω = 1 → Δ = 0) |
| Δ, χ | 1 ≤ χ ∧ χ ≤ Δ + 1 ∧ (χ = 1 → Δ = 0) |
| Δ, α | 1 ≤ α |
| Δ, γ | 1 ≤ γ |
| Δ, ν | (Δ = 0 ↔ ν = 0) |
| ω, χ | 1 ≤ ω ∧ ω ≤ χ ∧ (ω = 1 → χ = 1) |
| ω, α | 1 ≤ ω ∧ 1 ≤ α |
| ω, γ | 1 ≤ ω ∧ 1 ≤ γ |
| ω, ν | 1 ≤ ω ∧ ω ≤ 2 * ν + 1 ∧ (ω = 1 → ν = 0) |
| χ, α | 1 ≤ χ ∧ 1 ≤ α |
| χ, γ | 1 ≤ χ ∧ 1 ≤ γ |
| χ, ν | 1 ≤ χ ∧ χ ≤ 2 * ν + 1 ∧ (χ = 1 → ν = 0) |
| α, γ | 1 ≤ γ ∧ γ ≤ α |
| α, ν | 1 ≤ α |
| γ, ν | 1 ≤ γ |

## Triples

| Parameters | Rule |
|---|---|
| n, c, δ | 1 ≤ c ∧ c * (δ + 1) ≤ n ∧ (c = 1 ∧ δ = 0 → n = 1) |
| n, c, ω | 1 ≤ c ∧ 1 ≤ ω ∧ c + ω ≤ n + 1 ∧ (ω = 1 → c = n) |
| n, c, χ | 1 ≤ c ∧ 1 ≤ χ ∧ c + χ ≤ n + 1 ∧ (χ = 1 → c = n) |
| n, c, α | 1 ≤ c ∧ c ≤ α ∧ α ≤ n ∧ (α = n → c = n) |
| n, c, γ | 1 ≤ c ∧ c ≤ γ ∧ γ ≤ n ∧ (c = n ∨ 2 * γ < n + c) |
| n, c, ν | 1 ≤ c ∧ 2 * ν ≤ n ∧ c + ν ≤ n ∧ (ν = 0 → c = n) |
| n, δ, α | 1 ≤ α ∧ α + δ ≤ n ∧ (α = 1 → n = δ + 1) |
| n, δ, ν | δ < n ∧ 2 * ν ≤ n ∧ (δ ≤ ν ∨ n ≤ 2 * ν + 1) ∧ (δ = 0 → 2 * ν < n) |
| n, Δ, ω | 1 ≤ ω ∧ ω ≤ Δ + 1 ∧ Δ < n ∧ (ω = 1 → Δ = 0) |
| n, Δ, χ | 1 ≤ χ ∧ χ ≤ Δ + 1 ∧ Δ < n ∧ (χ = 1 → Δ = 0) |
| n, Δ, α | n ≤ α * (Δ + 1) ∧ Δ < n ∧ α ≤ n ∧ (α = n → Δ = 0) |
| n, Δ, γ | 1 ≤ n ∧ n ≤ γ * (Δ + 1) ∧ γ + Δ ≤ n |
| n, Δ, ν | Δ < n ∧ 2 * ν ≤ n ∧ (Δ = 0 ↔ ν = 0) |
| n, ω, γ | 1 ≤ ω ∧ 1 ≤ γ ∧ ω + γ ≤ n + 1 ∧ (ω = 1 → γ = n) |
| n, ω, ν | 1 ≤ ω ∧ ω ≤ n ∧ 2 * ν ≤ n ∧ ω ≤ 2 * ν + 1 ∧ (ω = 1 → ν = 0) |
| n, χ, α | 1 ≤ n ∧ n ≤ α * χ ∧ α + χ ≤ n + 1 |
| n, χ, γ | 1 ≤ χ ∧ 1 ≤ γ ∧ χ + γ ≤ n + 1 ∧ (χ = 1 → γ = n) |
| n, χ, ν | 1 ≤ χ ∧ χ ≤ n ∧ 2 * ν ≤ n ∧ χ ≤ 2 * ν + 1 ∧ (χ = 1 → ν = 0) |
| n, α, γ | 1 ≤ γ ∧ γ ≤ α ∧ α ≤ n ∧ (α = n → γ = n) |
| n, α, ν | 1 ≤ α ∧ 2 * ν ≤ n ∧ α + ν ≤ n ∧ n ≤ α + 2 * ν |
| n, γ, ν | 1 ≤ γ ∧ 2 * ν ≤ n ∧ γ + ν ≤ n ∧ (ν = 0 → γ = n) |
| c, δ, Δ | 1 ≤ c ∧ δ ≤ Δ ∧ (c = 1 ∧ δ = 0 → Δ = 0) |
| c, δ, ω | 1 ≤ c ∧ 1 ≤ ω ∧ (ω = 1 → δ = 0) ∧ (c = 1 ∧ δ = 0 → ω = 1) |
| c, δ, χ | 1 ≤ c ∧ 1 ≤ χ ∧ (χ = 1 → δ = 0) ∧ (c = 1 ∧ δ = 0 → χ = 1) |
| c, δ, α | 1 ≤ c ∧ c ≤ α ∧ (c = 1 ∧ δ = 0 → α = 1) |
| c, Δ, ω | 1 ≤ c ∧ 1 ≤ ω ∧ ω ≤ Δ + 1 ∧ (ω = 1 → Δ = 0) |
| c, Δ, χ | 1 ≤ c ∧ 1 ≤ χ ∧ χ ≤ Δ + 1 ∧ (χ = 1 → Δ = 0) |
| c, ω, χ | 1 ≤ c ∧ 1 ≤ ω ∧ ω ≤ χ ∧ (ω = 1 → χ = 1) |
| c, ω, α | 1 ≤ c ∧ c ≤ α ∧ 1 ≤ ω ∧ (ω = 1 → c = α) |
| c, ω, ν | 1 ≤ c ∧ 1 ≤ ω ∧ ω ≤ 2 * ν + 1 ∧ (ω = 1 → ν = 0) |
| c, χ, α | 1 ≤ c ∧ c ≤ α ∧ 1 ≤ χ ∧ (χ = 1 → c = α) |
| c, χ, ν | 1 ≤ c ∧ 1 ≤ χ ∧ χ ≤ 2 * ν + 1 ∧ (χ = 1 → ν = 0) |
| c, α, γ | 1 ≤ c ∧ c ≤ γ ∧ γ ≤ α |
| c, α, ν | 1 ≤ c ∧ c ≤ α ∧ (ν = 0 → c = α) |
| c, γ, ν | 1 ≤ c ∧ c ≤ γ ∧ (ν = 0 → c = γ) ∧ (ν ≠ 0 → γ < c + ν) |
| δ, Δ, α | 1 ≤ α ∧ δ ≤ Δ ∧ (α = 1 → δ = Δ) |
| δ, Δ, γ | 1 ≤ γ ∧ δ ≤ Δ ∧ (γ = 1 ∧ δ = 0 → Δ = 0) |
| δ, α, γ | 1 ≤ γ ∧ γ ≤ α ∧ (γ = 1 ∧ δ = 0 → α = 1) |
| δ, α, ν | 1 ≤ α ∧ (δ ≤ ν ∨ α + δ ≤ 2 * ν + 1) ∧ (α = 1 → δ = 2 * ν ∨ δ + 1 = 2 * ν) |
| Δ, ω, γ | 1 ≤ γ ∧ 1 ≤ ω ∧ ω ≤ Δ + 1 ∧ (ω = 1 → Δ = 0) |
| Δ, ω, ν | 1 ≤ ω ∧ ω ≤ Δ + 1 ∧ ω ≤ 2 * ν + 1 ∧ (ω = 1 ↔ ν = 0) ∧ (ω = 1 → Δ = 0) ∧ (ω = 2 * ν + 1 → Δ = 2 * ν) |
| Δ, χ, α | 1 ≤ χ ∧ χ ≤ Δ + 1 ∧ 1 ≤ α ∧ Δ ≤ α * (χ - 1) |
| Δ, χ, γ | 1 ≤ γ ∧ 1 ≤ χ ∧ χ ≤ Δ + 1 ∧ (χ = 1 → Δ = 0) |
| Δ, α, γ | 1 ≤ γ ∧ γ ≤ α ∧ (Δ = 0 → γ = α) ∧ (Δ ≠ 0 → α ≤ γ * Δ) |
| ω, α, γ | 1 ≤ ω ∧ 1 ≤ γ ∧ γ ≤ α ∧ (ω = 1 → γ = α) |
| ω, γ, ν | 1 ≤ ω ∧ 1 ≤ γ ∧ ω ≤ 2 * ν + 1 ∧ (ω = 1 → ν = 0) ∧ (ω = 2 ∧ γ = 1 → ν = 1) |
| χ, α, γ | 1 ≤ χ ∧ 1 ≤ γ ∧ γ ≤ α ∧ (χ = 1 → γ = α) |
| χ, γ, ν | 1 ≤ χ ∧ 1 ≤ γ ∧ χ ≤ 2 * ν + 1 ∧ (χ = 1 → ν = 0) ∧ (χ = 2 ∧ γ = 1 → ν = 1) |
| α, γ, ν | 1 ≤ γ ∧ γ ≤ α ∧ (ν = 0 → γ = α) |

## Choices that need an open problem

An exact rule for a choice gives an exact rule for every part of it. A choice that contains one of these triples therefore needs the same open problem.

| Triple | What an exact rule would settle | Source |
|---|---|---|
| n, ω, α | All Ramsey numbers: the largest n for given ω and α is R(ω + 1, α + 1) - 1. R(5, 5) is only known to be between 43 and 46. | [Radziszowski, Small Ramsey numbers](https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS1) |
| Δ, ω, α | All Ramsey numbers: the largest Δ for given ω and α is R(ω, α + 1) - 1, reached by joining one vertex to a largest Ramsey graph. | the same |
| Δ, ω, χ | The conjecture of Borodin and Kostochka: χ ≤ max(ω, Δ - 1) for Δ ≥ 9. The best result found is a preprint for Δ ≥ 750. | [arXiv 2611.05423](https://arxiv.org/abs/2611.05423) |
| n, ω, χ | The order of the smallest triangle-free graph with chromatic number 6, which is between 32 and 40. | [Goedgebeur, On minimal triangle-free 6-chromatic graphs](https://arxiv.org/abs/1707.07581) |
| n, δ, γ | The best bound on γ for minimum degree 4. The best one found is 4n/11, and the cited paper doubts that it is sharp. | [Bujtás, Domination number of graphs with minimum degree five](https://arxiv.org/abs/1912.13499) |

## Proofs

The files are in `lean/mathlib/Impossible/Joint`.

| File | Content |
|---|---|
| `Params` | The nine parameters, on Mathlib's `SimpleGraph` |
| `Matching`, `Facts`, `MoreFacts` | The laws that make values impossible |
| `Tools`, `Union`, `Families` | Graphs with all nine parameters computed, and how the parameters behave under disjoint union |
| `Parts` | Unions of cliques, unions of stars, and fans of cliques, for the rules with a product |
| `Zykov` | Connected graphs with any clique number ω ≥ 2 and any chromatic number χ ≥ ω, by Zykov's construction |
| `Search` | Two tactics: `by_laws` proves that a graph obeys a rule, `found` checks that a graph has the values |
| `Singles`, `Pairs`, `Triples` | The rules |

The impossible direction needs few laws. Most are classical: χ ≤ Δ + 1, n ≤ αχ, n ≤ γ(Δ + 1), 2ν ≤ n ≤ α + 2ν, α + ν ≤ n. The possible direction needs a graph for every combination that satisfies the rule. A few families and their unions with separate cliques give most of them: complete multipartite graphs with at most two parts of more than one vertex, cliques with extra vertices joined to a part of the clique, and cliques with pendant vertices.

Most single laws are well known. No claim is made that the exact rules are new; the literature was searched only for the five triples above.

## Checks

- `tests/parameter_combinations.rs` computes the nine parameters of every graph in the table again with the engine, and checks that the table contains all graphs with up to 7 vertices.
- It checks that no rule excludes a graph in the table, and that every combination allowed by a rule with n occurs in the table, for n up to 10.
- It checks that the solver refuses every combination that a rule excludes, for values up to 5. Six new rows of the [list of impossible graphs](impossible-graphs.md), 207 to 212, came from this comparison.
- It checks that this page states the same rules and counts as the program.
- `lean/mathlib/Impossible.lean` fails the build if a rule uses anything but the three standard axioms of Lean.
