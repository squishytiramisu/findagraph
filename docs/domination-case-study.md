# Case study: impossible combinations of domination parameters

This page is about seven facts of the form "no graph has these parameter values" (rows 200 to 206 of the [list of impossible graphs](impossible-graphs.md)). They were found by searching data for combinations that never occur, then proved on paper, then proved in Lean 4 with Mathlib. The solver uses all of them to refuse queries.

All graphs are finite and simple.

| Symbol | Parameter | Symbol | Parameter |
|---|---|---|---|
| γ | domination number | γ_R | Roman domination number |
| γ_t | total domination number | γ_P | power domination number |
| γ_c | connected domination number | γ′ | edge domination number, equal to the smallest size of a maximal matching |
| i | independent domination number | im | induced matching number |
| f | feedback vertex number | | |

## Results

| Row | For | Inequality | So no graph has, for example | Equality at n = 8 |
|---|---|---|---|---|
| 200 | no isolated vertex | γ + γ_P ≤ γ_R | γ = 4, γ_P = 2, γ_R = 5 | 5508 |
| 201 | connected, n ≥ 2 | γ + γ_c + 2 ≤ 2γ_R | γ = 4, γ_c = 9, γ_R = 7 | 5182 |
| 202 | every graph | γ_R ≤ i + γ′ | i = 5, γ′ = 3, γ_R = 9 | 1646 |
| 203 | every graph | im ≤ γ′ ≤ im + f | im = 2, f = 1, γ′ = 4 | 240 |
| 204 | no isolated vertex | γ_t ≤ γ + im | γ = 4, im = 2, γ_t = 7 | 578 |
| 205 | connected, n ≥ 2 | γ_c ≤ γ_R + im − 2 | γ_R = 8, im = 3, γ_c = 10 | 1794 |
| 206 | every graph | γ ≤ γ_R ≤ 2γ | γ = 3, γ_R = 7 | |

The last column counts the connected graphs on 8 vertices, out of 11,117, for which the bound is reached (in row 203, the upper bound).

The bounds are reached for arbitrarily large values. Rows 200, 202 and 204: k disjoint stars with three leaves. Rows 201 and 205: the path on 3k vertices, where γ = im = k, γ_R = 2k and γ_c = 3k − 2. Row 203: k disjoint 4-cycles, where im = f = k and γ′ = 2k.

Rows 205 and 206 give γ_c ≤ 2γ + im − 2. This improves the theorem of Duchet and Meyniel, γ_c ≤ 3γ − 2, for every graph with im < γ.

## What is new

Two searches of the literature looked for each inequality, for conjectures of the same form, and for results that imply it. "Not found" is a statement about these searches, not a proof that nobody has written the result down.

**No published statement or proof found**

- **Row 202**, γ_R ≤ i + γ′.
- **Row 204**, γ_t ≤ γ + im. For im = 1 it follows from Camby and Schaudt's theorem that γ_c ≤ γ + 1 in graphs without induced P₆ or C₆.
- **Row 205**, γ_c ≤ γ_R + im − 2. The weaker bound γ_c ≤ 2γ + im − 2 was not found either. For im = 1 it follows from the same theorem. For im = 2 it appears to follow from a conjecture of Camby and Schaudt whose proof Bonamy, Bousquet, Klimošová and Ouvrard have announced.

**Not found as statements, but short consequences of known work**

- **Rows 200 and 201** follow in a few lines from a 2004 description of minimum Roman dominating functions by Cockayne, Dreyer, Hedetniemi and Hedetniemi.
- **Row 203**: im ≤ γ′ is known. Equality for forests follows from the duality between packing and domination in block graphs, but was asked as an open question for trees in 2025 (Matsuda, Sato and Yoshida, Question 4.1); the Lean proof answers it with yes. The bound with f follows from the forest case.

**Known**

- **Row 206** is in the 2004 paper. It is proved here because the other rows are combined with it.

Not checked: "Varieties of Roman domination II" and a few other papers behind a paywall, and the open conjecture list of Graffiti.pc.

## Prerequisites proved in Lean

| File in `lean/mathlib/Impossible` | Content |
|---|---|
| `Defs` | The definitions of the parameters, on Mathlib's `SimpleGraph` |
| `RomanNormal` | Some minimum Roman dominating function has a vertex of value 1 next to vertices of value 0 only, and at most one vertex of value 1 next to each vertex of value 0 |
| `Cover` | A Kőnig-type lemma: a set of tasks splits into tasks matched to separate helpers and tasks whose helpers all lie in a small set |
| `EdgeDom` | Some minimum edge dominating set is a matching (Yannakakis and Gavril), so γ′ is the smallest size of a maximal matching |
| `PowerRoman`, `ConnectedRoman` | Rows 200, 201 and 206, and the theorem of Duchet and Meyniel |
| `IndependentRoman`, `Feedback` | Rows 202 and 203, with γ′ = im for forests |
| `TotalDomination`, `ConnectedMatching` | Rows 204 and 205 |

Each file starts with its proof in words. The proofs use Lean's three standard axioms and nothing else; `lean/mathlib/Impossible.lean` makes the build fail otherwise.

## How the combinations were found

1. 223 properties were computed for the 12,112 connected graphs with 2 to 8 vertices. For every three of 62 whole-number parameters, the facets of the convex hull of the values are the strongest linear inequalities that hold on these graphs. Of these, 6,140 are reached at every order from 5 to 8 and do not follow from inequalities in two parameters.
2. The same properties of 1,621 larger graphs with 9 to 17 vertices left 2,763. The others have a counterexample there or reach equality on fewer than 8 of them.
3. Most survivors are known, simple, or false for large graphs. For example, χ(Ḡ) plus treewidth ≤ n passed every test, but fails for large sparse graphs that have a perfect matching, no triangle and treewidth above n/2. The rows here were picked from those with an argument that works at every size.

## How the results were checked

- Lean checks the proofs, so what remains is whether the definitions say what they should. A separate brute-force program, written from the Lean definitions, agrees with findagraph on all 1,252 graphs with up to 7 vertices, except that Lean gives 0 where findagraph says "undefined" (γ_c of a disconnected graph, γ_t with an isolated vertex).
- The seven formulas have no counterexample among the 13,598 graphs with up to 8 vertices, connected or not.

## References

- Cockayne, Dreyer, Hedetniemi and Hedetniemi, [Roman domination in graphs](https://www.researchgate.net/publication/222403633_Roman_domination_in_graphs), 2004
- Camby and Schaudt, [The price of connectivity for dominating set](https://arxiv.org/abs/1303.2868), 2014
- Bonamy, Bousquet, Klimošová and Ouvrard, [slides announcing the proof](https://www.labri.fr/perso/pouvrard/data/slides/slides-poc-icgt.pdf), 2018
- Matsuda, Sato and Yoshida, [arXiv 2503.01500](https://arxiv.org/abs/2503.01500), 2025
