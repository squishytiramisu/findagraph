# A 6-pole that a smallest counterexample to the Berge-Fulkerson conjecture cannot contain

## Result

The Berge-Fulkerson conjecture [1, 2] says that every bridgeless cubic graph has six perfect matchings that together contain each edge exactly twice. We call six such matchings a *cover*. The conjecture is open, and this note does not settle it.

**Theorem.** Let G be a counterexample with the fewest vertices among all bridgeless cubic multigraphs. Then G does not contain the Petersen graph minus three pairwise disjoint edges as a subgraph.

The subgraph need not be induced. The three edges can be chosen in 145 ways, which fall into 4 classes under the symmetries of the Petersen graph. The theorem covers all of them.

The theorem is proved in Lean 4 with Mathlib as `smallest_bergeFulkerson_counterexample_petersen_free` in [BergeFulkerson.lean](../../../lean/mathlib/Impossible/BergeFulkerson.lean). The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

The theorem is stated for multigraphs, but it also holds for a smallest counterexample among simple graphs. If two vertices u and v are joined by two edges, let x and y be their other neighbours. Replace u and v by one edge xy. A cover of the smaller graph extends to the larger one: the two matchings that contain xy get xu and vy, and of the other four, two get each of the parallel edges. So a smallest counterexample among multigraphs is simple, and the smallest orders for simple graphs and for multigraphs agree. This remark is not part of the Lean proof.

## What was known

- **Small edge cuts.** Máčajová and Mazzuoccolo [3] proved that a smallest counterexample is cyclically 5-edge-connected. The proof treats edge cuts with at most 4 edges. Máčajová, Mazzuoccolo and Tabarelli [4] showed that if it has a 5-edge cut that separates two cycles, the two sides must behave in one of 13 ways. A preprint of Li [5] reports that 9 of these 13 are impossible.
- **An excluded subgraph.** Hägglund and Steffen [6, Theorem 4.2] proved that a smallest counterexample does not contain a certain subdivision of K₃,₃ with 12 vertices. Like our piece, it is joined to the rest of the graph by 6 edges. Neither piece contains the other. Theirs has more vertices than ours, which has 10. Ours has 12 edges, while deleting any two vertices from theirs leaves at most 11 of its 15 edges.
- **Small orders.** Brinkmann, Goedgebeur, Hägglund and Markström [7] report from a computer search that there is no counterexample with at most 36 vertices.
- **A related conjecture.** Gao [8] proved that a smallest counterexample to the Petersen colouring conjecture is cyclically 4-edge-connected. The proof treats edge cuts with 2 and 3 edges only.

The theorem does not follow from [3]. For each of the 4 classes there is a cyclically 5-edge-connected cubic graph with 20 vertices and girth 5 that contains the piece. [check_examples.py](check_examples.py) lists these graphs and checks them. They are 3-edge-colourable, so they are not counterexamples themselves.

**What is new here.** We found no earlier statement of the theorem. The search was made on 29 December 2026 and covered the papers below and web searches for work that cites [3], [4] and [6]. We read [3], [4], [6] and [8] in full. We read [5] and [7] only in part, and we cite [1] and [2] only as the sources of the conjecture. The method is not new. Exchanging matchings along paths, and replacing one side of a cut by a smaller piece, are the tools of [3] and [4].

## Proof

Label the Petersen graph with the outer cycle 0-1-2-3-4, the spokes i to i+5, and the inner edges 5-7, 7-9, 9-6, 6-8, 8-5. Let N be the graph without three disjoint edges. Six vertices of N have degree 2. In G each of them has one more edge, which we call a *leg*. Let O be the rest of G together with the legs. A leg may also join two vertices of N directly.

**States.** Six perfect matchings that contain each edge twice meet the legs in six sets S₁, …, S₆, and each leg lies in exactly two of them. We call this list, up to order, a *state*. A piece *allows* a state if six matchings of the piece, using each of its edges twice, produce it. G has a cover if and only if N and O allow a common state.

**Lemma 1 (exchange).** Suppose O allows S₁, …, S₆ and Sᵢ ≠ Sⱼ. Then the legs in exactly one of Sᵢ and Sⱼ can be split into pairs so that, for each pair {a, b}, O also allows the state in which a and b are exchanged between Sᵢ and Sⱼ.

*Proof.* Let Mᵢ and Mⱼ be the two matchings in O. The edges in exactly one of them form disjoint cycles and paths, and each path ends in two legs. These paths give the pairs. Exchanging Mᵢ and Mⱼ along one path gives two perfect matchings again, and no edge changes how often it is used. ∎

**Lemma 2 (tables).** For each class there is an ordered list of states with this property: if O allows any state in the list, then G has a cover.

*Proof.* Each state T in the list satisfies one of two conditions. Either N allows T, and then G has a cover. Or there are i and j such that every way to pair up the legs in Lemma 1 contains a pair whose exchange leads to a state earlier in the list. The claim follows by induction along the list. ∎

The lists have 194, 184, 275 and 231 states. They are in [BergeFulkersonTables.lean](../../../lean/mathlib/Impossible/BergeFulkersonTables.lean), with six matchings of N for each state of the first kind.

**The replacement.** Let Q be the 5-cycle q₀q₁q₂q₃q₄ with one more vertex q₅ joined to q₀. It has 6 vertices and 6 places for legs: one at each of q₁, q₂, q₃, q₄ and two at q₅. The table shows two ways to attach Q for each class. A leg is named by its vertex in N, and the legs are listed in the order q₁, q₂, q₃, q₄, q₅, q₅.

| Removed edges | First way | Second way |
| --- | --- | --- |
| 0-1, 2-3, 4-9 | 0, 4, 3, 9, 2, 1 | 0, 4, 3, 1, 2, 9 |
| 0-1, 2-3, 7-9 | 3, 1, 2, 7, 9, 0 | 0, 1, 2, 7, 9, 3 |
| 0-1, 2-3, 5-8 | 2, 1, 3, 8, 5, 0 | 0, 3, 1, 2, 5, 8 |
| 0-1, 3-8, 7-9 | 0, 1, 3, 7, 9, 8 | 0, 1, 3, 8, 9, 7 |

**Lemma 3.** In both ways, every state that Q allows is in the list of Lemma 2.

*Proof.* A finite check, which Lean carries out. ∎

**Lemma 4.** At least one of the two ways gives a connected bridgeless graph.

*Proof.* In each row both ways place the same leg a fifth. The sixth leg differs: it is b in the first way and b′ in the second. Since G has no bridge, a path in O joins a to some other leg c. If c ≠ b, use the first way, and otherwise the second. Now q₅ has legs a and d with c ≠ a, d, so the path leads from q₅ to a leg at one of q₁, …, q₄. Hence q₀q₅ is not a bridge. No other edge of Q is a bridge, since it lies on the 5-cycle. For an edge outside Q, contract N in G and Q in the new graph to one vertex each. This gives the same graph twice. Contraction does not create bridges, so the edge is not a bridge there. Q is connected, so the edge is not a bridge in the new graph either. The same contraction shows that the new graph is connected. ∎

*Proof of the theorem.* Suppose G contains N. Replace N by Q in the way that Lemma 4 gives. The new graph G′ is cubic, connected and bridgeless, and has 4 vertices fewer than G. Since G is a smallest counterexample, G′ has a cover. So Q and O allow a common state. By Lemma 3 this state is in the list, and by Lemma 2 G has a cover. This is a contradiction. ∎

## How it was checked

| Part | Checked by |
| --- | --- |
| The whole theorem, for finite cubic multigraphs | Lean, with the final theorem in `BergeFulkerson.lean` |
| Lemma 1 | Lean, `Outer.exists_swap` in `KempeSwap.lean` |
| Lemmas 2 and 3 | A checker proved correct in `BergeFulkersonCheck.lean` and run by the kernel of Lean on the four tables. `native_decide` is not used |
| Lemma 4 | Lean, `small_isBridgeless` in `BergeFulkerson.lean` |
| That N is reducible in all 4 classes | Also two separate Rust programs, described in the [README](README.md) |

[make_lean_tables.py](make_lean_tables.py) finds the lists and writes the table file. It does not have to be trusted, because Lean checks its output.

To repeat the checks, run this in `lean/mathlib`:

```
lake exe cache get
lake build --wfail
```

The build fails if the theorem uses any axiom other than the three named above.

## Citing and reusing

This note and the proofs are the work of [squishytiramisu](https://github.com/squishytiramisu). They are under the [Apache License 2.0](../../../LICENSE). If you use them in a publication, please cite them.

## References

1. D. R. Fulkerson, Blocking and anti-blocking pairs of polyhedra, Math. Programming 1 (1971), 168–194. [doi:10.1007/BF01584085](https://doi.org/10.1007/BF01584085)
2. P. D. Seymour, On multi-colourings of cubic graphs, and conjectures of Fulkerson and Tutte, Proc. London Math. Soc. (3) 38 (1979), 423–460. [doi:10.1112/plms/s3-38.3.423](https://doi.org/10.1112/plms/s3-38.3.423)
3. E. Máčajová and G. Mazzuoccolo, Reduction of the Berge-Fulkerson conjecture to cyclically 5-edge-connected snarks, Proc. Amer. Math. Soc. 148 (2020), 4643–4652. [doi:10.1090/proc/15057](https://doi.org/10.1090/proc/15057)
4. E. Máčajová, G. Mazzuoccolo and G. Tabarelli, Cycle separating cuts in possible counterexamples to the cycle double cover and the Berge-Fulkerson conjectures, Ars Math. Contemp. 26 (2026), #P2.03. [doi:10.26493/1855-3974.3409.c13](https://doi.org/10.26493/1855-3974.3409.c13) (open access)
5. H. Li, Route-coherent Kempe closure and cycle-separating 5-cuts in a minimum counterexample to the Berge–Fulkerson conjecture, preprint, 2026. [doi:10.5281/zenodo.24054897](https://doi.org/10.5281/zenodo.24054897)
6. J. Hägglund and E. Steffen, Petersen-colorings and some families of snarks, Ars Math. Contemp. 7 (2014), 161–173. [Open access PDF](https://amc-journal.eu/index.php/amc/article/download/288/247/0)
7. G. Brinkmann, J. Goedgebeur, J. Hägglund and K. Markström, Generation and properties of snarks, J. Combin. Theory Ser. B 103 (2013), 468–488. [arXiv:1206.6690](https://arxiv.org/abs/1206.6690)
8. Y. Gao, The possible minimum counterexample of Petersen colouring conjecture, Advances in Applied Mathematics (Hans Publishers) 15(4) (2026), 163–169, in Chinese. [doi:10.12677/aam.2026.154146](https://doi.org/10.12677/aam.2026.154146) (open access)
