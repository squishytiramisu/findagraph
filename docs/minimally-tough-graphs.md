# Minimally tough graphs with large minimum degree

A graph that is not complete has **toughness** t(G) = min |S| / ω(G − S), over all vertex sets S for which G − S has ω(G − S) ≥ 2 components. It is **minimally t-tough** if its toughness is t and deleting any edge makes it smaller. Hasanvand asked whether some constant c bounds the minimum degree by ⌈c·t⌉, and conjectured that none does ([arXiv 2505.08131](https://arxiv.org/abs/2505.08131), Conjecture 4.1). The largest ratio of minimum degree to toughness given there is 6, for graphs with 70 vertices. A search of the literature on 29 and 30 December 2026 found no earlier proof of the conjecture.

A draft of a paper is in [`paper/minimally-tough-graphs.pdf`](../paper/minimally-tough-graphs.pdf), with its [source](../paper/minimally-tough-graphs.tex).

**Theorem 1.** For every rational number t > 3 and every d there is a minimally t-tough graph with minimum degree at least d.

So **no constant c works**, and the conjecture is true. Even with a fixed toughness t > 3 the minimum degree is not bounded. This answers Problem 4.2 of the same paper for these t: no function f(t) bounds the minimum degree. For t ≤ 3 this construction does not answer it. Lean proves this, in [`MinimallyTough.lean`](../lean/mathlib/Impossible/MinimallyTough.lean): `exists_minimallyTough_degree_ge` is Theorem 1 and `no_constant_bounds_minDegree` is the conjecture.

Theorem 1 does not name the graph exactly, and its graphs are larger than necessary. Theorem 2 below gives small ones. It is proved in words only.

## Relation to Zheng and Sun

Katona and Varga conjectured that every minimally t-tough graph has a vertex of degree ⌈2t⌉. W. Zheng and L. Sun disproved this in *Disproof of a conjecture on minimally t-tough graphs*, Discrete Math. 347 (2024), 113982 ([doi](https://doi.org/10.1016/j.disc.2024.113982)). For k ≥ 2 they replace each vertex of the cycle with 2k + 1 vertices by two vertices that are not joined. This graph is 4-regular and minimally t-tough with t = 1 + 1/(2k − 1) (their Theorem 9).

- **No overlap with Theorems 1 and 2.** Their graphs have toughness at most 4/3 and degree 4, which is less than 4 times the toughness. Theorems 1 and 2 are about toughness above 3 and unbounded degree.
- **The doubling is not new.** They double odd cycles, and we double other graphs.
- **Problem 10** asks for other regular graphs without a vertex of degree ⌈2t⌉. The graphs of Theorem 2 are such graphs: they have degree 4a ≥ 28, and ⌈2t⌉ ≤ 10. They are not the first. Cheng, Li and Liu gave 4-regular and 6-regular ones ([doi](https://doi.org/10.1016/j.disc.2026.114993)).
- **Conjecture 3** says that every minimally t-tough graph that is not regular has a vertex of degree ⌈2t⌉. Hasanvand disproved it ([arXiv 2505.08131](https://arxiv.org/abs/2505.08131), Theorems 3.1 and 3.2). Theorem 1 does not say whether its graphs are regular, and those of Theorem 2 are regular, so neither is used against it here.

## Proof of Theorem 1

Let a ≥ 2 be such that n = (t + 1)(a + 1) is a whole number. Take two copies of each number from 0 to n − 1, and join two different vertices if their numbers differ by a or by more than 2a. Call this graph G.

**G has toughness at most t.** The numbers 0, a + 1, ..., 2a are independent. Deleting the copies of all others leaves 2(a + 1) isolated vertices, and 2n − 2(a + 1) = t · 2(a + 1).

**G has toughness at least t, if t ≥ 3.** Delete a set S so that k ≥ 2 components are left, and let T be the set of vertices that are left. We show k ≤ 2(a + 1) and 3k + |T| ≤ 8(a + 1). Then tk + |T| ≤ 2(t − 3)(a + 1) + 8(a + 1) = 2n = |S| + |T|, so tk ≤ |S|.

Two numbers in different components differ by at most 2a, but not by a.

*The count.* Take k′ of the components, with vertex set T′. Sort their numbers into c classes so that two numbers in one class always differ by 0 or a. Then k′ ≤ 2c and 3k′ + |T′| ≤ 8c. To see this, give each class two places, one for each copy. A single vertex takes the place of its class and copy, and a larger component takes both places of each class that it uses. If two components use the same class, they contain the two copies of one number. These have the same neighbours, so both are single vertices and take different places. A component with m vertices and p places has 3 + m ≤ 4p: for a single vertex this is clear, and otherwise m ≤ 2p and p ≥ 2. Adding this up gives the claim.

- *No component has two numbers that are more than 2a apart.* Then no two numbers in T are. So there is at most one x such that x and x + 2a are both used. Sort by the remainder modulo a, and give x + 2a a class of its own. There are at most a + 1 classes, and the count gives both bounds.
- *A component P has numbers x and y > x + 2a.* All other components, with vertex set R, lie between y − 2a and x + 2a, which are less than 2a apart. Sort R by the remainder modulo a. If there are c classes, then 3(k − 1) + |R| ≤ 8c and k − 1 ≤ 2c ≤ 2a. A number in P with one of these c remainders is the smallest number of R plus 2a or the largest minus 2a, so there are at most 4 such vertices. For each of the other a − c remainders P has at most 4 numbers within 2a of a fixed number in R, so at most 8 vertices. Together 3k + |T| ≤ 3 + 8c + 4 + 8(a − c) < 8(a + 1).

**Many edges are needed.** Let 1 ≤ j ≤ a − 1, and let u and w = u + 2a + j be numbers. The numbers u, u + j and u + a + m for 1 ≤ m ≤ a with m ≠ j are independent, and u is the only one joined to w. Delete all vertices except the copies of these a + 1 numbers and one copy of w, and also the edge from this copy to one copy of u. This leaves 2(a + 1) components, but only t · 2(a + 1) − 1 vertices were deleted. So the toughness drops.

**The minimal graph.** Delete edges from G as long as the toughness stays t. The result is minimally t-tough, and it still contains every edge whose deletion from G lowers the toughness, since deleting other edges as well does not raise it again. Since t > 3, we can choose a > d so large that n ≥ 4a + 2d. Then each number u has the d partners u + 2a + j or the d partners u − 2a − j, with 1 ≤ j ≤ d, in both copies. So the minimum degree is at least 2d. ∎

## Small graphs

**Theorem 2.** For a ≥ 7 let H be the graph on the integers modulo n = 6a − 1 in which two vertices are adjacent if their cyclic distance is a or one of 2a + 1, ..., 3a − 1. Let G be the graph with two copies of every vertex of H, in which copies of adjacent vertices are adjacent. Then G is 4a-regular and minimally t-tough, with t = (5a − 2)/(a + 1).

So the ratio of degree to toughness is 4a(a + 1)/(5a − 2) > 4a/5. The toughness stays below 5 while the degree grows without bound.

| a | Vertices of G | Degree | Toughness | Ratio |
|---:|---:|---:|---:|---:|
| 6 | 70 | 24 | 4 | 6 |
| 7 | 82 | 28 | 33/8 | 6.79 |
| 10 | 118 | 40 | 48/11 | 9.17 |
| 20 | 238 | 80 | 14/3 | 17.14 |

The first row, where the theorem was checked by computer only, has the same order, degree and toughness as one of Hasanvand's two examples.

## How it was found

Let H be any graph with n vertices and independence number α in which every edge is critical: deleting it makes α larger. If doubling H gives toughness (n − α)/α, then the doubled graph is minimally tough (the argument is step 3 below). So a program searched for circulant graphs with only critical edges and a large value of 2d·α/(n − α). The best ones all had the pattern above.

## Proof of Theorem 2

Write d(x, y) ≤ n/2 for the cyclic distance. Call x and y *far* if d(x, y) ≥ 2a + 1. Far vertices are adjacent, since d(x, y) ≤ 3a − 1. Two vertices that are not far are adjacent exactly if d(x, y) = a. An *arc* is a set of consecutive vertices. Note that 3 < t < 5 and t = 5 − 7/(a + 1).

**1. Upper bound.** The set I = {0, 2a} ∪ {a + 1, ..., 2a − 1} is independent, and has a + 1 vertices. Delete both copies of the other 5a − 2 vertices. This leaves 2(a + 1) isolated vertices, so t(G) ≤ t.

**2. Lower bound.** Let S be a vertex set of G for which G − S has at least two components. Let U be the set of vertices of H of which at least one copy is left. In H[U] let i be the number of isolated vertices, j the number of larger components, and w = 2i + j. Then ω(G − S) ≤ w and |S| ≥ 2(n − |U|). If i + j = 1, then U is a single vertex, both copies are left, and |S| = 2(n − 1) ≥ 2t. Otherwise i + j ≥ 2, and it is enough to show

> f(U) = t·w + 2|U| ≤ 2n = 12a − 2.

*Case A: U lies in an arc of 2a + 1 vertices.* No two vertices of U are far, so all edges in U join vertices at distance a. The arc splits into a − 1 pairs {x, x + a} and one triple {x, x + a, x + 2a}. A pair adds at most max(2t + 2, t + 4) = 2t + 2 to f. The triple adds at most max(4t + 4, t + 6) = 4t + 4. Together f ≤ (a − 1)(2t + 2) + 4t + 4 = 2(a + 1)(t + 1) = 2n.

*Case B: no two vertices of U are far, but U does not lie in such an arc.* Take m in U, and the first and last vertex of U in the arc from m − 2a to m + 2a, which contains U. These two and m are three vertices with gaps of at most 2a, which add up to 6a − 1. So the gaps are 2a, 2a and 2a − 1. A further vertex of U cannot lie in a gap of 2a − 1, since it would be far from the opposite vertex. In a gap of 2a, it must be next to the end that borders the gap of 2a − 1. So |U| ≤ 5, w ≤ 10 and f ≤ 10t + 10 < 60 ≤ 12a − 2.

In the other cases some component C of H[U] contains two far vertices x and y. Let R = U ∖ C, which is not empty. No vertex of R is far from a vertex of C.

*Case C: R lies in an arc of 2a + 1 vertices.* Let p and q = p + s be its first and last vertex in the shortest such arc, so 0 ≤ s ≤ 2a. Let Z be the arc from q − 2a to p + 2a. It has 4a + 1 − s vertices. The vertices that are not far from p and q are those of Z and, if s = 2a − 1 or s = 2a, one or two more on the other side of the circle.

- *s ≤ 2a − 1.* Vertices of R are joined only at distance a, and never three in a row, since s < 2a. A component of R has one vertex or is a pair {u, u + a}. A neighbour u ± a of a component is in Z but not in U. Every vertex u of R has one of u − a, u + a in Z, and both exactly if q − a ≤ u ≤ p + a. No vertex of Z is counted for two components, since u and u + 2a are not both in R. If C lies in Z, then f ≤ t + 2|Z| + the sum, over the components of R, of (t times its weight in w − 2 times the number of its neighbours in Z).
  - If s ≤ a − 1, all components are single vertices with two neighbours in Z. So f ≤ t + 2(4a + 1 − s) + (s + 1)(2t − 4), which grows with s since t > 3. For s = a − 1 it is t(2a + 1) + 2a + 4.
  - If s ≥ a, the arc from p to q consists of s − a + 1 pairs {u, u + a} and 2a − s − 1 other vertices. A pair adds at most 2t − 2, another vertex at most 2t − 4. So f ≤ t + 2(4a + 1 − s) + (s − a + 1)(2t − 2) + (2a − s − 1)(2t − 4) = t(2a + 1) + 2a + 4, for every s.

  Since t(2a + 1) + 2a + 4 = 12a − 5 + 7/(a + 1), this is less than 12a − 2. If s = 2a − 1, C can contain one vertex outside Z, which adds 2. The sum 12a − 3 + 7/(a + 1) is still less than 12a − 2 because a ≥ 7.
- *s = 2a.* Now Z is the arc from p to q itself. It contains no far pair, so C contains one of the two vertices on the other side, q + 2a − 1 and q + 2a. The second one is far from all vertices between p + 2 and q − 1, and the first one from all between p + 1 and q − 2. So |R| ≤ 3 and w ≤ 7. Since |U| ≤ 2a + 3, f ≤ 7t + 4a + 6 < 4a + 41 ≤ 12a − 2 for a ≥ 6.

*Case D: R does not lie in such an arc.* If no two vertices of R are far, then R has the form of case B. Its three vertices with gaps 2a, 2a and 2a − 1 leave no other vertex that is not far from all three except the two named there. So |U| ≤ 5, and f ≤ 10t + 10 as before. Otherwise let b and c in R be far. They are adjacent, and lie in one component.

The vertices that are not far from x and y form two arcs, one on each side, with 4a + 1 − D and 4a + 1 − (n − D) vertices, where D is the length of one arc between x and y. That is 2a + 3 in total. Both arcs have at most 2a vertices, so b and c lie in different ones, and x, b, y, c are in this cyclic order. The same count holds for b and c. Each vertex of U is outside the component of b and c, or outside C, so it is not far from both b and c, or not far from both x and y. So |U| ≤ 4a + 6.

Let v be a vertex of U in a third component, and let it lie between x and b, say. It is not far from y and c. So it lies in the arc from y − 2a to c + 2a, which has g − 2a + 2 vertices, where g ≤ 2a is the gap between y and c. So the gap opposite to v has at least 2a − 1 edges, and there are at most 2 such v for each such gap. The four gaps add up to 6a − 1. So at most three of them are that large, and if there are three, the bounds g − 2a + 2 add up to at most 4. In each case U has at most 4 vertices in third components, and w ≤ 1 + 1 + 2·4 = 10. So f ≤ 10t + 2(4a + 6) < 8a + 62 ≤ 12a − 2 for a ≥ 16. For 7 ≤ a ≤ 15 a program went through all choices of x, y, b, c and the third components, and the largest bound for f was less than 2n each time.

**3. Every edge is needed.** Let uw be an edge of H, and suppose that H has an independent set I of a + 1 vertices with u in I, in which u is the only neighbour of w. In G, let S be all copies of vertices outside I ∪ {w}, and one copy of w. Delete the edge between the other copy w₁ and one copy u₁ of u. Then u₁ is isolated, w₁ and the second copy of u form a component, and the copies of the other a vertices of I are isolated. These are 2(a + 1) components, and |S| = 2(5a − 2) − 1. So the toughness is now less than t.

By symmetry it is enough to give I for one edge of each distance:

- Distance 2a + k with 1 ≤ k ≤ a − 1: u = 0, w = 2a + k and I = {0, 2a, k} ∪ {a + m : 1 ≤ m ≤ a − 1, m ≠ k}. The distances from w to the vertices of I other than 0 are k, 2a and a + k − m, which are at most 2a and not a.
- Distance a: u = 1, w = a + 1 and I = {0, 1, 2a} ∪ {a + m : 2 ≤ m ≤ a − 1}. The distances from w to the others are a + 1, a − 1 and m − 1.

In both cases I is independent: it contains 0 and 2a, and exactly one of m and a + m for each m from 1 to a − 1. This completes the proof. ∎

## What was checked by computer

- `tests/tough_family.rs` computes the toughness of G for a = 4 to 6 from all vertex sets of H up to rotation, without using the proof, and checks that every edge is needed. The case a = 7 has 5.4 · 10¹⁰ sets and takes some minutes on 12 threads (`cargo test --release --test tough_family -- --ignored graph_with_82_vertices`). It gives 33/8. So the graph with 82 vertices and ratio 6.79 does not depend on the proof.
- For a = 3 the toughness is 22/7, less than the formula. The theorem does not hold there.
- Step 3 was checked on every edge of G for a = 6 to 20, by deleting the edge and counting components.

The proof of Theorem 2 has not been refereed, and is not proved in Lean.
