# Small counterexamples to Lovász's strong form of Ryser's conjecture

A hypergraph is **r-partite** here if its vertices are divided into r parts and every edge has exactly one vertex in each part. Its **matching number** ν is the largest number of pairwise disjoint edges. Ryser conjectured that (r − 1)ν vertices always meet all edges. In 1975 Lovász conjectured more: some r − 1 vertices can be deleted so that ν becomes smaller.

**Theorem 1.** Lovász's conjecture is false for r = 3, 4, 5, 6, 7 and 9. There are counterexamples with 15, 20, 30, 42, 56 and 90 vertices. For r = 3, 4 and 5 none has fewer vertices.

[Lean checks](../lean/mathlib/Impossible/LovaszRyser.lean) the first two sentences: `not_lovaszStatement` is the first one, for all finite r-partite hypergraphs. The last sentence is proved below in words and uses published theorems.

## What was known

| r | Smallest published example that we found | Here |
|---|---|---|
| 3 | 33 vertices, 22 edges ([Abiad, Garbe, Povill and Spiegel](https://arxiv.org/abs/2506.21286)) | 15 vertices, 13 edges |
| 4 | 140 vertices, 70 edges (same paper) | 20 vertices, 24 edges |
| 5 | none | 30 vertices, 40 edges |
| 6 | none | 42 vertices, 60 edges |
| 7 | none | 56 vertices, 84 edges |
| 9 | none | 90 vertices, 144 edges |

[Clow, Haxell and Mohar](https://arxiv.org/abs/2505.05339) disproved the conjecture first, for r = 3. For very large r it also fails if a [counterexample to Ryser's conjecture claimed by OpenAI](https://github.com/openai/math/blob/main/lean/docs/162.md) is right. That one is not explicit and names no value of r. So the conjecture was known to be false, and new here are the small sizes and the explicit examples for r = 5, 6, 7 and 9. A search on 30 December 2026 found no earlier ones.

These hypergraphs do not contradict Ryser's conjecture itself, nor the weaker form that Clow, Haxell and Mohar propose.

## The examples

An edge is written as a word: the letter at position c is its vertex in part c.

**r = 3.** 220, 022, 202, 430, 043, 304, 231, 123, 312, 441, 144, 414, 333. Here ν = 3.

**r ≥ 4.** Here ν = 2. Every part has r + 1 vertices: two special ones and r − 1 letters. For each position c there are r − 1 words w(c, i), which have a letter at every position except c. Each word gives two edges, one with each special vertex at position c. That makes 2r(r − 1) edges.

For r = 4, 5 and 6 there is a formula. The letter of w(c, i) at position c + j is i + s_j modulo r − 1, where positions count modulo r, j = 1, ..., r − 1, and

- s = (0, 0, 1) for r = 4,
- s = (0, 0, 2, 1) for r = 5,
- s = (0, 0, 1, 3, 1) for r = 6.

The words for r = 7 and 9 are in the Lean file.

## Why they work

The words satisfy three conditions.

1. Two words with the same c differ at every position.
2. If c ≠ d, then w(c, i) is disjoint from exactly one word w(d, j). It agrees with each other w(d, j) at exactly one position.
3. No three words with three different c are pairwise disjoint.

*ν = 2.* Suppose three edges are pairwise disjoint. If two of them have the same c, they have different special vertices, and different words, because equal words share their letters. So not all three have the same c. If exactly two have the same c, the word of the third is disjoint from two different words with this c, against condition 2. If all three have different c, their words contradict condition 3.

*Deleting a set S of r − 1 vertices leaves two disjoint edges.* Suppose it does not. If no special vertex at c is in S and two words w(c, i) keep all their letters, then they give two disjoint edges by condition 1. Also by condition 1, each letter in S meets at most one of the words w(c, i), and none if it is at position c. So for every c without a special vertex in S, there are at least r − 2 letters in S outside position c.

- *Two or more special vertices in S.* Then S has at most r − 3 letters, and some position has no special vertex in S. This is a contradiction.
- *One special vertex, at position c.* Then S has r − 2 letters, and for every d ≠ c all of them are outside position d. So all are at position c. The other special vertex at c remains, and so do all words w(c, i). For d ≠ c there are r − 1 words w(d, j), so one of them remains. It is disjoint from some w(c, i) by condition 2, and this gives two disjoint edges, a contradiction.
- *No special vertex.* Then at most one letter is deleted at each position, so S has one letter at every position except one. For these sets, a finite check finds two disjoint edges. Lean does this check for each r.

∎

## Fewest vertices

Let H be a counterexample with matching number ν, and let T be a set of vertices that meets every edge. If |T| ≤ ν + r − 2, delete r − 1 vertices of T. The other ν − 1 or fewer meet all edges that are left, so the matching number is smaller, a contradiction. So |T| ≥ ν + r − 1. Each part is such a set, so each part has at least ν + r − 1 vertices, and H has at least r(ν + r − 1).

- *r = 4 and 5.* If ν = 1, then T has at least r vertices. This contradicts a theorem of Tuza, that r − 1 vertices are enough if ν = 1 and r ≤ 5. So ν ≥ 2, and there are at least r(r + 1) vertices, which is 20 and 30.
- *r = 3.* Again ν ≥ 2. If ν = 2, then T has at least 4 = 2ν vertices. By Aharoni's theorem 2ν are enough, so H is extremal for Ryser's conjecture. For such hypergraphs [Haxell, Narins and Szabó](https://arxiv.org/abs/1401.0171) prove that two vertices can be deleted to lower ν (Corollary 1.2). So ν ≥ 3, and there are at least 15 vertices.

Tuza's and Aharoni's theorems are used as other papers quote them.

## What is open

- **r = 8.** No words satisfy conditions 1 to 3 if there is a group of 8 symmetries in which exactly one takes any given position to any other. A SAT solver excluded all five groups with 8 elements: ℤ₈, ℤ₄ × ℤ₂, ℤ₂³, the dihedral and the quaternion group. This rests on one solver. The same program finds words for r = 4, 5, 6, 7 and 9, each with a group of this kind. With less symmetry, or without any, the question is open for r = 8. Families with only 5 or 6 words for each position gave nothing either.
- **r = 10.** The same search gave no answer in 25 minutes for each of the two groups with 10 elements.
- **Infinitely many r.** If OpenAI's hypergraphs are right, they settle this for infinitely many large r, but without a single explicit one. No explicit infinite family is known to us.
- **A formula.** For r = 5 and r = 9 there is a common formula. Let A be an abelian group with r elements, G a group with r − 1 elements, and z ≠ 1 an element of its centre with z² = 1. Let f map the elements of A except 0 to G so that, for each t ≠ 0, the values f(x + t) f(x)⁻¹ for x ≠ 0, −t are all elements of G except z. Then the words with the letter i · f(p − c) at position p satisfy the three conditions. It works for the cyclic groups with 5 and 4 elements, and for A = F₃² with the quaternion group. No other case was found, so it may be a coincidence of small numbers.
- **A smaller number of edges.** Nothing is claimed about it.

## How they were found

A search among families of words, with a rotation of the parts as symmetry, minimised the number of sets of r − 1 vertices whose deletion lowers ν. It found the examples for r = 4 and 5 within a second. Their common pattern gave the three conditions, and a SAT solver found words that satisfy these for r = 7 and 9.
