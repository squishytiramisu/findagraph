# Odd independent sets in outerplanar graphs

A set S of vertices is an **odd independent set** if no two of its vertices are adjacent and every vertex outside S has either no neighbour in S or an odd number of them. The largest size is α_od(G). Caro, Petruševski, Škrekovski and Tuza ask in [arXiv 2509.20763](https://arxiv.org/abs/2509.20763) whether α_od(G) ≥ n/7 for every outerplanar graph G with n vertices.

**Theorem.** Yes: every outerplanar graph with n vertices has an odd independent set of at least n/7 vertices.

The constant is best possible. A path with 6 vertices together with a vertex joined to all of them has n = 7 and α_od = 1. From known results on colourings we only found the bound n/8. A search on 30 December 2026 found no earlier answer.

The proof below needs a computer for a finite list, and it has not been refereed or formalised in Lean. The program is [`examples/outerplanar_odd.rs`](../examples/outerplanar_odd.rs):

```
cargo run --release --example outerplanar_odd
```

It takes about a minute. Two other programs, written separately, checked a list of the same kind for these joining steps and found no gap.

## Proof

Give each vertex in S the weight 6 and each other vertex the weight −1. The weight of S is 7|S| − n. We show that every connected outerplanar graph has an odd independent set of weight at least 0. This is enough, since odd independent sets of the components can be united.

**Pieces.** While a graph is being put together, a vertex is in S, or it has no, an odd number or an even positive number of neighbours in S so far. A finished vertex must not be in the last state. There are three kinds of pieces.

- A *rooted piece* is a graph with a root. Its table has the best weight of the other vertices for each state of the root.
- An *edge piece* has two ends u and v, which are adjacent. Its table has the best weight of the other vertices for each pair of states.
- A *chain* from u to v is a row of one or more edge pieces, each sharing an end with the next, with a rooted piece at each inner joint.

**Every connected outerplanar graph is made of these.** Take any vertex as the root. The blocks at the root, with everything that hangs from them, share only the root. Each such block is an edge or has a Hamiltonian cycle that bounds the outer face. In both cases let w be a neighbour of the root u along that cycle, or the other end of the edge. Then the block is an edge piece with ends u and w, once we know this: *a 2-connected outerplanar graph with an outer edge uv is an edge piece*. The inner face at uv is bounded by uv and a path from u to v with at least two edges. Each edge of this path is an outer edge or cuts off a smaller 2-connected outerplanar graph in which it is an outer edge. So the path is a chain, and the edge uv closes it. What hangs from a vertex of the block is a rooted piece, which is joined when that vertex is finished.

**Worse tables stay worse.** Each entry of a joined piece is a maximum of sums of entries of its parts. So if a table is replaced by one that is nowhere larger, the result is nowhere larger.

**The finite list.** The program makes lists of tables for the three kinds, with entries lowered to at most 6 and entries below −6 replaced by "impossible". It then checks that

1. the table of a single root and that of an edge are nowhere smaller than some table of the list, and
2. the same holds for every result of joining pieces whose tables are in the list.

By induction, the table of every piece is nowhere smaller than some table in the list. Every rooted table in the list has weight at least 0 when its root is finished. So the same holds for every connected outerplanar graph. ∎

The lists have 15 rooted tables, 1,315 for edge pieces and 2,652 for chains. As a test, the program also compares tables with the definition on random outerplanar graphs with up to 15 vertices.
