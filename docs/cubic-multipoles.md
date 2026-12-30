# Cubic multipoles

`src/cat/multipole.rs` computes exact boundary relations, counts, and edge-labelling witnesses for cubic multipoles under local edge-labelling rules. It targets three questions about perfect matchings in cubic graphs, numbered here as in the project's list of open problems: **#57** (snarks without a cover by four perfect matchings), **#99** (Fan–Raspaud), and **#98** (Berge–Fulkerson), with a trait interface (`LabelSystem`) that also accommodates flow (**#95**) and cycle-cover (**#94**) rules.

It is a sibling to [`src/cat/fold.rs`](../src/cat/fold.rs), not an adaptation of it: where `fold.rs` keeps open *vertices* on the boundary for general structures, `multipole.rs` keeps open *half-edges* (legs) of cubic graphs and stores sparse boundary relations explicitly so pieces can be joined, self-glued, compared for containment, and Kempe-closed.

## 1. Mathematical model

A **cubic `k`-pole** `M` consists of:

- degree-3 internal vertices `0..|V(M)|`,
- internal edges (parallel edges and self-loops are permitted; a self-loop contributes 2 to its vertex's degree and forces the remaining incident edge to be a bridge), and
- `k` ordered boundary legs `0..k`, each either a dangling edge attached to a vertex or one end of a **straight edge** joining two legs directly with no vertex.

Double counting half-edges gives `3|V(M)| = 2|E_int| + L_dangling`, and straight edges come in pairs, so always `|V(M)| ≡ k (mod 2)`.

A **label system** specifies a finite set of edge labels `0..L`, a valid ordered vertex-triple predicate on `(a, b, c)`, an involution `dual` applied when two half-edges are glued, an optional additive `edge_cost`, and an index-permutation symmetry group acting on all legs simultaneously.

### Matching-cover systems

Each edge carries a subset of `n` matching indices. At every degree-3 vertex, the three incident labels must be pairwise disjoint with union equal to all `n` indices. Repeated matchings are allowed, and `dual` is the identity:

| System | Problem | Indices | Allowed label sizes | Labels `L` | Ordered vertex triples | Unordered triples | Index symmetries |
| --- | --- | ---: | --- | ---: | ---: | ---: | ---: |
| `FourCover` | #57 | 4 | `{1, 2}` | 10 | 36 | 6 | `S_4` (24) |
| `FanRaspaud` | #99 | 3 | `{0, 1, 2}` | 7 | 24 | 4 | `S_3` (6) |
| `BergeFulkerson` | #98 | 6 | `{2}` | 15 | 90 | 15 | `S_6` (720) |

Note that `FanRaspaud` allows the empty label `{}` (corresponding to an edge omitted by all three matchings).

### Parity and forced bridges

For any valid labelling of a cubic `k`-pole `M` in a matching-cover system, every vertex sees each matching index `i` exactly once. Summing over `V(M)` shows that index `i` appears on a number of boundary legs congruent to `|V(M)| mod 2` (and straight edges contribute either 0 or 2 occurrences of `i`).

A **forced bridge** is an internal edge whose removal splits a connected component into two parts, at least one of which carries no legs (a self-loop immediately forces its vertex's third edge to be a bridge). Any forced bridge is a bridge in every closed completion of `M`, so parity forces it to carry *all* matching indices. Since none of #57, #99, #98 includes the full index set as a label, any piece with a forced bridge has an empty boundary relation. In particular, every 1-pole has an empty relation in all three systems.

### Operations and symmetry

- **Relation `R(M)`.** The set of all boundary label tuples `(t_0, ..., t_{k-1})` extendable to a valid labelling of `M`, optionally carrying exact extension counts in `crate::cat::exact::Exact`.
- **Join.** Gluing leg `a` of `M` to leg `b` of `N` keeps pairs of tuples with `t_b == dual(t_a)` and projects those two legs away. Counts multiply and add over glued labels. Remaining legs are those of `M` in ascending order followed by those of `N` in ascending order.
- **Self-glue.** Gluing leg pairs within a single relation keeps matching tuples (`t_b == dual(t_a)`), projects those legs away, and keeps remaining legs in ascending order.
- **Close.** A 0-leg relation reduces to a single exact count (`0` means no labelling).
- **Leg permutation.** `permute_legs(perm)` uses the **gather** convention: `new_tuple[i] = old_tuple[perm[i]]`, so `perm[i]` names the old leg moved to position `i`.
- **Symmetry.** Permuting matching indices maps `R(M)` to itself acting on *all* legs simultaneously. Any canonicalisation for cache lookup must record the permutation used; both sides of a join must never be quotiented independently.

## 2. Module API (`src/cat/multipole.rs`)

### Trait and built-in systems

- `LabelSystem`: `name`, `num_labels`, `num_indices`, `label_mask`, `label_from_mask`, `label_size`, `contains_index`, `dual`, `valid_triples`, `is_valid_triple`, `symmetries`, `edge_cost`, `is_parity_admissible`, `format_label`.
- Built-in systems: `FourCover`, `FanRaspaud`, `BergeFulkerson`.

### Types

- `Endpoint::{Vertex(usize), Leg(usize)}` and `Edge { a, b }`, with helpers `Edge::internal`, `Edge::dangling`, `Edge::straight`.
- `Multipole`:
  - Constructors: `new`, `from_edges`, `from_graph`, `from_graph6`, `empty`, `straight_edge`, `single_vertex`, `digon`, `triangle`, `cycle(k)`, `two_vertex_tree`, `three_vertex_path`.
  - Queries and validation: `num_vertices`, `num_legs`, `edges`, `validate`, `check_parity`, `is_connected`, `is_simple`, `has_forced_bridge`, `to_graph`.
  - Structural operations: `remove_vertices`, `remove_edges`, `permute_legs`, `compose`, `self_glue`.
- `Relation`: sorted unique `indices: Vec<u64>` encoded in little-endian base-`L` (`index = t[0] + t[1]*L + ... + t[k-1]*L^(k-1)`), plus optional `counts: Option<Vec<Exact>>`. Zero-count tuples are omitted.
  - Methods: `new`, `empty`, `system_name`, `num_legs`, `num_labels`, `len`, `is_empty`, `has_counts`, `indices`, `counts`, `contains_index`, `contains_tuple`, `count_of_index`, `count_of_tuple`, `total_count`, `is_subset_of`, `decode_at`, `tuples`, `iter_tuples`, `apply_symmetry`, `is_symmetry_closed`, `without_counts`.

### Engine operations

| Function | Purpose |
| --- | --- |
| `relation(m, sys, with_counts)` / `relation_with_limit(..., max_entries)` | Compute `R(M)` with optional `Exact` counts; returns `Err` on invalid input, overflow, or oversized tables (default `DEFAULT_MAX_ENTRIES = 20_000_000`). |
| `join(a, b, pairs, sys)` | Join two relations along one or more `(leg_a, leg_b)` pairs via hash-bucketed matching on glued keys. |
| `self_glue(r, pairs, sys)` | Self-glue one or more leg pairs within `r`. |
| `permute_legs(r, perm)` | Reorder legs (gather convention). |
| `close(r)` / `close_multipole(m, sys)` | Extract the exact count of a closed graph (0-leg relation). |
| `witness(m, sys, target)` / `witness_with_limit` | Extract an explicit edge labelling matching `target` (or any valid labelling when `target` is `None`). For non-self-dual systems, edge `e` stores the label at `e.a` and `e.b` carries `dual(label)`. |
| `verify_witness(m, sys, labelling, target)` | Independently check every vertex triple, edge duality, and boundary target. |
| `parity_admissible_tuples` / `parity_admissible_indices` | Enumerate all parity-admissible boundary tuples for a `k`-pole. |
| `canonicalize_tuple(sys, tuple)` | Lexicographically smallest image under `sys.symmetries()` together with the symmetry index used. |

All fallible functions return `Result<_, String>` rather than panicking on invalid multipoles, bad leg indices, or oversized tables.

## 3. Algorithms

1. **Precomputed triple completion (`TripleTable`).** For every valid vertex rule, lookup tables index all valid triples by any subset of fixed slots (0, 1, 2, or 3). For matching-cover systems, 2 fixed labels determine the 3rd in O(1).
2. **Vertex-by-vertex frontier DP.** A greedy vertex ordering (trying every starting vertex for `n <= 64`) minimizes `(max_frontier_width, sum_of_widths)` while prioritizing vertices that close edges. When `L <= 16` and the maximum frontier width is `<= 32`, frontier states pack into a single `u128` (4 bits per open half-edge) in a hash map using a fast non-cryptographic hasher. Straight edges are checked and expanded after vertex contraction.
3. **Greedy min-leg tensor-network contraction (`contract_closed_network` + `find_contraction_plan`).** For closed graphs with `max_frontier_width > 6` and `|V| >= 4` (such as `W34` under #98, whose pathwidth exceeds 6 even though it has 3-edge cuts, and Flower `J7`), each vertex starts as a 3-leg relation (self-loops immediately self-glued). Before executing any `join`, `find_contraction_plan` simulates lightweight contraction trees (pure greedy, seeded by initial adjacent pairs, and deterministic tie-broken restarts up to width `<= 6`) and picks the plan minimizing `(max_out_legs, sum_of_squared_out_legs)`. This keeps both `J7` (in both `(c,a,b,d)` and interleaved `4*i+{0,1,2,3}` vertex orderings) and `W34` within width `<= 6` regardless of vertex numbering. Disconnected components multiply at the end.
4. **Backward-trace witness extraction.** `witness_with_limit` runs a forward reachability DP recording one predecessor state and chosen vertex triple per reachable state, then traces backward to reconstruct edge labels and validates the result with `verify_witness`. This guarantees `witness(m, sys, t).is_some() <=> t ∈ R(M)` without backtracking dead ends on unsatisfiable instances.

## 4. Calibration gates (G-A to G-D)

These values are checked twice: by the unit tests of `src/cat/multipole.rs` and `src/cat/multipole_reduce.rs`, and by `tests/multipole_oracle.rs`, which has its own enumerator and compares relations tuple by tuple with the engine. The oracle also compares both on 240 random cubic graphs with at most 14 vertices and on 30 random joins.

### G-A: Closed graphs (ordered labellings)

| Graph | Vertices | #57 (`FourCover`) | #99 (`FanRaspaud`) | #98 (`BergeFulkerson`) |
| --- | ---: | ---: | ---: | ---: |
| `K4` | 4 | 36 | 24 | 90 |
| `K3,3` | 6 | 216 | 156 | 900 |
| Petersen (`IheA@GUAo`) | 10 | 0 | 120 | 720 |
| Flower `J5` (`Ss@HOo?@GD?K???C_@O?K??@?@G_@P??o`) | 20 | 4,800 | 12,060 | 95,040 |
| Flower `J7` | 28 | 231,168 | 544,236 | 9,918,720 |
| `W34` | 34 | 0 | 545,760 | 5,322,240 |

### G-B: Composition from pieces

- `W34` rebuilt from 3 copies of `(Petersen - adjacent pair, 8v, 4 legs)` joined to `(K3,3 - P3, 3v, 5 legs)` in a ring plus 1 center vertex gives `(0, 545760, 5322240)`.
- Replacing one `K3,3 - P3` with `Heawood - P3` (`11v, 5 legs`) produces a cubic graph of order 42, girth 5, `#57 = 0`, and `#99 = 16,770,432` (matching the independent oracle's direct PM enumerator). Note that alternative leg pairings of `Heawood - P3` also give order 42, girth 5, `#57 = 0`, with `#99 = 16,694,976`.

### G-C: Boundary relation sizes (distinct tuples, total labellings)

| Multipole | Legs | #57 | #99 | #98 |
| --- | ---: | ---: | ---: | ---: |
| Petersen − adjacent pair | 4 | 412 (876) | 265 (696) | 1,305 (3,870) |
| `K3,3` − 3-vertex path | 5 | 720 (720) | 360 (360) | 3,240 (3,240) |
| 4-cycle | 4 | 298 | 139 | 795 |
| 5-cycle | 5 | 1,500 | 780 | 6,570 |
| Parity-admissible tuples | 4 | 640 | 301 | 1,725 |
| Parity-admissible tuples | 5 | 6,240 | 2,100 | 23,220 |
| Any 1-pole | 1 | 0 | 0 | 0 |

### G-D: Containment and Kempe closure (cycle legs `0,1,2,3` cyclic)

- Digon contains straight edge, and triangle contains single vertex, in all three systems.
- 4-cycle contains:
  - `#99`, `#98`: straight pairs `01|23`, `03|12`, and 2-vertex tree `02|13` (not straight `02|13`, not trees `01|23` or `03|12`).
  - `#57`: only 2-vertex tree `02|13`.
- Kempe fixed-point sets `K` (from `src/cat/multipole_reduce.rs` and `tests/multipole_oracle.rs`):
  - 4-cycle: `#57 = 210`, `#99 = 126`, `#98 = 0`.
  - 5-cycle: `#57 = 4,740`, `#99 = 1,320`, `#98 = 16,650`; not reducible to any of the smaller loopless 5-poles even with Kempe (25 simple with no excess straight edges on `n > 1`, 35 allowing digons with no excess straight edges, 90 total loopless with `|V| ∈ {1, 3}` and no closed 0-leg components).

## 5. Extensions (#95 and #94)

Unit tests in `src/cat/multipole.rs` demonstrate that `LabelSystem` extends beyond matching covers without changing the engine:

- **Tutte 5-flow (#95).** 4 labels representing `{1, 2, 3, 4} mod 5`, `dual(x) = -x mod 5`, vertex rule `a + b + c ≡ 0 (mod 5)`, `num_indices() = 0`. Recovers the flow polynomial values at `q = 5`: `K4 = 24`, Petersen `= 240`, with verified witnesses.
- **Shortest cycle cover (#94).** Even subgraphs over 4 layers (15 non-empty labels, vertex rule `a ^ b ^ c == 0`), `edge_cost(label) = popcount(label)`. Produces a verified cover of Petersen with total length `>= 21 = (7/5) * 15`. Because the number of layers is fixed, minimizing cost in such a system yields only an **upper bound** on the shortest cycle cover length.

## 6. Reductions

`src/cat/multipole_reduce.rs` looks for reducible configurations. A piece `C` is reducible if every way the rest `D` of a graph can connect the legs of `C` admits a smaller piece `C'` such that:

- `R(C')` is not empty, and lies in `R(C)` or misses the Kempe set `K(C)`, and
- the graph with `C'` in place of `C` has no bridge.

Then a smallest counterexample does not contain `C`. The Kempe set uses every pairing of the `{i, j}`-legs and every set of path swaps, so it does not assume a planar graph. The bridge check runs over every partition of the legs into the components of `D`, and over every way in which one edge could split a component.

```
cargo run --release --example snark_reduce
```

This writes a table and one certificate for each reduction to `research/snark-cluster/reduce`, in about a minute.

`examples/snark_glue.rs` uses the engine to search for snarks that four perfect matchings cannot cover. Results and their scope are in [research/snark-cluster](../research/snark-cluster/README.md).

## 7. All graphs of small carving width

`src/cat/multipole_closure.rs` decides a labelling question for every bridgeless cubic graph up to a carving width at once.

A carving takes a graph apart into two pieces, each of them into two again, and so on down to single vertices. Its width is the largest number of edges that leave a piece. The program goes the other way: it starts with one vertex and joins two pieces in every possible way, as long as at most `w` edges stay open. It keeps only the relation of each piece, up to the order of its open edges.

**Why the list is finite.** There are finitely many relations. A piece can be dropped if another one allows a subset of its labels, because joining pieces keeps this order: if the larger piece leads to a contradiction, the smaller one does as well.

**Why connected pieces are enough.** A 2-connected graph has a carving of smallest width in which both sides of every cut are connected (Seymour and Thomas, *Call routing and the ratcatcher*, Combinatorica 14, 1994). A connected bridgeless cubic graph is 2-connected. The parts of a disconnected graph can be labelled one by one.

**Bridges.** A graph with a bridge has no labelling in these systems, and this must not count as a counterexample. So a piece also records how its own bridges divide its open edges, and a piece can only be dropped for one whose bridges are among its own. A join after which some edge has no open edge on one side is skipped, because that edge is a bridge of every graph that contains the piece.

**Conclusion.** Suppose that the list is complete and no two pieces with the same number of open edges contradict each other. Let `G` be a bridgeless cubic graph with a carving of width at most `w`. By induction, each piece of the carving allows at least the labels of some piece in the list. The last two pieces share a labelling of their common edges, so `G` has a labelling.

| Labelling | Width | Pieces with 2, 3, 4, ... open edges | Answer |
| --- | ---: | --- | --- |
| 3-edge-colouring | 4 | 1, 1, 3 | Always exists |
| 3-edge-colouring | 5 | | Counterexample |
| Four perfect matchings (#57) | 5 | | The Petersen graph is a counterexample |
| Berge-Fulkerson (#98) | 5 | 1, 1, 5, 20 | Always exists |
| Fan-Raspaud (#99) | 5 | 1, 1, 5, 20 | Always exists |
| 5-cycle double cover | 6 | 1, 1, 3, 6, 31 | Always exists |

A separate program, with its own tables, gave the same lists. The first five rows take less than a second, and the last one about 40 s.

```
cargo run --release -- --closure berge_fulkerson 5
cargo test --release --lib closure -- --include-ignored
```

For the 5-cycle double cover, the result may also follow from the known lower bounds on the girth of a smallest counterexample. This was not checked.

### Cycle lengths instead of labels

`src/cat/cycle_closure.rs` answers another question in the same way: is there a graph with given degrees, without cycles of chosen lengths, and with carving width at most `w`? It is not limited to cubic graphs.

```
cargo run --release -- --closure no_cycles=4+8 5 cubic
cargo run --release -- --closure no_cycles=4+8+16+32 5 min_degree=3
```

| Argument | Meaning |
| --- | --- |
| `no_cycles=<k>+<k>+...` | Forbidden lengths of cycles, each from 3 to 62. |
| `<width>` | Largest carving width, from 1 to 7. |
| `regular=<d>`, `cubic` | All degrees are `d`, or 3. |
| `min_degree=<d>`, `max_degree=<d>` | Limits on the degrees. Without `max_degree`, there is none. |
| `memory=<megabytes>` | Limit on memory. The default is 1024. |
| `<joins>` | Limit on the pairs of pieces that are looked at. There is none by default, so a hard question can take hours. |

There are three possible answers.

- **Found.** A graph with the fewest vertices, as graph6. The ordinary checks of the engine confirm its degrees and cycle lengths.
- **None, of any size.**
- **Undecided.** A limit was reached. The answer says how many vertices such a graph must have at least.

A piece is described by the lengths of the paths between its open edges. For each way to pair up some of the open edges, the *signature* has the possible total lengths of disjoint paths that join these pairs. A piece can be dropped if another one with at most as many vertices has fewer lengths everywhere. The comment at the top of the file proves that connected pieces are enough, when the list is complete, and that a smallest graph is found.

Pieces are compared 64 at a time: for each pair of open edges and each length, one bit per piece says whether it has a path of that length. This is what makes the search fast.

| Degrees | Forbidden | Width | Answer | Largest piece kept | Time |
| --- | --- | ---: | --- | ---: | ---: |
| all 3 | 4 | 5 | 10 vertices | – | below 0.1 s |
| all 3 | 4, 8 | 5 | 24 vertices | – | below 0.1 s |
| all 3 | 4, 8, 16 | 5 | 78 vertices | – | 6 s |
| at least 3 | 4, 8, 16 | 5 | 72 vertices | – | 110 s |
| at least 3 | 4, 8, 16, 32 | 4 | None, of any size | 30 | below 0.1 s |
| all 3 | 4, 8, 16, 32 | 5 | None, of any size | 45 | 0.2 s |
| at least 3 | 4, 8, 16, 32 | 5 | None, of any size | 45 | 3 s |
| all 3 | 4, 8, 16, 32 | 6 | None, of any size | 90 | 47 s |
| at least 3 | 4, 8, 16, 32 | 6 | Undecided with 100 MB; at least 31 vertices | – | 121 s |

`tests/cycle_closure.rs` compares the answers with a brute-force search over all graphs with up to 7 vertices.

**What this says about the Erdős–Gyárfás conjecture.** The conjecture says that every graph with minimum degree at least 3 has a cycle whose length is a power of 2.

- Every graph with minimum degree at least 3 and carving width at most 5 has a cycle of length 4, 8, 16 or 32. So has every cubic graph with carving width at most 6. These graphs can have any number of vertices.
- Among graphs with carving width at most 5, the smallest cubic graph without cycles of length 4, 8 and 16 has 78 vertices, and the smallest graph with minimum degree at least 3 without them has 72. These are the sizes of the smallest known graphs of any width. A smaller one would have a larger width.

A second program, written separately, gives the same answers. It also allows pieces that are not connected, so it does not need the theorem of Seymour and Thomas. Neither proof is refereed or formalised. Shortly before, similar results appeared for treewidth, in two preprints that we have not checked: treewidth at most 5 ([Devine, 19 December 2026](https://zenodo.org/records/25435344)), and at most 7 with at most two triangles ([Prizmic, 24 December 2026](https://zenodo.org/records/25586780)). Neither statement contains the first item, because some graphs with carving width 5 have treewidth 6 and more than two triangles. No earlier statement about carving width was found.

## 8. Lean proofs

- `lean/Findagraph/Multipole.lean`: label and triple counts, the parity lemma, empty 1-poles, soundness and completeness of a single join and a single self-glue, the containment theorem, the Kempe theorem, the containments for the digon, triangle and 4-cycle, and that the Petersen graph has no cover by four perfect matchings.
- `lean/mathlib/Impossible/PerfectMatchingCovers.lean`: how the three conjectures relate, and `smallest_fanRaspaud_counterexample_girth_ge_5`: a smallest bridgeless cubic multigraph without a Fan-Raspaud triple has no cycle shorter than 5.
- `lean/mathlib/Impossible/BergeFulkerson.lean`: `smallest_bergeFulkerson_counterexample_petersen_free`: a smallest bridgeless cubic multigraph without a Berge-Fulkerson cover does not contain the Petersen graph minus 3 disjoint edges. The proof replaces the piece by a 5-cycle with one more vertex. `KempeSwap.lean` proves the exchange of two matchings along a path, and `BergeFulkersonCheck.lean` proves that a checker for tables of such exchanges is correct. The kernel runs it on the four tables in `BergeFulkersonTables.lean`, which `research/snark-cluster/reduce/make_lean_tables.py` writes.

## 9. Limits

- The containment and Kempe theorems in `Multipole.lean` state that two pieces glued along all their legs have compatible relations. No general theorem yet links this to the glued graph itself for more than one join or self-glue at a time; `BergeFulkerson.lean` does it for the pieces it uses. The relations that the Rust engine computes are not proved in Lean, except for the small pieces named in the first line of section 8.
- Only closed graphs use the contraction in section 3.3. A large open piece with a frontier wider than 6 uses the slower vertex-by-vertex method.
- `witness_with_limit` keeps its states unpacked, and was not tried on `W34` under #98.
