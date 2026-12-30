# Open problems

<!-- Written from open-problems.toml by `cargo run --release -p findagraph-site -- lists`. Do not edit it by hand. -->

Every numbered problem here could be settled, or its known bound improved, by one finite graph or by a proof that no such graph exists. “Graph” includes directed, coloured, weighted and geometric graphs, and hypergraphs. “Reported” marks a result that is recent and not yet refereed. Checked 29 December 2026.

- [Physics and quantum information](#physics-and-quantum-information) (1–2)
- [Chemistry](#chemistry) (3)
- [Coding, information and cryptography](#coding-information-and-cryptography) (4–6)
- [Networks and computing](#networks-and-computing) (7–11)
- [Scheduling and experiment design](#scheduling-and-experiment-design) (12–19)
- [Social choice](#social-choice) (20)
- [Games and puzzles](#games-and-puzzles) (21–25)
- [Geometry](#geometry) (26–31)
- [Number theory and set systems](#number-theory-and-set-systems) (32–39)
- [Existence of highly symmetric graphs](#existence-of-highly-symmetric-graphs) (40–50)
- [Smallest graph with a given property](#smallest-graph-with-a-given-property) (51–57)
- [Ramsey theory](#ramsey-theory) (58–65)
- [Extremal graph theory](#extremal-graph-theory) (66–73)
- [Colouring](#colouring) (74–85)
- [Paths and cycles](#paths-and-cycles) (86–94)
- [Flows and matchings](#flows-and-matchings) (95–99)
- [Trees, labellings and reconstruction](#trees-labellings-and-reconstruction) (100–105)
- [Directed graphs](#directed-graphs) (106–110)
- [Drawings, surfaces and minors](#drawings-surfaces-and-minors) (111–114)
- [Products and algebraic invariants](#products-and-algebraic-invariants) (115–117)
- [Solved or claimed before they got a number](#solved-or-claimed-before-they-got-a-number)

## Physics and quantum information

### 1. Smallest Kochen–Specker set in three dimensions

- **Question:** What is the smallest set of measurement directions in 3D that proves quantum outcomes cannot be fixed in advance?
- **To settle it, find:** an orthogonality graph on 25–30 rays in 3D with no valid 0/1 assignment, or a proof that 31 is the minimum.
- **Known so far:** At least 25 rays are needed; 31 are enough.
- **Source:** [MathWorld](https://mathworld.wolfram.com/Kochen-SpeckerTheorem.html)

### 2. The [[24,0,10]] quantum code

- **Question:** Can 24 qubits be put in a stabilizer state in which every error on fewer than 10 qubits is detectable?
- **To settle it, find:** a 24-vertex graph whose graph state has distance 9 or 10, or a proof that none exists.
- **Known so far:** The best known distance is 8; the upper bound is 10.
- **Source:** [codetables.de](http://www.codetables.de/QECC.php?q=4&n=24&k=0)

## Chemistry

### 3. Šoltés’s problem

- **Question:** The Wiener index (sum of all distances) is used to predict properties of molecules. Which graphs keep the same Wiener index whichever vertex is removed?
- **To settle it, find:** a second graph with this property.
- **Known so far:** The 11-vertex cycle is the only known example.
- **Source:** [MathWorld](https://mathworld.wolfram.com/SoltesProblem.html)

## Coding, information and cryptography

### 4. Shannon capacity of the 7-cycle

- **Question:** How much can be sent without error over a channel with seven symbols, where neighbouring symbols can be confused?
- **To settle it, find:** larger independent sets in strong powers of C₇. The first unknown case is the fifth power.
- **Known so far:** The largest independent set in the fifth power has between 367 and 401 vertices.
- **Source:** [MathWorld](https://mathworld.wolfram.com/ShannonCapacity.html), [arXiv 1808.07438](https://arxiv.org/abs/1808.07438), [arXiv 2607.29681](https://arxiv.org/abs/2607.29681)

### 5. Snake in the box, dimension 9

- **Question:** What is the longest path in the 9-dimensional hypercube that never touches itself? Such paths give error-detecting codes.
- **To settle it, find:** an induced path with 192 or more edges in Q₉.
- **Known so far:** The record is 191 edges. The maximum is known only up to dimension 8.
- **Source:** [MathWorld](https://mathworld.wolfram.com/Snake.html), [arXiv 2607.15270](https://arxiv.org/abs/2607.15270)

### 6. Extremal self-dual code of length 72

- **Question:** Is there a binary self-dual [72,36,16] code?
- **To settle it, find:** a bipartite graph on 36 + 36 vertices that generates the code, or a proof that none exists.
- **Known so far:** Any symmetry group must be very small. The latest source found is from 2013.
- **Source:** [arXiv 1303.4899](https://arxiv.org/abs/1303.4899)

## Networks and computing

### 7. Degree–diameter problem, degree 4 and diameter 3

- **Question:** How many computers can be networked with at most 4 links each and at most 3 hops between any two?
- **To settle it, find:** a graph on 42 or more vertices with these limits.
- **Known so far:** The largest known has 41 vertices. Most other table entries are also open.
- **Source:** [Wikipedia](https://en.wikipedia.org/wiki/Table_of_the_largest_known_graphs_of_a_given_diameter_and_maximal_degree)

### 8. Szymanski’s conjecture

- **Question:** In a hypercube network with two-way links, can every permutation of messages be routed along paths that share no directed link?
- **To settle it, find:** a permutation of the 5-dimensional hypercube that cannot be routed.
- **Known so far:** True up to dimension 4.
- **Source:** [Wikipedia](https://en.wikipedia.org/wiki/Szymanski%27s_conjecture)

### 9. Černý’s conjecture

- **Question:** If some sequence of commands always brings an n-state machine to the same state, is there one of length at most (n − 1)²?
- **To settle it, find:** an arc-coloured digraph (automaton) whose shortest reset word is longer.
- **Known so far:** Only cubic upper bounds are known in general.
- **Source:** [MathWorld](https://mathworld.wolfram.com/CernyConjecture.html)

### 10. Woodall’s conjecture

- **Question:** In a directed graph, does the smallest directed cut have as many arcs as the largest collection of disjoint arc sets that each hit every directed cut?
- **To settle it, find:** a digraph where the two numbers differ. The first open case is a smallest cut of size 3.
- **Known so far:** True for cuts of size 2.
- **Source:** [MathWorld](https://mathworld.wolfram.com/Dijoin.html), [Wikipedia](https://en.wikipedia.org/wiki/Dijoin)

### 11. Burning number conjecture

- **Question:** If one new fire (or rumour) starts each round and spreads one step per round, can every connected n-vertex network be covered in ⌈√n⌉ rounds?
- **To settle it, find:** a connected graph that needs more rounds.
- **Known so far:** Reported true for n above (10⁸⁷ − 1)²; open below that.
- **Source:** [MathWorld](https://mathworld.wolfram.com/BurningNumberConjecture.html)

## Scheduling and experiment design

### 12. Perfect round-robin for 66 teams

- **Question:** Can a round-robin tournament be scheduled so that any two rounds together form one single cycle through all teams (Kotzig’s conjecture)?
- **To settle it, find:** a perfect 1-factorisation of K₆₆.
- **Known so far:** 66 is the smallest open even size. An explicit schedule for 64 teams was reported in December 2026, and its construction checks by computer. K₅₆ was solved in 2019.
- **Source:** [Hexagon 2612.05220](https://hexagonmath.org/2612.05220), [arXiv 2607.09459](https://arxiv.org/abs/2607.09459), [arXiv 1810.08734](https://arxiv.org/abs/1810.08734)

### 13. Social golfer problem

- **Question:** For how many weeks can golfers play in groups of fixed size without any two meeting twice?
- **To settle it, find:** longer schedules, or proofs that known ones are optimal: edge-disjoint clique factors in Kₙ.
- **Known so far:** Best-known schedules up to 150 players were tabulated in 2026; the general problem is open.
- **Source:** [MathWorld](https://mathworld.wolfram.com/SocialGolferProblem.html)

### 14. Oberwolfach problem

- **Question:** With round tables of given sizes, can n guests (n odd) be seated on successive evenings so that everyone sits next to everyone else exactly once?
- **To settle it, find:** a list of table sizes with more than 60 guests that has no solution.
- **Known so far:** Solved up to 60 guests (a few small exceptions) and for all sufficiently large numbers.
- **Source:** [Wikipedia](https://en.wikipedia.org/wiki/Oberwolfach_problem)

### 15. Three orthogonal Latin squares of order 10

- **Question:** Are there three 10 × 10 Latin squares, each pair orthogonal?
- **To settle it, find:** a decomposition of the complete 5-partite graph with parts of size 10 into 100 copies of K₅.
- **Known so far:** Pairs exist; seven squares are impossible.
- **Source:** [arXiv 2503.10504](https://arxiv.org/abs/2503.10504)

### 16. Transversals in Latin squares of odd order

- **Question:** Does every Latin square of odd order contain n cells with no repeated row, column or symbol?
- **To settle it, find:** an odd-order Latin square without one: a proper n-colouring of Kₙ,ₙ with no rainbow perfect matching.
- **Known so far:** A partial transversal of n − 1 cells is known to exist for all large n.
- **Source:** [Wikipedia](https://en.wikipedia.org/wiki/Problems_in_Latin_squares), [arXiv 2310.19779](https://arxiv.org/abs/2310.19779)

### 17. Projective plane of order 12

- **Question:** Is there a finite projective plane whose order is not a prime power?
- **To settle it, find:** a bipartite incidence graph on 157 + 157 vertices, 13-regular, with girth 6.
- **Known so far:** Orders 6 and 10 are impossible. 12 is the first open order.
- **Source:** [MathWorld](https://mathworld.wolfram.com/ProjectivePlane.html), [Erdős Problem 723](https://www.erdosproblems.com/723)

### 18. Steiner systems S(2,6,51) and S(2,6,61)

- **Question:** Can 51 (or 61) points be grouped into blocks of 6 so that every pair of points is in exactly one block?
- **To settle it, find:** a decomposition of K₅₁ or K₆₁ into copies of K₆.
- **Known so far:** Existence is marked unknown for both.
- **Source:** [Brouwer, SRG tables](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html), [Brouwer, v = 101–150](https://aeb.win.tue.nl/graphs/srg/srgtab101-150.html)

### 19. Ryser design conjecture

- **Question:** If n sets on n points pairwise meet in the same number of points but have different sizes, must the family come from a symmetric design in the one known way?
- **To settle it, find:** a bipartite incidence graph of a design not of that type.
- **Known so far:** Open.
- **Source:** [MathWorld](https://mathworld.wolfram.com/RyserDesign.html)

## Social choice

### 20. Smallest counterexample to Schwartz’s conjecture

- **Question:** The tournament equilibrium set is a rule for picking winners from pairwise majority votes. How few candidates are needed for it to break down?
- **To settle it, find:** a tournament on 15–23 vertices with two disjoint retentive sets.
- **Known so far:** No counterexample has 14 or fewer candidates; one with 24 is known. The latest source found is from 2016.
- **Source:** [arXiv 1302.5592](https://arxiv.org/abs/1302.5592), [arXiv 1611.03991](https://arxiv.org/abs/1611.03991)

## Games and puzzles

### 21. No three in line

- **Question:** Can 2n points be placed on an n × n grid with no three on a line?
- **To settle it, find:** a placement of 150 points on the 75 × 75 grid.
- **Known so far:** Solved for every n up to 80 except 75, 77 and 79.
- **Source:** [MathWorld](https://mathworld.wolfram.com/No-Three-in-a-LineProblem.html)

### 22. Peaceable queens

- **Question:** How many white and how many black queens (equal numbers) fit on an n × n board with no attacks between colours?
- **To settle it, find:** the exact value for n = 21 and beyond.
- **Known so far:** Values are reported up to n = 20, where the answer is 58 of each.
- **Source:** [MathWorld](https://mathworld.wolfram.com/PeaceableQueensProblem.html)

### 23. Shortest superpermutation

- **Question:** What is the shortest string that contains every ordering of n symbols?
- **To settle it, find:** a string shorter than 872 for n = 6: a short tour of a weighted digraph on the 720 permutations.
- **Known so far:** Known for n ≤ 5. The best for n = 7 is 5905.
- **Source:** [OEIS A180632](https://oeis.org/A180632), [Wikipedia](https://en.wikipedia.org/wiki/Superpermutation)

### 24. Does an extra colour ever hurt?

- **Question:** Two players take turns colouring a graph; Alice wants it finished, Bob wants to block it. If Alice wins with k colours, does she win with k + 1?
- **To settle it, find:** a graph on which Alice wins with k colours but loses with k + 1.
- **Known so far:** Open since 1999.
- **Source:** [arXiv 2308.03528](https://arxiv.org/abs/2308.03528), [Wikipedia](https://en.wikipedia.org/wiki/Graph_coloring_game)

### 25. Graph grabbing game

- **Question:** Two players alternately take weighted vertices, never disconnecting what remains. On a connected bipartite graph with an even number of vertices, can the first player always get at least half?
- **To settle it, find:** a weighted bipartite graph where the first player cannot.
- **Known so far:** Open in general; proved for special classes.
- **Source:** [MathWorld](https://mathworld.wolfram.com/GraphGrabbingGame.html)

## Geometry

### 26. A plane graph that needs six colours

- **Question:** The plane is reported to need at least 6 colours if points at distance 1 must differ. What is a specific finite graph showing it?
- **To settle it, find:** an explicit unit-distance graph with chromatic number 6.
- **Known so far:** A 2026 proof says one exists but gives no example.
- **Source:** [MathWorld](https://mathworld.wolfram.com/Hadwiger-NelsonProblem.html)

### 27. Smallest 5-chromatic unit-distance graph

- **Question:** How small can a unit-distance graph in the plane be if it needs 5 colours?
- **To settle it, find:** one with fewer than 439 vertices.
- **Known so far:** Reported record of 439 vertices (December 2026, unrefereed claim; previously 440).
- **Source:** [MathWorld](https://mathworld.wolfram.com/Hadwiger-NelsonProblem.html), [Hexagon 2612.09079v1](https://hexagonmath.org/2612.09079v1)

### 28. Small 4-regular matchstick graphs

- **Question:** Can matches be laid flat without crossing, four meeting at every end, using fewer than 52 junctions?
- **To settle it, find:** a 4-regular planar unit-distance graph on fewer than 52 vertices.
- **Known so far:** The Harborth graph has 52.
- **Source:** [Wikipedia](https://en.wikipedia.org/wiki/Matchstick_graph), [MathWorld](https://mathworld.wolfram.com/HarborthGraph.html)

### 29. Conway’s thrackle conjecture

- **Question:** If a graph is drawn so that every two edges meet exactly once, can it have more edges than vertices?
- **To settle it, find:** such a drawing with more edges than vertices.
- **Known so far:** Impossible with at most 16 vertices.
- **Source:** [MathWorld](https://mathworld.wolfram.com/ConwayThrackleConjecture.html), [arXiv 2612.01414](https://arxiv.org/abs/2612.01414)

### 30. Universal point sets

- **Question:** Is there a set of 12 points on which every 12-vertex planar graph can be drawn with straight edges?
- **To settle it, find:** such a set for n = 12, 13 or 14, or a proof that none exists.
- **Known so far:** They exist up to n = 10, do not exist for n = 11 (JGAA 2020), and do not exist from 15 on.
- **Source:** [Wikipedia](https://en.wikipedia.org/wiki/Universal_point_set), [arXiv 1811.06482](https://arxiv.org/abs/1811.06482)

### 31. Equiangular lines in 42 dimensions

- **Question:** How many lines through a point in 42-dimensional space can all meet at the same angle?
- **To settle it, find:** 277 or more such lines, equivalently a graph with the right smallest eigenvalue.
- **Known so far:** Between 276 and 288.
- **Source:** [MathWorld](https://mathworld.wolfram.com/EquiangularLines.html)

## Number theory and set systems

### 32. Schur number S(6)

- **Question:** How far can 1, 2, 3, … be split into six classes with no x + y = z inside a class?
- **To settle it, find:** a valid 6-colouring of 1 … 538.
- **Known so far:** S(5) = 160 and S(6) ≥ 537.
- **Source:** [MathWorld](https://mathworld.wolfram.com/SchurNumber.html)

### 33. Van der Waerden numbers

- **Question:** How far can 1, 2, 3, … be 2-coloured with no 7 equally spaced numbers of one colour?
- **To settle it, find:** longer colourings, or the exact value of W(2,7).
- **Known so far:** W(2,6) = 1132 is the last known 2-colour value; W(2,7) ≥ 3704.
- **Source:** [Wikipedia](https://en.wikipedia.org/wiki/Van_der_Waerden_number)

### 34. Sets without property B

- **Question:** How few 5-element sets can be chosen so that every 2-colouring of the points leaves some set in one colour?
- **To settle it, find:** a 5-uniform hypergraph with fewer than 51 edges that is not 2-colourable.
- **Known so far:** The answer is between 32 and 51.
- **Source:** [Wikipedia](https://en.wikipedia.org/wiki/Property_B)

### 35. Small sunflower number

- **Question:** How many 4-element sets can be chosen with no three forming a sunflower (all pairwise intersections equal)?
- **To settle it, find:** 55 or more such sets.
- **Known so far:** Between 54 and 68.
- **Source:** [MathWorld](https://mathworld.wolfram.com/Sunflower.html)

### 36. Union-closed sets conjecture

- **Question:** If a family of sets contains the union of any two members, is some element in at least half of the sets?
- **To settle it, find:** a finite family where no element is.
- **Known so far:** The best general guarantee is about 38%. Proof claims posted on arXiv in 2017 and 2024 remain unvetted, and MathWorld still treats it as open.
- **Source:** [MathWorld](https://mathworld.wolfram.com/Union-ClosedSetsConjecture.html), [arXiv 1711.02665](https://arxiv.org/abs/1711.02665), [arXiv 2405.03731](https://arxiv.org/abs/2405.03731)

### 37. Colouring the middle layer

- **Question:** Is there a k > 2 for which the k-subsets of {1,…,2k} can be coloured with k + 1 colours so that every (k + 1)-subset contains all k + 1 colours?
- **To settle it, find:** such a colouring, that is, a (k + 1)-colouring of the Johnson graph J(2k,k).
- **Known so far:** An unrefereed claim rules out every k except those where k + 1 is prime.
- **Source:** [Erdős Problem 835](https://www.erdosproblems.com/835)

### 38. Sequencing subsets of abelian groups

- **Question:** Can the elements of any set of nonzero elements of a finite abelian group be ordered so that all partial sums differ?
- **To settle it, find:** a set with no such ordering.
- **Known so far:** Proved for all sufficiently large sets; some small sizes are open.
- **Source:** [MathWorld](https://mathworld.wolfram.com/Alspach-LiversidgeConjecture.html)

### 39. The 1/3–2/3 conjecture

- **Question:** When sorting from partial information, is there always a comparison whose outcome has probability between 1/3 and 2/3?
- **To settle it, find:** a partial order, not a chain, with no such pair.
- **Known so far:** True for all orders on up to 14 elements.
- **Source:** [Wikipedia](https://en.wikipedia.org/wiki/1/3%E2%80%932/3_conjecture), [arXiv 2607.23926](https://arxiv.org/abs/2607.23926)

## Existence of highly symmetric graphs

### 40. Conway’s 99-graph

- **Question:** Is there a graph on 99 vertices where every edge is in exactly one triangle and every non-adjacent pair is in exactly one 4-cycle?
- **To settle it, find:** a strongly regular graph (99,14,1,2), or a proof that none exists.
- **Known so far:** Open; Conway offered $1,000.
- **Source:** [Brouwer, SRG tables](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html), [arXiv 2608.11211](https://arxiv.org/abs/2608.11211)

### 41. The missing Moore graph

- **Question:** Is there a graph with 3250 vertices, degree 57, diameter 2 and girth 5?
- **To settle it, find:** the graph, or a proof that none exists.
- **Known so far:** Any example has a symmetry group of odd order. A 2020 nonexistence proof was found to be wrong.
- **Source:** [MathWorld](https://mathworld.wolfram.com/MooreGraph.html), [arXiv 2606.29183](https://arxiv.org/abs/2606.29183)

### 42. An eighth triangle-free strongly regular graph

- **Question:** Are there more than the seven known (non-trivial) triangle-free strongly regular graphs?
- **To settle it, find:** an example. The smallest open parameters are (162,21,0,3).
- **Known so far:** Seven are known, the largest on 100 vertices.
- **Source:** [MathWorld](https://mathworld.wolfram.com/StronglyRegularGraph.html), [Brouwer, v = 151–200](https://aeb.win.tue.nl/graphs/srg/srgtab151-200.html)

### 43. Other small strongly regular graphs

- **Question:** Which feasible parameter sets are realised?
- **To settle it, find:** a graph for any of (88,27,6,9), (100,33,8,12), (111,30,5,9), (115,18,1,3), (121,36,7,12), (121,48,17,20), (133,24,5,4), (133,44,15,14), (136,30,8,6), (145,72,35,36), (148,63,22,30).
- **Known so far:** These are marked unknown in Brouwer’s tables, together with their complements.
- **Source:** [Brouwer, SRG tables](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html), [Brouwer, v = 101–150](https://aeb.win.tue.nl/graphs/srg/srgtab101-150.html)

### 44. Generalised quadrangles GQ(4,11) and GQ(4,12)

- **Question:** Do these point–line geometries exist?
- **To settle it, find:** a strongly regular graph (225,48,3,12) or (245,52,3,13) whose edges split into 5-cliques.
- **Known so far:** Both parameter sets are marked unknown.
- **Source:** [Brouwer, v = 201–250](https://aeb.win.tue.nl/graphs/srg/srgtab201-250.html)

### 45. Hadamard matrix of order 3628

- **Question:** Does a square ±1 matrix with orthogonal rows exist for every order divisible by 4?
- **To settle it, find:** the matrix of order 3628, equivalent to a Hadamard graph on 14,512 vertices.
- **Known so far:** Every order below 3628 is done. An explicit matrix of order 3452 was posted in December 2026, and its rows check as orthogonal by computer. The math74.com table lists 49 open orders up to 10,000, still counting 3452; the arXiv survey, which predates that matrix, lists 61.
- **Source:** [Table of unknown orders](https://math74.com/Hadamard/unknown.html), [silverdavi/hadamard-3452](https://github.com/silverdavi/hadamard-3452), [arXiv 2610.27175](https://arxiv.org/abs/2610.27175)

### 46. Weighing matrices of order 4m

- **Question:** Is there a 4m × 4m matrix with entries 0, ±1, orthogonal rows and exactly w nonzeros per row, for every w up to 4m?
- **To settle it, find:** a pair (m, w) for which none exists.
- **Known so far:** Open. The case w = 4m is the Hadamard conjecture.
- **Source:** [MathWorld](https://mathworld.wolfram.com/WeighingMatrix.html)

### 47. K₅₀ from seven Hoffman–Singleton graphs

- **Question:** Can the edges of K₅₀ be split into seven copies of the Hoffman–Singleton graph?
- **To settle it, find:** the decomposition, or a proof that none exists.
- **Known so far:** Six disjoint copies fit. A full decomposition would have no colour-preserving symmetry.
- **Source:** [MathWorld](https://mathworld.wolfram.com/IsomorphicFactorization.html)

### 48. Smallest vertex-transitive graph without a semiregular symmetry

- **Question:** The polycirculant conjecture was disproved in 2026. How small can a counterexample be, and what is its smallest degree?
- **To settle it, find:** one with fewer than 16,464 vertices.
- **Known so far:** The first examples have 16,464 vertices. Cubic graphs cannot be counterexamples.
- **Source:** [arXiv 2607.23423](https://arxiv.org/abs/2607.23423)

### 49. Regular graceful graphs

- **Question:** Is there an 18-regular graph with 243 edges that can be gracefully labelled?
- **To settle it, find:** such a graph and labelling, or a proof that none exists.
- **Known so far:** Open. The 16-regular case with 200 edges was settled in October 2026 by Shido Tamaki, and 16-regular with 192 edges was ruled out in 2026.
- **Source:** [MathWorld](https://mathworld.wolfram.com/GracefulGraph.html), [OEIS A308722](https://oeis.org/A308722)

### 50. Uniquely pancyclic graphs

- **Question:** Which graphs have exactly one cycle of each length from 3 to n?
- **To settle it, find:** an eighth example.
- **Known so far:** Seven are known and conjectured to be all.
- **Source:** [MathWorld](https://mathworld.wolfram.com/UniquelyPancyclicGraph.html)

## Smallest graph with a given property

### 51. Cages

- **Question:** What is the smallest d-regular graph with shortest cycle length g?
- **To settle it, find:** smaller examples or better lower bounds for any pair (d,g) listed here.
- **Known so far:** (3,13): 202–272. (3,14): 262–372. (3,15): 388–620. (4,9): 165–270. (5,7): 110–152. (9,5): 86–96. (10,5): 103–124.
- **Source:** [MathWorld](https://mathworld.wolfram.com/CageGraph.html)

### 52. Smallest triangle-free graph needing six colours

- **Question:** How few vertices can a triangle-free graph with chromatic number 6 have?
- **To settle it, find:** one with 32–39 vertices.
- **Known so far:** Between 32 and 40.
- **Results of this project:** [T7](https://squishytiramisu.github.io/findagraph/results/t7/)
- **Source:** [arXiv 1707.07581](https://arxiv.org/abs/1707.07581)

### 53. Smallest planar hypohamiltonian graph

- **Question:** How small can a planar graph be that has no Hamiltonian cycle but gains one whenever any vertex is deleted?
- **To settle it, find:** one with 23–33 vertices; in the cubic case, 54–69.
- **Known so far:** General: 23–34. Cubic: 54–70.
- **Source:** [arXiv 2403.18384](https://arxiv.org/abs/2403.18384), [arXiv 2610.21210](https://arxiv.org/abs/2610.21210)

### 54. Smallest 4-regular polyhedron with no Hamiltonian cycle

- **Question:** Is 39 the smallest number of vertices?
- **To settle it, find:** a 3-connected planar 4-regular graph on fewer than 39 vertices with no Hamiltonian cycle.
- **Known so far:** 39 is conjectured to be smallest.
- **Source:** [MathWorld](https://mathworld.wolfram.com/QuarticNonhamiltonianGraph.html)

### 55. Smallest cubic polyhedron with no Hamiltonian path

- **Question:** How few vertices can it have?
- **To settle it, find:** one with 54–87 vertices.
- **Known so far:** Between 54 and 88.
- **Source:** [MathWorld](https://mathworld.wolfram.com/CubicNonhamiltonianGraph.html)

### 56. Smallest cubic graph with crossing number 12

- **Question:** How few vertices does a cubic graph need to have crossing number 12?
- **To settle it, find:** the exact value.
- **Known so far:** Known up to crossing number 11, where the answer is 28.
- **Source:** [OEIS A110507](https://oeis.org/A110507)

### 57. Snarks hard to cover with perfect matchings

- **Question:** Is there a non-trivial snark on 40 vertices whose edges cannot be covered by four perfect matchings?
- **To settle it, find:** such a snark, or an exhaustive search showing there is none.
- **Known so far:** Searches by others are reported to settle all orders up to 38: only the Petersen graph and one graph on 34 vertices cannot be covered. Order 40 is open. Our own partial search at order 40 found none, which proves nothing.
- **Results of this project:** [T11](https://squishytiramisu.github.io/findagraph/results/t11/), [T12](https://squishytiramisu.github.io/findagraph/results/t12/), [T14](https://squishytiramisu.github.io/findagraph/results/t14/)
- **Source:** [arXiv 2605.09475](https://arxiv.org/abs/2605.09475), [MathWorld](https://mathworld.wolfram.com/HalinSnark.html)

## Ramsey theory

### 58. R(5,5)

- **Question:** In what size of group must there be 5 people who all know each other or 5 who are all strangers?
- **To settle it, find:** a 2-colouring of K₄₃ with no single-coloured K₅.
- **Known so far:** Between 43 and 46.
- **Results of this project:** [T7](https://squishytiramisu.github.io/findagraph/results/t7/)
- **Source:** [MathWorld](https://mathworld.wolfram.com/RamseyNumber.html), [arXiv 2409.15709](https://arxiv.org/abs/2409.15709)

### 59. R(4,6)

- **Question:** What is the smallest n such that every graph on n vertices has a 4-clique or 6 independent vertices?
- **To settle it, find:** a graph on 36 or more vertices with neither.
- **Known so far:** Between 36 and 40.
- **Results of this project:** [T7](https://squishytiramisu.github.io/findagraph/results/t7/)
- **Source:** [MathWorld](https://mathworld.wolfram.com/RamseyNumber.html)

### 60. R(3,10)

- **Question:** What is the smallest n such that every graph on n vertices has a triangle or 10 independent vertices?
- **To settle it, find:** a triangle-free graph on 40 vertices with no 10 independent vertices.
- **Known so far:** Either 40 or 41.
- **Results of this project:** [T7](https://squishytiramisu.github.io/findagraph/results/t7/)
- **Source:** [OEIS A000791](https://oeis.org/A000791), [arXiv 2401.00392](https://arxiv.org/abs/2401.00392)

### 61. R(3,3,3,3)

- **Question:** How large can a complete graph be if its edges are 4-coloured with no single-coloured triangle?
- **To settle it, find:** such a colouring of K₅₁.
- **Known so far:** Between 51 and 62. An upper bound of 60 is reported.
- **Source:** [arXiv 2610.36648](https://arxiv.org/abs/2610.36648), [Wikipedia](https://en.wikipedia.org/wiki/Ramsey%27s_theorem)

### 62. R(4,5;3)

- **Question:** The same question for triples: how many points force 4 points with all triples red or 5 with all triples blue?
- **To settle it, find:** a colouring of the triples of 38 or more points avoiding both.
- **Known so far:** At least 38. R(4,4;3) = 13 is the only non-trivial hypergraph value known.
- **Source:** [MathWorld](https://mathworld.wolfram.com/RamseyNumber.html)

### 63. Folkman number Fₑ(3,3;4)

- **Question:** What is the smallest graph with no K₄ in which every 2-colouring of the edges has a single-coloured triangle?
- **To settle it, find:** one with fewer than 786 vertices.
- **Known so far:** Between 21 and 786.
- **Source:** [arXiv 1904.01937](https://arxiv.org/abs/1904.01937), [Lange–Radziszowski–Xu](https://www.cs.rit.edu/~spr/PUBL/fe334mc12.pdf)

### 64. Directed Ramsey numbers

- **Question:** How many vertices force a digraph to have n independent vertices or a transitive tournament on m vertices?
- **To settle it, find:** exact values of k(n,m) and digraphs that avoid both.
- **Known so far:** Not determined in general.
- **Source:** [Erdős Problem 112](https://www.erdosproblems.com/112)

### 65. Which graph has the largest Ramsey number?

- **Question:** Among graphs with m edges and no isolated vertices, is the Ramsey number largest for the most clique-like one?
- **To settle it, find:** a graph with m edges and a larger Ramsey number.
- **Known so far:** Open.
- **Source:** [Erdős Problem 545](https://www.erdosproblems.com/545)

## Extremal graph theory

### 66. Most edges without a 4-cycle, 41 vertices

- **Question:** What is the maximum number of edges in a graph on 41 vertices with no 4-cycle?
- **To settle it, find:** one with 133 edges, or a proof that 132 is the maximum.
- **Known so far:** Exact values are known up to 40 vertices.
- **Source:** [OEIS A006855](https://oeis.org/A006855)

### 67. Most edges with girth 5, 54 vertices

- **Question:** What is the maximum number of edges on 54 vertices with no triangle or 4-cycle?
- **To settle it, find:** one with 186 or more edges.
- **Known so far:** Exact values are known up to 53 vertices; for 54 the best is 185.
- **Source:** [OEIS A006856](https://oeis.org/A006856)

### 68. Turán’s tetrahedron problem

- **Question:** How many triples can be chosen from n points with no 4 points having all four triples?
- **To settle it, find:** a 3-uniform hypergraph larger than Turán’s construction.
- **Known so far:** Open since 1941; $500 prize.
- **Source:** [Erdős Problem 500](https://www.erdosproblems.com/500), [MathWorld](https://mathworld.wolfram.com/TuransTetrahedronProblem.html)

### 69. Making triangle-free graphs bipartite

- **Question:** Can every triangle-free graph on 5n vertices be made bipartite by deleting at most n² edges?
- **To settle it, find:** a triangle-free graph that needs more.
- **Known so far:** Deleting 1.064n² edges is always enough. A 2026 claim for 5 ≤ n ≤ 40 was withdrawn.
- **Source:** [Erdős Problem 23](https://www.erdosproblems.com/23)

### 70. Erdős–Gyárfás conjecture

- **Question:** Does every graph with minimum degree 3 contain a cycle whose length is a power of 2?
- **To settle it, find:** a graph with minimum degree 3 and no such cycle.
- **Known so far:** Proved for large minimum degree and for some classes. A counterexample is reported to need at least 41 vertices, and a cubic one at least 50. The smallest known graph of minimum degree 3 without cycles of length 4, 8 and 16 has 72 vertices, and the smallest cubic one 78. No smaller one has carving width at most 5, and up to that width there is no counterexample ([our result T28](https://squishytiramisu.github.io/findagraph/results/t28/)).
- **Source:** [arXiv 2609.28594](https://arxiv.org/abs/2609.28594), [arXiv 2609.04686](https://arxiv.org/abs/2609.04686), [72 vertices](https://doi.org/10.5281/zenodo.24649874), [MathWorld](https://mathworld.wolfram.com/Erdos-GyarfasConjecture.html), [Erdős Problem 64](https://www.erdosproblems.com/64)

### 71. Tuza’s conjecture

- **Question:** If a graph has at most k edge-disjoint triangles, can all triangles be destroyed by deleting 2k edges?
- **To settle it, find:** a graph that needs more.
- **Known so far:** Reported for maximum degree up to 10. In general, 8k/3 edges are reported to be enough.
- **Source:** [arXiv 2612.12882](https://arxiv.org/abs/2612.12882), [MathWorld](https://mathworld.wolfram.com/TuzasConjecture.html), [Erdős Problem 167](https://www.erdosproblems.com/167)

### 72. Bollobás–Eldridge–Catlin conjecture

- **Question:** Can two n-vertex graphs with maximum degrees a and b be placed on the same vertices without sharing an edge whenever (a + 1)(b + 1) ≤ n + 1?
- **To settle it, find:** two graphs that cannot.
- **Known so far:** Reported for large n when the smaller degree is bounded, and asymptotically in general.
- **Source:** [arXiv 2612.10346](https://arxiv.org/abs/2612.10346), [MathWorld](https://mathworld.wolfram.com/Bollobas-Eldridge-CatlinConjecture.html)

### 73. Loebl–Komlós–Sós conjecture

- **Question:** If at least half the vertices have degree at least k, does the graph contain every tree with k edges?
- **To settle it, find:** a graph and a tree that fail.
- **Known so far:** An approximate version is proved.
- **Source:** [MathWorld](https://mathworld.wolfram.com/Loebl-Komlos-SosConjecture.html)

## Colouring

### 74. Reed’s conjecture

- **Question:** Is the chromatic number at most the average of the clique number and the maximum degree plus one, rounded up?
- **To settle it, find:** a graph that needs more colours.
- **Known so far:** Open.
- **Source:** [MathWorld](https://mathworld.wolfram.com/ReedsConjecture.html)

### 75. Total colouring conjecture

- **Question:** Can vertices and edges together always be properly coloured with Δ + 2 colours?
- **To settle it, find:** a graph that needs Δ + 3.
- **Known so far:** Open in general.
- **Source:** [MathWorld](https://mathworld.wolfram.com/TotalColoringConjecture.html)

### 76. List edge colouring conjecture

- **Question:** If every edge has its own list of colours, are lists of size χ′ always enough?
- **To settle it, find:** a graph where they are not.
- **Known so far:** Open. The version for total colouring was disproved in 2026.
- **Source:** [Wikipedia](https://en.wikipedia.org/wiki/List_edge-coloring), [arXiv 2609.38417](https://arxiv.org/abs/2609.38417)

### 77. Strong edge colouring

- **Question:** Can the edges always be coloured with 5Δ²/4 colours (slightly fewer for odd Δ) so that each colour class is an induced matching?
- **To settle it, find:** a graph that needs more. For Δ = 5, the smallest open case, one that needs 30.
- **Known so far:** True for Δ ≤ 3. Reported for Δ = 4, with the sharp bound 20, and for Δ ≥ 1275. For Δ = 5 the conjectured bound is 29.
- **Source:** [MathWorld](https://mathworld.wolfram.com/Erdos-NesetrilConjecture.html), [Erdős Problem 149](https://www.erdosproblems.com/149), [arXiv 2612.33441](https://arxiv.org/abs/2612.33441), [arXiv 2612.29989](https://arxiv.org/abs/2612.29989)

### 78. Strong chromatic number

- **Question:** If the vertices are split into groups of size 2Δ, is there always a proper colouring with 2Δ colours in which every group uses each colour once?
- **To settle it, find:** a graph and grouping with none, for Δ ≥ 3.
- **Known so far:** For Δ ≤ 2, a December 2026 unrefereed proof claims strong 4-choosability (previously groups of 5 were known sufficient); the conjecture remains open for Δ ≥ 3.
- **Source:** [MathWorld](https://mathworld.wolfram.com/StrongChromaticNumber.html), [arXiv 2406.17723](https://arxiv.org/abs/2406.17723), [Hexagon 2612.03958v1](https://hexagonmath.org/2612.03958v1)

### 79. Earth–Moon problem

- **Question:** If every country has one region on Earth and one on the Moon, how many colours can a map need?
- **To settle it, find:** a union of two planar graphs with chromatic number 10.
- **Known so far:** Between 9 and 12. A union that needs 10 has three vertices without an edge between them.
- **Source:** [arXiv 2609.28102](https://arxiv.org/abs/2609.28102), [MathWorld](https://mathworld.wolfram.com/Earth-MoonProblem.html)

### 80. Albertson’s conjecture

- **Solution claimed:** A proof for all r was posted in September 2026. It is not refereed.
- **Question:** Does every graph with chromatic number r have crossing number at least that of Kᵣ?
- **To settle it, find:** a graph with chromatic number 30 or more and fewer crossings.
- **Known so far:** Reported for all r up to 29.
- **Source:** [arXiv 2609.01682](https://arxiv.org/abs/2609.01682), [arXiv 2609.04771](https://arxiv.org/abs/2609.04771), [Wikipedia](https://en.wikipedia.org/wiki/Albertson_conjecture)

### 81. Cereceda’s conjecture

- **Question:** With k ≥ d + 2 colours on a d-degenerate graph, can any colouring reach any other in about n² single-vertex changes?
- **To settle it, find:** graphs that need more steps.
- **Known so far:** Open even for d = 2.
- **Source:** [Wikipedia](https://en.wikipedia.org/wiki/Cereceda%27s_conjecture)

### 82. Neumann-Lara’s conjecture

- **Question:** Can the vertices of every planar oriented graph be split into two sets with no directed cycle inside either?
- **To settle it, find:** a planar oriented graph that needs three sets.
- **Known so far:** True when there are no directed triangles. The latest source found stating it open is from 2019.
- **Source:** [arXiv 1907.00351](https://arxiv.org/abs/1907.00351)

### 83. Vertex-distinguishing edge colouring

- **Question:** If k colours are enough by counting, do k + 1 always give a proper edge colouring in which every vertex sees a different colour set?
- **To settle it, find:** a graph that needs k + 2 (Burris–Schelp).
- **Known so far:** Open in general.
- **Source:** [MathWorld](https://mathworld.wolfram.com/Vertex-DistinguishingColoring.html)

### 84. Dynamic colouring of planar graphs

- **Question:** If each vertex must see at least min(r, degree) colours around it, do r + 5 colours suffice for planar graphs when 3 ≤ r ≤ 7, and ⌊3r/2⌋ + 1 when r ≥ 8?
- **To settle it, find:** a planar graph that needs more.
- **Known so far:** Open.
- **Source:** [MathWorld](https://mathworld.wolfram.com/DynamicColoring.html)

### 85. Linear arboricity conjecture

- **Question:** Can the edges be split into ⌈(Δ + 1)/2⌉ forests made only of paths?
- **To settle it, find:** a graph that needs more.
- **Known so far:** Proved for degrees 3 and 4; reported for all sufficiently large Δ.
- **Source:** [MathWorld](https://mathworld.wolfram.com/LinearArboricityConjecture.html), [arXiv 2612.40224](https://arxiv.org/abs/2612.40224)

## Paths and cycles

### 86. Lovász’s conjecture

- **Question:** Does every connected vertex-transitive graph have a Hamiltonian path?
- **To settle it, find:** one without. Only a handful have no Hamiltonian cycle.
- **Known so far:** No counterexample known.
- **Source:** [MathWorld](https://mathworld.wolfram.com/LovaszConjecture.html), [arXiv 2609.38135](https://arxiv.org/abs/2609.38135)

### 87. Hamilton-connected vertex-transitive graphs

- **Question:** Apart from cycles and the dodecahedron, does every non-bipartite Hamiltonian vertex-transitive graph have a Hamiltonian path between every pair of vertices?
- **To settle it, find:** one that does not.
- **Known so far:** Open. There is a matching question for bipartite graphs.
- **Source:** [MathWorld](https://mathworld.wolfram.com/Hamilton-ConnectedGraph.html)

### 88. Alspach’s decomposition conjecture

- **Question:** Can every connected 2k-regular Cayley graph of a finite abelian group be split into Hamiltonian cycles?
- **To settle it, find:** a 6-regular one that cannot.
- **Known so far:** True for k ≤ 2. The latest source found is from 2022.
- **Source:** [Erde–Lehner 2022](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC9544382/)

### 89. Sheehan’s conjecture

- **Question:** Can a 4-regular graph have exactly one Hamiltonian cycle?
- **To settle it, find:** one that does.
- **Known so far:** None with up to 21 vertices. Impossible for degree 17 and above.
- **Source:** [MathWorld](https://mathworld.wolfram.com/UniquelyHamiltonianGraph.html), [arXiv 2611.06985](https://arxiv.org/abs/2611.06985)

### 90. Matthews–Sumner conjecture

- **Question:** Is every 4-connected claw-free graph Hamiltonian? This is equivalent to Thomassen’s conjecture on line graphs.
- **To settle it, find:** a 4-connected line graph with no Hamiltonian cycle.
- **Known so far:** Open. True for 5-connected line graphs of minimum degree 6. The latest source found is from 2019.
- **Source:** [arXiv 1907.08029](https://arxiv.org/abs/1907.08029)

### 91. Chords of longest cycles

- **Question:** In a 3-connected graph, does every longest cycle have a chord?
- **To settle it, find:** a 3-connected graph with a chordless longest cycle.
- **Known so far:** A 2026 result shows at least one longest cycle has a chord.
- **Source:** [MathWorld](https://mathworld.wolfram.com/LongestCycle.html)

### 92. Three longest paths

- **Question:** Do any three longest paths in a connected graph share a vertex?
- **To settle it, find:** a connected graph with three that do not.
- **Known so far:** False for seven paths; reported false for six ([arXiv 2612.39454](https://arxiv.org/abs/2612.39454)). A 2020 proof was withdrawn.
- **Source:** [arXiv 2101.07859](https://arxiv.org/abs/2101.07859), [arXiv 2006.16245](https://arxiv.org/abs/2006.16245)

### 93. Gallai’s path conjecture

- **Question:** Can the edges of every connected n-vertex graph be split into at most ⌈n/2⌉ paths?
- **To settle it, find:** a graph that needs more.
- **Known so far:** True for graphs with no K₅ minor.
- **Source:** [MathWorld](https://mathworld.wolfram.com/GallaisPathDecompositionConjecture.html), [Erdős Problem 583](https://www.erdosproblems.com/583)

### 94. Shortest cycle cover

- **Question:** Can the edges of every bridgeless graph be covered by cycles of total length at most 7/5 of the number of edges?
- **To settle it, find:** a graph that needs more.
- **Known so far:** Open. The Petersen graph meets the bound exactly.
- **Results of this project:** [T15](https://squishytiramisu.github.io/findagraph/results/t15/)
- **Source:** [MathWorld](https://mathworld.wolfram.com/ShortestCycleCoverConjecture.html)

## Flows and matchings

### 95. Tutte’s 5-flow conjecture

- **Question:** Does every bridgeless graph have a nowhere-zero 5-flow?
- **To settle it, find:** a bridgeless cubic graph without one.
- **Known so far:** A smallest counterexample has girth at least 9. A 6-flow always exists.
- **Source:** [Wikipedia](https://en.wikipedia.org/wiki/Nowhere-zero_flow), [arXiv 2603.23328](https://arxiv.org/abs/2603.23328)

### 96. Tutte’s 4-flow conjecture

- **Question:** Does every bridgeless graph with no Petersen minor have a nowhere-zero 4-flow?
- **To settle it, find:** a non-cubic example without one.
- **Known so far:** A proof is claimed for cubic graphs only.
- **Source:** [MathWorld](https://mathworld.wolfram.com/Tutte4-FlowConjecture.html)

### 97. Tutte’s 3-flow conjecture

- **Question:** Does every 4-edge-connected graph have a nowhere-zero 3-flow?
- **To settle it, find:** one without.
- **Known so far:** True for 6-edge-connected graphs.
- **Source:** [Wikipedia](https://en.wikipedia.org/wiki/Nowhere-zero_flow)

### 98. Berge–Fulkerson conjecture

- **Question:** Does every bridgeless cubic graph have six perfect matchings that cover each edge exactly twice?
- **To settle it, find:** a snark without them.
- **Known so far:** Open. A smallest counterexample must be cyclically 5-edge-connected, and cannot contain the Petersen graph minus three disjoint edges.
- **Results of this project:** [T1](https://squishytiramisu.github.io/findagraph/results/t1/), [T13](https://squishytiramisu.github.io/findagraph/results/t13/)
- **Source:** [MathWorld](https://mathworld.wolfram.com/FulkersonConjecture.html), [arXiv 2608.10028](https://arxiv.org/abs/2608.10028)

### 99. Fan–Raspaud conjecture

- **Question:** Does every bridgeless cubic graph have three perfect matchings with no edge in common?
- **To settle it, find:** a snark without them. It would also refute Berge–Fulkerson.
- **Known so far:** Open. A smallest counterexample has girth at least 5, and cannot contain the Petersen graph minus two disjoint edges.
- **Results of this project:** [T2](https://squishytiramisu.github.io/findagraph/results/t2/), [T8](https://squishytiramisu.github.io/findagraph/results/t8/), [T9](https://squishytiramisu.github.io/findagraph/results/t9/), [T10](https://squishytiramisu.github.io/findagraph/results/t10/), [T13](https://squishytiramisu.github.io/findagraph/results/t13/), [T14](https://squishytiramisu.github.io/findagraph/results/t14/)
- **Source:** [arXiv 1805.06828](https://arxiv.org/abs/1805.06828)

## Trees, labellings and reconstruction

### 100. Graceful tree conjecture

- **Question:** Can the vertices of every tree with n vertices be numbered 0 … n − 1 so that all edge differences are distinct?
- **To settle it, find:** a tree that cannot.
- **Known so far:** True up to 35 vertices.
- **Source:** [MathWorld](https://mathworld.wolfram.com/GracefulTreeConjecture.html)

### 101. Antimagic labelling

- **Question:** Except for a single edge, can the edges of every connected graph be numbered 1 … m so that all vertex sums differ?
- **To settle it, find:** a connected graph that cannot.
- **Known so far:** Reported for graphs with at least 10⁷⁹⁵ vertices.
- **Source:** [MathWorld](https://mathworld.wolfram.com/AntimagicLabelingConjecture.html)

### 102. Tree packing conjecture

- **Question:** Given one tree of each size 1 … n, can they always be packed to fill Kₙ exactly?
- **To settle it, find:** a list of trees that cannot.
- **Known so far:** Proved only for part of the list when n is large.
- **Source:** [MathWorld](https://mathworld.wolfram.com/TreePackingConjecture.html), [Erdős Problem 743](https://www.erdosproblems.com/743)

### 103. Reconstruction conjecture

- **Question:** Is every graph on at least 3 vertices determined by its vertex-deleted subgraphs?
- **To settle it, find:** two different graphs with the same collection.
- **Known so far:** True up to 13 vertices.
- **Source:** [MathWorld](https://mathworld.wolfram.com/GraphReconstructionConjecture.html)

### 104. Edge reconstruction conjecture

- **Question:** Is every graph with at least 4 edges determined by its edge-deleted subgraphs?
- **To settle it, find:** two different graphs with the same collection.
- **Known so far:** Open; it would follow from the reconstruction conjecture.
- **Source:** [Wikipedia](https://en.wikipedia.org/wiki/Reconstruction_conjecture)

### 105. New digraph reconstruction conjecture

- **Question:** Is every digraph determined by its vertex-deleted subgraphs if the in- and out-degree of each deleted vertex is also given?
- **To settle it, find:** two different digraphs with the same data.
- **Known so far:** Open. Without the degree data the statement is false.
- **Source:** [Wikipedia](https://en.wikipedia.org/wiki/New_digraph_reconstruction_conjecture)

## Directed graphs

### 106. Caccetta–Häggkvist conjecture

- **Question:** Does every n-vertex digraph with all out-degrees at least n/3 have a directed triangle or shorter cycle?
- **To settle it, find:** a digraph that does not.
- **Known so far:** 0.3385n is reported to be enough.
- **Source:** [MathWorld](https://mathworld.wolfram.com/Caccetta-HaggkvistConjecture.html)

### 107. Bermond–Thomassen conjecture

- **Question:** Does minimum out-degree 2k − 1 guarantee k vertex-disjoint directed cycles?
- **To settle it, find:** a digraph with minimum out-degree 7 and no four disjoint cycles.
- **Known so far:** Reported true for k ≥ 10⁹⁰⁰⁰; open for smaller k from 4 up.
- **Source:** [MathWorld](https://mathworld.wolfram.com/Bermond-ThomassenConjecture.html), [arXiv 2608.12948](https://arxiv.org/abs/2608.12948), [arXiv 2612.36586](https://arxiv.org/abs/2612.36586)

### 108. Small quasi-kernel conjecture

- **Question:** Does every digraph in which each vertex has an incoming arc have a quasi-kernel with at most half the vertices?
- **To settle it, find:** a digraph that does not.
- **Known so far:** Open.
- **Source:** [MathWorld](https://mathworld.wolfram.com/Quasi-Kernel.html)

### 109. Berge’s path partition conjecture

- **Question:** For every optimal partition of a digraph into paths (in the k-norm), are there k disjoint independent sets that meet each path as often as possible?
- **To settle it, find:** a digraph that fails.
- **Known so far:** Open. Linial’s weaker conjectures are reported proved.
- **Source:** [MathWorld](https://mathworld.wolfram.com/BergePathPartitionConjecture.html), [arXiv 2612.28170](https://arxiv.org/abs/2612.28170)

### 110. Rainbow cycles

- **Question:** If an n-vertex graph has n edge colours, each on at least r edges, is there a cycle of length at most ⌈n/r⌉ with no repeated colour?
- **To settle it, find:** a coloured graph with none.
- **Known so far:** n/r + 5000 is enough.
- **Source:** [MathWorld](https://mathworld.wolfram.com/RainbowGirth.html)

## Drawings, surfaces and minors

### 111. Jørgensen’s conjecture

- **Question:** Does every 6-connected graph with no K₆ minor become planar when some vertex is removed?
- **To settle it, find:** a 6-connected graph that does not.
- **Known so far:** True for all large graphs and for up to 13 vertices.
- **Source:** [Wikipedia](https://en.wikipedia.org/wiki/Apex_graph), [arXiv 2612.07532](https://arxiv.org/abs/2612.07532), [arXiv 2604.03433](https://arxiv.org/abs/2604.03433)

### 112. Crossing number of K₁₂ on the torus

- **Question:** What is the fewest crossings when K₁₂ is drawn on a torus?
- **To settle it, find:** a drawing with fewer than 70 crossings.
- **Known so far:** Between 62 and 70.
- **Source:** [MathWorld](https://mathworld.wolfram.com/ToroidalCrossingNumber.html)

### 113. Crossing number of path complements

- **Question:** For even n ≥ 12, does the complement of the n-vertex path have the same crossing number as Kₙ₋₂?
- **To settle it, find:** a drawing with fewer crossings.
- **Known so far:** True for odd n, and for n = 8 and 10.
- **Source:** [MathWorld](https://mathworld.wolfram.com/PathComplementGraph.html)

### 114. Genus of complete tripartite graphs

- **Question:** Is the genus of K(k,m,n), k ≥ m ≥ n, always ⌈(k − 2)(m + n − 2)/4⌉?
- **To settle it, find:** values of k, m, n where it is larger.
- **Known so far:** Proved in many cases.
- **Source:** [MathWorld](https://mathworld.wolfram.com/OrientableGenus.html)

## Products and algebraic invariants

### 115. Vizing’s conjecture

- **Question:** Is the domination number of a Cartesian product at least the product of the domination numbers?
- **To settle it, find:** two graphs whose product can be dominated with fewer vertices.
- **Known so far:** Half of that is guaranteed; two-thirds is reported.
- **Source:** [MathWorld](https://mathworld.wolfram.com/VizingConjecture.html), [arXiv 2607.01109](https://arxiv.org/abs/2607.01109)

### 116. Merino–Welsh conjecture

- **Question:** In a loopless bridgeless multigraph, is the number of spanning trees at most the larger of the numbers of acyclic and of totally cyclic orientations?
- **To settle it, find:** a loopless bridgeless multigraph with more spanning trees.
- **Known so far:** Open for loopless bridgeless multigraphs in general. Reported in December 2026 for simple graphs and for multigraphs of minimum degree at least 3. True for sparse and dense graphs; a stronger matroid version is false.
- **Source:** [MathWorld](https://mathworld.wolfram.com/Merino-WelshConjecture.html), [arXiv 2611.15008](https://arxiv.org/abs/2611.15008), [arXiv 2612.39953](https://arxiv.org/abs/2612.39953), [arXiv 2612.32558](https://arxiv.org/abs/2612.32558)

### 117. Schurian polyhedra

- **Question:** For every 3-connected planar graph, does the standard refinement algorithm (2-dimensional Weisfeiler–Leman) find exactly the symmetry classes of vertex pairs?
- **To settle it, find:** a polyhedral graph where it does not.
- **Known so far:** True up to 16 vertices. A December 2026 preprint reports that the algorithm identifies every such graph and finds its vertex orbits; the question here is about pairs.
- **Source:** [arXiv 2612.02788](https://arxiv.org/abs/2612.02788), [MathWorld](https://mathworld.wolfram.com/SchurianGraph.html)

## Solved or claimed before they got a number

Often still listed as open elsewhere. “Claimed” means announced but not refereed; if a claim fails, the problem belongs in the list above.

| Problem | Status | Answer | Source |
| --- | --- | --- | --- |
| Barnette’s conjecture | Solution claimed | Proof claimed. |  |
| Borodin–Kostochka conjecture | Solution claimed | Proof claimed. |  |
| Brouwer’s Laplacian conjecture | Solution claimed | Proof claimed. | [arXiv 2606.12197](https://arxiv.org/abs/2606.12197) |
| Chvátal’s toughness conjecture | Solution claimed | Proof claimed. |  |
| Crossing numbers of Kₙ and Kₘ,ₙ | Solution claimed | Proofs claimed. | [OpenAI, Kₙ](https://github.com/openai/math/tree/main/preprints/The-crossing-number-of-complete-graphs-September-23-2026), [OpenAI, Kₘ,ₙ](https://github.com/openai/math/tree/main/preprints/The-crossing-number-of-complete-bipartite-graphs-September-23-2026) |
| Cycle double cover conjecture | Solved | Proved by OpenAI in July 2026. The proof is checked in Lean, and two mathematicians wrote it out independently. | [OpenAI, Lean proof](https://github.com/openai/cdc-lean), [Geelen, arXiv 2607.15399](https://arxiv.org/abs/2607.15399), [Oum, arXiv 2607.16356](https://arxiv.org/abs/2607.16356) |
| Erdős matching conjecture | Solution claimed | Proof claimed. |  |
| Erdős–Lovász Tihany conjecture | Solution claimed | Disproof claimed. | [Hexagon 2612.10134v1](https://hexagonmath.org/2612.10134v1) |
| Graham’s pebbling conjecture | Solution claimed | Disproof claimed. | [Hexagon 2612.03582v1](https://hexagonmath.org/2612.03582v1) |
| Grünbaum–Nash-Williams conjecture | Solution claimed | Proof claimed (LLM + Lean 4). | [Hexagon 2612.01537](https://hexagonmath.org/2612.01537) |
| Hadwiger’s conjecture | Solved | Disproved by OpenAI in September 2026. The counterexample was checked in Lean, also in a separate port by Bonnet. | [OpenAI](https://github.com/openai/math/tree/main/preprints/A-counterexample-to-Hadwigers-conjecture-September-23-2026), [Bonnet, Lean proof](https://github.com/EdouardBonnet/hadwiger-counterexample) |
| Krenn–Gu conjecture (quantum optics) | Solution claimed | Proof claimed. |  |
| Kriesell’s conjecture on tough graphs | Solution claimed | Disproof claimed. | [arXiv 2612.38255](https://arxiv.org/abs/2612.38255) |
| Minimum broadcast graph on 23 vertices | Solution claimed | Computer proof claimed. |  |
| Negami’s planar cover conjecture | Solution claimed | Proof claimed. |  |
| Is the minimum degree of minimally t-tough graphs at most c·t for some constant c? | Solved | No. Proved in Lean by this project. | [our result T24](https://squishytiramisu.github.io/findagraph/results/t24/), [arXiv 2505.08131, the conjecture](https://arxiv.org/abs/2505.08131) |
| Petersen colouring conjecture | Solved | Disproved. | [arXiv 2608.10028](https://arxiv.org/abs/2608.10028) |
| Polycirculant conjecture | Solved | Disproved. | [arXiv 2607.23423](https://arxiv.org/abs/2607.23423) |
| Randić index and radius | Solution claimed | Proof claimed. | [arXiv 2612.21083](https://arxiv.org/abs/2612.21083) |
| Ryser’s covering conjecture | Solution claimed | Counterexample claimed. | [OpenAI](https://github.com/openai/math/tree/main/preprints/A-Counterexample-to-Rysers-Covering-Conjecture-September-23-2026) |
| Lovász’s strong form of Ryser’s conjecture | Solved | Disproved by Clow, Haxell and Mohar in 2025. This project has the smallest counterexamples for r = 3, 4 and 5, and explicit ones for r = 6, 7 and 9. | [arXiv 2505.05339](https://arxiv.org/abs/2505.05339), [arXiv 2506.21286](https://arxiv.org/abs/2506.21286), [our result T26](https://squishytiramisu.github.io/findagraph/results/t26/) |
| Seymour’s second neighbourhood conjecture | Solution claimed | Proof claimed. | [OpenAI](https://github.com/openai/math/tree/main/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026) |
| Sidorenko’s conjecture | Solution claimed | Counterexample claimed. | [OpenAI](https://github.com/openai/math/tree/main/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026) |
| Smallest graph with quantum below classical chromatic number | Solved | Proved: 14 vertices. | [arXiv 2311.08194](https://arxiv.org/abs/2311.08194) |
| Square energy conjecture | Solution claimed | Proof claimed. | [arXiv 2607.18031](https://arxiv.org/abs/2607.18031) |
| Straight-line crossings of K₂₈ | Solution claimed | Proof claimed (Sadhu, Nov 2026). | [DOI 10.5281/zenodo.24326524](https://doi.org/10.5281/zenodo.24326524) |
| Sunflower conjecture | Solution claimed | Proof claimed. | [OpenAI](https://github.com/openai/math/tree/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026) |
| Teschner’s bondage number conjecture | Solved | Disproved. | [arXiv 2609.02477](https://arxiv.org/abs/2609.02477) |
| Twelve-faced Szilassi-type polyhedron | Solution claimed | Nonexistence proof claimed. |  |
| Unimodal independence polynomials of trees | Solution claimed | Proof claimed. | [arXiv 2610.07943](https://arxiv.org/abs/2610.07943) |
