# Six longest cycles without a common vertex

Any two longest cycles of a 2-connected graph share a vertex. It is open whether any three do. For larger numbers it is false: Jendrol' and Skupień gave a 2-connected graph with seven longest cycles that have no common vertex. Seven is the smallest number that we found in print, in a [survey](https://media.neliti.com/media/publications/55105-EN-intersecting-longest-paths-and-longest-c.pdf) by Shabbir, Zamfirescu and Zamfirescu. A [paper from 2024](https://arxiv.org/abs/2408.04618) says that it is even possible that any six longest cycles of a 2-connected graph share a vertex.

**Theorem.** There is a 2-connected graph with 681 vertices and 700 edges in which six longest cycles have no common vertex.

This is a short consequence of a graph by Agarský with six longest paths that have no common vertex ([arXiv 2612.39454](https://arxiv.org/abs/2612.39454), December 2026). Its longest paths end at three arms. Take two copies, without the ends of the arms, and join each arm to the same arm of the other copy. Give the arms such lengths that a longest cycle runs through both copies. Then it uses two of the three arms, and in each copy it is the middle part of a longest path. The six paths give six cycles, and these have no common vertex.

The graph has 34 vertices of degree 3 and 2 of degree 4. They are joined by 55 paths, whose lengths are listed in [`tests/six_longest_cycles.rs`](../tests/six_longest_cycles.rs). The test enumerates all cycles. The longest have 488 vertices, there are 18 of them, any five share a vertex, and some six do not.

So the largest k such that any k longest cycles of every 2-connected graph share a vertex is between 2 and 5.
