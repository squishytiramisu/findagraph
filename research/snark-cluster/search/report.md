# Search for a 40-vertex snark without a cover by four perfect matchings

**No such snark was found. This is a partial search, and it does not show that none exists.**

## What was searched

Two pieces of known snarks are glued along a 4-edge or 5-edge cut to make a graph with 40 vertices. If the exact boundary relations of the two pieces have no tuple in common, the graph has no cover by four perfect matchings. Pieces come from known snarks and the Heawood graph, and from random joins and edge swaps of these. A third part tries rings like the one that makes the known 34-vertex example `W34`.

| Run | Cut | Time | Pairs compared | Fewest common tuples | Found |
| --- | --- | ---: | ---: | ---: | ---: |
| [Pass 1](pass1.txt) | 4 and 5 edges | 600 s | 109,312, all with 4 edges | 36 | 0 |
| [Pass 2](pass2-k4.txt) | 4 edges | 900 s | 448,744 | 36 | 0 |
| [Pass 2](pass2-k5.txt) | 5 edges | 901 s | 10,885,648 | 696 | 0 |

Each run used 4 threads, and also tried 88 rings. The passes repeat some pairs, so the counts do not add up. A tuple shared by the two pieces gives a cover, so a pair counts as a hit only at 0.

## Checks

- `snark_glue w34-check` finds `W34` again: the relations of the two sides of each of its three cyclic 4-edge cuts have no tuple in common.
- `snark_glue self-test` passes.
- 51 rings with 38 vertices gave no hit either.

## Limits

- Only pieces built from the snarks named in the tool were used, not all pieces of a given order.
- Pieces whose relation needs a table above a limit were skipped: 150,000 entries in pass 1, 1,000,000 for 4-edge cuts and 2,000,000 for 5-edge cuts in pass 2.
- Gluing along these cuts cannot make a graph whose cyclic edge-connectivity is 6 or more, and gluing along 4-edge cuts cannot make one where it is 5 or more.
- The logs were written before the tool's `--allow-search` option was removed.

## Repeat a run

```
cargo run --release --example snark_glue -- search --order 40 --k 5 --time-limit-secs 900 --threads 4 --seed 20261230 --dp-limit 2000000 --out-dir target/snark-search
```

The random part depends on how many pieces fit in the time, so the counts vary.
