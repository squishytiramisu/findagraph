# Reducible configurations

Written by `cargo run --release --example snark_reduce`.

## Fan-Raspaud (#99), 4 legs

363 replacements with a nonempty relation and fewer than 7 vertices.

| Piece | Copies | Order | Relation | Kempe set | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| 4-cycle | 1 | 4 | 139 | 126 | reducible by containment |
| Petersen minus an edge and its ends | 1 | 8 | 265 | 24 | not reduced |
| Heawood minus an edge and its ends | 1 | 12 | 139 | 126 | reducible by containment |
| Petersen minus edges 0-1, 2-3 | 60 | 10 | 286 | 6 | reducible by Kempe swaps |
| Petersen minus edges 0-1, 3-8 | 15 | 10 | 240 | 22 | reducible by containment |
| Flower snark J5 minus edges 0-1, 2-6 | 20 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-1, 4-5 | 5 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-1, 4-6 | 20 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-1, 5-9 | 10 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-1, 6-10 | 20 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-1, 8-9 | 5 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-1, 8-10 | 20 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-1, 9-13 | 5 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-1, 10-14 | 10 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-2, 1-5 | 20 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-2, 3-7 | 20 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-2, 4-6 | 10 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-2, 4-7 | 10 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-2, 5-9 | 20 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-2, 6-10 | 20 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-2, 7-11 | 20 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-2, 8-10 | 10 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-2, 8-11 | 10 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-2, 9-13 | 10 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 0-2, 10-14 | 20 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 1-5, 2-6 | 10 | 20 | 240 | 22 | reducible by containment |
| Flower snark J5 minus edges 1-5, 2-19 | 20 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 1-5, 9-13 | 5 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 1-5, 10-14 | 20 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 2-6, 3-7 | 5 | 20 | 240 | 22 | reducible by containment |
| Flower snark J5 minus edges 2-6, 3-18 | 10 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 2-6, 10-14 | 10 | 20 | 301 | 0 | reducible, Kempe set empty |
| Flower snark J5 minus edges 2-6, 11-15 | 10 | 20 | 301 | 0 | reducible, Kempe set empty |

## Fan-Raspaud (#99), 5 legs

557 replacements with a nonempty relation and fewer than 7 vertices.

| Piece | Copies | Order | Relation | Kempe set | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| 5-cycle | 1 | 5 | 780 | 1320 | not reduced |
| K3,3 minus a 3-vertex path | 1 | 3 | 360 | 1740 | not reduced |
| 5-cycles sharing a 2-path | 1 | 7 | 1236 | 648 | not reduced |
| 5-cycle and 6-cycle sharing a 3-path | 1 | 7 | 1236 | 648 | not reduced |
| Petersen minus a 3-vertex path | 1 | 7 | 1236 | 648 | not reduced |

## Fan-Raspaud (#99), 6 legs

885 replacements with a nonempty relation and fewer than 6 vertices.

| Piece | Copies | Order | Relation | Kempe set | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| 6-cycle | 1 | 6 | 2620 | 11619 | not reduced |
| 5-cycles sharing an edge | 1 | 8 | 5107 | 8646 | not reduced |
| 5-cycle and 6-cycle sharing a 2-path | 1 | 8 | 4788 | 8725 | not reduced |
| 6-cycles sharing a 3-path | 1 | 8 | 3529 | 8709 | not reduced |
| Petersen minus two vertices at distance 2 | 1 | 8 | 4656 | 9331 | not reduced |
| Petersen minus edges 0-1, 2-3, 4-9 | 60 | 10 | 7539 | 4819 | not reduced |
| Petersen minus edges 0-1, 2-3, 5-8 | 20 | 10 | 7138 | 4437 | not reduced |
| Petersen minus edges 0-1, 2-3, 6-9 | 60 | 10 | 6318 | 5872 | not reduced |
| Petersen minus edges 0-1, 3-8, 7-9 | 5 | 10 | 2640 | 10714 | reducible by containment |

## Berge-Fulkerson (#98), 5 legs

557 replacements with a nonempty relation and fewer than 7 vertices.

| Piece | Copies | Order | Relation | Kempe set | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| 5-cycle | 1 | 5 | 6570 | 16650 | not reduced |
| K3,3 minus a 3-vertex path | 1 | 3 | 3240 | 19980 | not reduced |
| 5-cycles sharing a 2-path | 1 | 7 | 11340 | 4680 | not reduced |
| 5-cycle and 6-cycle sharing a 3-path | 1 | 7 | 11340 | 4680 | not reduced |
| Petersen minus a 3-vertex path | 1 | 7 | 11340 | 4680 | not reduced |

## Berge-Fulkerson (#98), 6 legs

885 replacements with a nonempty relation and fewer than 6 vertices.

| Piece | Copies | Order | Relation | Kempe set | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| 6-cycle | 1 | 6 | 40395 | 288480 | not reduced |
| 5-cycles sharing an edge | 1 | 8 | 73335 | 125340 | not reduced |
| 5-cycle and 6-cycle sharing a 2-path | 1 | 8 | 76050 | 67590 | not reduced |
| 6-cycles sharing a 3-path | 1 | 8 | 61200 | 41040 | not reduced |
| Petersen minus two vertices at distance 2 | 1 | 8 | 68040 | 247875 | not reduced |
| Petersen minus edges 0-1, 2-3, 4-9 | 60 | 10 | 121950 | 14400 | reducible by Kempe swaps |
| Petersen minus edges 0-1, 2-3, 5-8 | 20 | 10 | 107340 | 15615 | reducible by Kempe swaps |
| Petersen minus edges 0-1, 2-3, 6-9 | 60 | 10 | 113310 | 14400 | reducible by Kempe swaps |
| Petersen minus edges 0-1, 3-8, 7-9 | 5 | 10 | 67950 | 0 | reducible, Kempe set empty |
