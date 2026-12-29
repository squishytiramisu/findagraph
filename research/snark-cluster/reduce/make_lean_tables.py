"""Write the tables of lean/mathlib/Impossible/BergeFulkersonTables.lean.

Run from the root of the repository; needs only the standard library and takes about 10 seconds.
Lean checks the tables itself, so nothing here has to be trusted.
"""

import heapq
import itertools
import random

OUTPUT = "lean/mathlib/Impossible/BergeFulkersonTables.lean"

PETERSEN = [
    tuple(sorted(e))
    for e in [(i, (i + 1) % 5) for i in range(5)]
    + [(i, i + 5) for i in range(5)]
    + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
]
# The smaller piece: a 5-cycle with a further vertex 5 at vertex 0, and the vertex of each leg.
SMALL_EDGES = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5)]
SMALL_LEGS = [1, 2, 3, 4, 5, 5]


def matchings(n, edges, legs):
    """The perfect matchings of a piece, as pairs of an edge mask and a leg mask."""
    out = []
    at = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        at[u].append((i, v))
        at[v].append((i, u))
    for l, v in enumerate(legs):
        at[v].append((l, None))

    def rec(used, edge_mask, leg_mask):
        v = next((v for v in range(n) if not used >> v & 1), None)
        if v is None:
            out.append((edge_mask, leg_mask))
            return
        for i, w in at[v]:
            if w is None:
                rec(used | 1 << v, edge_mask, leg_mask | 1 << i)
            elif not used >> w & 1:
                rec(used | 1 << v | 1 << w, edge_mask | 1 << i, leg_mask)

    rec(0, 0, 0)
    return out


def sixes(masks, bits):
    """All multisets of six masks in which each bit is set exactly twice."""
    full = (1 << bits) - 1

    def rec(i, one, two, chosen):
        if len(chosen) == 6:
            if two == full:
                yield chosen
            return
        if i == len(masks):
            return
        m = masks[i]
        if not m & two:
            yield from rec(i, one | m, two | (one & m), chosen + [m])
        yield from rec(i + 1, one, two, chosen)

    return rec(0, 0, 0, [])


def relation(n, edges, legs):
    """Each state (sorted leg masks of six matchings) that a piece allows, with an example."""
    k = len(edges)
    out = {}
    for six in sixes([e | l << k for e, l in matchings(n, edges, legs)], k + 6):
        out.setdefault(tuple(sorted(m >> k for m in six)), tuple(six))
    return out


def pairings(items):
    if not items:
        yield []
        return
    for k in range(1, len(items)):
        for rest in pairings(items[1:k] + items[k + 1 :]):
            yield [(items[0], items[k])] + rest


STATES = [tuple(s) for s in sixes([s for s in range(64) if s.bit_count() % 2 == 0], 6)]


def moves(state):
    """For each two matchings: the states that can follow, for each way to pair up the legs."""
    for i, j in itertools.combinations(range(6), 2):
        if state[i] == state[j]:
            continue
        diff = state[i] ^ state[j]
        options = []
        for pairing in pairings([l for l in range(6) if diff >> l & 1]):
            after = set()
            for sub in range(1, 1 << len(pairing)):
                m = sum(1 << a | 1 << b for k, (a, b) in enumerate(pairing) if sub >> k & 1)
                q = list(state)
                q[i] ^= m
                q[j] ^= m
                after.add(tuple(sorted(q)))
            options.append(after)
        yield i, j, options


MOVES = {t: [o for _, _, o in moves(t)] for t in STATES}


def kempe_ranks(allowed):
    """The states that always lead to an allowed one, with the number of rounds needed."""
    rank = {t: 0 for t in STATES if t in allowed}
    r = 0
    while True:
        r += 1
        new = [
            t
            for t in STATES
            if t not in rank
            and any(all(any(q in rank for q in o) for o in opts) for opts in MOVES[t])
        ]
        if not new:
            return rank
        for t in new:
            rank[t] = r


def closure(start, rank, tries):
    """A small set of states that contains `start` and justifies each of its members."""
    best = None
    for seed in range(tries):
        rnd = random.Random(seed)
        need = set(start)
        choice = {}
        heap = [(-rank[t], t) for t in need]
        heapq.heapify(heap)
        cost = 0
        while heap:
            r, t = heapq.heappop(heap)
            r = -r
            if r == 0:
                continue
            candidates = []
            for i, j, options in moves(t):
                if all(any(rank.get(q, 99) < r for q in o) for o in options):
                    extra = set()
                    for o in options:
                        c = [q for q in o if rank.get(q, 99) < r]
                        c.sort(
                            key=lambda q: (q not in need and q not in extra, rank[q], rnd.random())
                        )
                        if c[0] not in need:
                            extra.add(c[0])
                    weight = sum(1 + 3 * (rank[q] > 0) for q in extra)
                    candidates.append((weight, len(options), rnd.random(), i, j, extra))
            c = min(candidates, key=lambda x: x[:3])
            choice[t] = c[3:5]
            cost += c[1]
            for q in c[5]:
                need.add(q)
                heapq.heappush(heap, (-rank[q], q))
        if best is None or (len(need), cost) < best[0]:
            best = ((len(need), cost), need, choice)
    return best


def move_legs(state, p):
    return tuple(sorted(sum(1 << p[l] for l in range(6) if s >> l & 1) for s in state))


def automorphisms():
    adjacent = {frozenset(e) for e in PETERSEN}
    out = []

    def extend(m):
        v = len(m)
        if v == 10:
            out.append(tuple(m))
            return
        for w in range(10):
            if w not in m and all(
                (frozenset((u, v)) in adjacent) == (frozenset((m[u], w)) in adjacent)
                for u in range(v)
            ):
                extend(m + [w])

    extend([])
    return out


def wrap(items):
    lines = []
    line = "   "
    for i, item in enumerate(items):
        s = " " + item + ("," if i < len(items) - 1 else "")
        if len(line) + len(s) > 99:
            lines.append(line)
            line = "   "
        line += s
    return "\n".join(lines + [line])


def vector(items):
    return "![" + ", ".join(map(str, items)) + "]"


def case_table(number, cut, small):
    edges = [e for e in PETERSEN if e not in cut]
    legs = [v for e in cut for v in e]
    allowed = relation(10, edges, legs)
    rank = kempe_ranks(allowed)
    # Two placements of the smaller piece that share the leg at place 4 but not the one at 5.
    fits = {}
    for p in itertools.permutations(range(6)):
        image = [move_legs(t, p) for t in small]
        if all(t in rank for t in image):
            fits.setdefault(p[4], []).append((p, frozenset(image)))
    pairs = [
        (len(a | b), p, q, a | b)
        for group in fits.values()
        for p, a in group
        for q, b in group
        if p[5] < q[5]
    ]
    pairs.sort(key=lambda x: x[:3])
    options = []
    for _, p, q, start in pairs[:60]:
        c = closure(start, rank, 2)
        options.append((c[0], p, q, c))
    _, p, q, (_, need, choice) = min(options, key=lambda c: c[:3])
    rows = []
    for t in sorted(need, key=lambda t: (rank[t], t)):
        if rank[t] == 0:
            rows.append(f".win {sorted(allowed[t], key=lambda x: x >> 12)}")
            continue
        i, j = choice[t]
        diff = t[i] ^ t[j]
        good = []
        for pairing in pairings([l for l in range(6) if diff >> l & 1]):
            masks = [1 << a | 1 << b for a, b in pairing]
            if any(m in good for m in masks):
                continue
            for m in masks:
                s = list(t)
                s[i] ^= m
                s[j] ^= m
                s = tuple(sorted(s))
                if s in need and rank[s] < rank[t]:
                    good.append(m)
                    break
            else:
                raise AssertionError("no single exchange works")
        rest = [t[k] for k in range(6) if k not in (i, j)]
        rows.append(f".swap {t[i]} {t[j]} {rest} {good}")
    slots = [
        [k for k, e in enumerate(edges) if v in e] + [12 + l for l in range(6) if legs[l] == v]
        for v in range(10)
    ]
    print(f"case {number}: without {cut}, {len(rows)} rows")
    return f"""set_option maxRecDepth 20000 in
/-- The Petersen graph without the edges {', '.join(f'{a}-{b}' for a, b in cut)}. -/
def case{number} : Case where
  ends := {vector(edges)}
  foot := {vector(legs)}
  slots := {vector([vector(s) for s in slots])}
  place₁ := {vector(p)}
  place₂ := {vector(q)}
  rows := [
{wrap(rows)}]
"""


HEADER = '''module

public import Impossible.BergeFulkersonCheck

/-!
# Tables for a reduction of the Berge-Fulkerson conjecture

The sets of three disjoint edges of the Petersen graph fall into four classes under its symmetries.
Each class has a table, and Lean checks it by evaluation in the kernel. `BergeFulkersonCheck.lean`
explains the rows. `research/snark-cluster/reduce/make_lean_tables.py` writes this file.
-/

@[expose] public section

namespace Impossible

namespace BergeFulkerson

'''


def main():
    index = {e: i for i, e in enumerate(PETERSEN)}
    symmetries = automorphisms()
    triples = [
        t
        for t in itertools.combinations(range(15), 3)
        if len({v for i in t for v in PETERSEN[i]}) == 6
    ]
    classes = []
    member = {}
    for t in triples:
        if t in member:
            continue
        for m in symmetries:
            image = sorted(index[tuple(sorted(m[v] for v in PETERSEN[i]))] for i in t)
            member.setdefault(tuple(image), (len(classes), m))
        classes.append(t)
    assert (len(symmetries), len(triples), len(classes)) == (120, 145, 4)
    small = relation(6, SMALL_EDGES, SMALL_LEGS)
    tables = [case_table(n, [PETERSEN[i] for i in t], small) for n, t in enumerate(classes)]
    rows = [
        f"({sum(1 << i for i in t)}, {c}, {list(m)})" for t, (c, m) in sorted(member.items())
    ]
    with open(OUTPUT, "w", encoding="utf-8", newline="\n") as f:
        f.write(HEADER + "\n".join(tables))
        f.write(
            "\nset_option maxRecDepth 20000 in\n"
            "/-- For each set of three disjoint edges of the Petersen graph, as a bit mask: the case it"
            " belongs to,\nand a symmetry of the graph that maps the case to it. -/\n"
            "def symmetryTable : List (ℕ × ℕ × List ℕ) := [\n" + wrap(rows) + "]\n"
        )
        f.write(FOOTER)


FOOTER = """
/-- The four cases. -/
def case : Fin 4 → Case := ![case0, case1, case2, case3]

lemma verify_case0 : case0.verify = true := by decide +kernel
lemma verify_case1 : case1.verify = true := by decide +kernel
lemma verify_case2 : case2.verify = true := by decide +kernel
lemma verify_case3 : case3.verify = true := by decide +kernel

lemma verify_case (i : Fin 4) : (case i).verify = true :=
  match i with
  | 0 => verify_case0
  | 1 => verify_case1
  | 2 => verify_case2
  | 3 => verify_case3

end BergeFulkerson

end Impossible
"""


if __name__ == "__main__":
    main()
