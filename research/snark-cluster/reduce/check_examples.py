"""Check the four example graphs in berge-fulkerson.md.

Each has 20 vertices and contains one of the four pieces. The script checks that it is cubic, has
girth 5 and is 3-edge-colourable, and that no edge cut with at most 4 edges separates two cycles.
Needs only the standard library and takes a few seconds.
"""

import itertools

PETERSEN = [
    (0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    (5, 7), (6, 8), (7, 9), (5, 8), (6, 9),
]  # fmt: skip

# For each class: the edges removed from the first copy, those removed from the second copy, and the
# vertex of the second copy joined to each end of the first list, in order.
EXAMPLES = [
    ([(0, 1), (2, 3), (4, 9)], [(0, 4), (1, 2), (6, 8)], [4, 8, 6, 2, 1, 0]),
    ([(0, 1), (2, 3), (7, 9)], [(7, 9), (1, 2), (0, 4)], [4, 1, 9, 0, 2, 7]),
    ([(0, 1), (2, 3), (5, 8)], [(5, 8), (6, 9), (0, 1)], [9, 8, 0, 6, 1, 5]),
    ([(0, 1), (3, 8), (7, 9)], [(2, 3), (0, 5), (4, 9)], [3, 9, 0, 2, 4, 5]),
]


def girth(adj):
    best = len(adj) + 1
    for s in range(len(adj)):
        dist, parent, queue = {s: 0}, {s: None}, [s]
        for u in queue:
            for w in adj[u]:
                if w not in dist:
                    dist[w], parent[w] = dist[u] + 1, u
                    queue.append(w)
                elif parent[u] != w:
                    best = min(best, dist[u] + dist[w] + 1)
    return best


def parts_with_cycle(n, edges):
    """The number of components that contain a cycle."""
    root = list(range(n))

    def find(v):
        while root[v] != v:
            v = root[v]
        return v

    extra = []
    for u, v in edges:
        a, b = find(u), find(v)
        if a == b:
            extra.append(a)
        else:
            root[a] = b
    return len({find(a) for a in extra})


def colourable(edges):
    """Whether the edges have a proper colouring with 3 colours."""
    colour = {}

    def options(e):
        used = {c for f, c in colour.items() if set(e) & set(f)}
        return [c for c in range(3) if c not in used]

    def extend():
        left = [e for e in edges if e not in colour]
        if not left:
            return True
        e = min(left, key=lambda e: len(options(e)))
        for c in options(e):
            colour[e] = c
            if extend():
                return True
            del colour[e]
        return False

    return extend()


def main():
    for removed, removed2, ends in EXAMPLES:
        edges = [e for e in PETERSEN if e not in removed]
        edges += [(a + 10, b + 10) for a, b in PETERSEN if (a, b) not in removed2]
        edges += zip([v for e in removed for v in e], [v + 10 for v in ends])
        adj = [[] for _ in range(20)]
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
        assert all(len(set(a)) == 3 for a in adj) and girth(adj) == 5
        assert colourable(edges)
        for size in range(5):
            for cut in itertools.combinations(range(30), size):
                assert parts_with_cycle(20, [e for i, e in enumerate(edges) if i not in cut]) < 2
        print(f"without {removed}: cubic, girth 5, cyclically 5-edge-connected")


if __name__ == "__main__":
    main()
