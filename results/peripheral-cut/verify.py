"""Rebuild the examples and check the distances, connectivity certificates and cuts."""
from collections import deque
from itertools import combinations, product


def require(fact):
    if not fact:
        raise ValueError("graph certificate failed")


def distances(g, start, allowed):
    queue, d = deque([start]), {start: 0}
    while queue:
        v = queue.popleft()
        for w in g[v]:
            if w in allowed and w not in d:
                d[w] = d[v] + 1
                queue.append(w)
    return d


def edge(g, v, w):
    require(v != w)
    g[v].add(w)
    g[w].add(v)


def inspect(g, terminals, k, diameter):
    vertices = set(g)
    ecc = {}
    for v in g:
        d = distances(g, v, vertices)
        require(len(d) == len(g))
        ecc[v] = max(d.values())
    require(max(ecc.values()) == diameter)
    require({v for v in g if ecc[v] == diameter} == terminals)
    cuts = 0
    for removed in combinations(terminals, k):
        rest = vertices.difference(removed)
        require(len(distances(g, next(iter(rest)), rest)) < len(rest))
        cuts += 1
    print("k", k, "vertices", len(g), "edges", sum(map(len, g.values())) // 2,
          "diameter", diameter, "peripheral", len(terminals), "cuts", cuts)


def two_sides(k):
    tags = [1, 2, 3, -1, -2, -3] + [1] * (k - 6)
    p = set(range(k))
    inside = list(product(range(2), range(1, 4), range(2), range(k)))
    g = {v: set() for v in p.union(inside)}
    for v in inside:
        s, i, leaf, _ = v
        for t, tag in enumerate(tags):
            if (tag > 0 and tag != i) or (tag == -i and leaf):
                edge(g, v, t)
    for v, w in combinations(inside, 2):
        s, i, a, _ = v
        t, j, b, _ = w
        if s == t and ((a == b == 0) or (i == j and a != b)):
            edge(g, v, w)
    # The k disjoint connected dominating sets certify k-connectivity.
    unused = set(g)
    for j in range(k):
        block = {j} | {v for v in inside if v[-1] == j}
        require(block <= unused and set(distances(g, j, block)) == block)
        require(all(g[v] & block for v in set(g) - block))
        unused -= block
    require(not unused and len(g) == 13 * k)
    inspect(g, p, k, 4)


def surplus(h):
    q, k = 2 * h + 3, 3 * h + 6
    pos = set(range(1, q + 1))
    neg = {-j for j in pos}
    p = pos | neg
    g = {v: set() for v in p}
    for sign in (pos, neg):
        for v, w in combinations(sign, 2):
            edge(g, v, w)
    for t in combinations(sorted(p), k):
        clique = set()
        for j in neg.intersection(t):
            for copy in range(k):
                v = (t, j, copy)
                g[v] = set()
                clique.add(v)
                for w in (pos.intersection(t) - {-j}) | {j}:
                    edge(g, v, w)
        for v, w in combinations(clique, 2):
            edge(g, v, w)
        # Each retained member of t keeps access after fewer than k losses.
        require(all(len(g[v] & clique) >= k for v in t))
        require(all(not g[v] & clique for v in p.difference(t)))
    inspect(g, p, k, 3)


if __name__ == "__main__":
    for number in (6, 7, 8, 9, 10, 12):
        two_sides(number)
    surplus(1)
