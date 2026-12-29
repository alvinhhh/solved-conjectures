#!/usr/bin/env python3
"""Small checks for the completion counts and prime-layer descriptions."""

from collections import Counter
from itertools import combinations, product
from math import lcm


def check(ok, what):
    if not ok:
        raise ValueError(what)


def shift(h, k, m):
    return tuple((x + y) % r for x, y, r in zip(h, k, m))


def extension(m, p, carry):
    """Add in the extension with p times the layer generator equal to carry."""
    def plus(a, b):
        h, i = a
        k, j = b
        q, layer = divmod(i + j, p)
        z = shift(h, k, m)
        return (shift(z, carry, m) if q else z, layer)
    return plus


def elements(m):
    return tuple(product(*(range(r) for r in m)))


def endpoint(m):
    # Use every translation as a matching. Only the carry varies.
    H = elements(m)
    origin = (H[0], 0)
    z = (H[0], 1)
    N = 3 * len(H)
    outcomes = set()
    cyclic = 0
    for carry in H:
        add = extension(m, 3, carry)
        check(add(z, add(z, z)) == (carry, 0), "triple of the distinguished step")
        outcomes.add(add(z, add(z, z)))
        for h, u in product(H, repeat=2):
            check(add((h, 0), (u, 1)) == (shift(h, u, m), 1), "matching changed")
        # Test cyclicity by actual orbit lengths in the extension.
        for g in product(H, range(3)):
            x = origin
            for length in range(1, N + 1):
                x = add(x, g)
                if x == origin:
                    break
            check(x == origin and N % length == 0, "order")
            if length == N:
                cyclic += 1
                break
    check(len(outcomes) == len(H), "distinct completions")
    expected = len(H) if lcm(*m) == len(H) else 0
    if len(H) % 3 == 0:
        expected = 2 * expected // 3
    check(cyclic == expected, "cyclic completion count")
    return len(outcomes), cyclic


def layer(m, p, carry, gains):
    H = elements(m)
    G = tuple(product(H, range(p)))
    add = extension(m, p, carry)
    steps = {(u, i) for i, u in enumerate(gains, 1)}
    origin = H[0], 0
    inverse = {g: x for x in G for g in steps if add(x, g) == origin}
    check(set(inverse) == steps, "inverse missing")
    S = steps | set(inverse.values())
    check(len(S) == p - 1 and origin not in S, "directions")
    expected = {v: set() for v in G if v[1]}
    for h, i in expected:
        for j, u in enumerate(gains, 1):
            if i + j == p:
                continue
            gain = u if i + j < p else shift(u, carry, m)
            w = shift(h, gain, m), (i + j) % p
            expected[h, i].add(w)
            expected[w].add((h, i))
    for x in G:
        visible = {y for s in S if (y := add(x, s))[1]}
        if x[1]:
            check(len(visible) == p - 2 and visible == expected[x], "induced neighbors")
        else:
            check(len(visible) == p - 1, "omitted set")
    return expected


def cube():
    graph = layer((2,), 5, (1,), ((0,), (1,)))
    colors = {((h,), i): (h + i) % 2 for (h,), i in graph}
    check(all(colors[x] != colors[y] for x in graph for y in graph[x]), "cube bipartition")
    check(Counter(colors.values()) == {0: 4, 1: 4}, "cube parts")
    check(all(len(nbr) == 3 for nbr in graph.values()), "cube degrees")
    wrong = layer((2,), 5, (0,), ((0,), (1,)))
    check(any(colors[x] == colors[y] for x in wrong for y in wrong[x]), "bad carry")


def cross():
    # Exhaustively tile F_5^2 by five translates of the unit cross.
    cells = tuple(product(range(5), repeat=2))
    pieces = [(0, 0), (0, 1), (0, -1), (1, 0), (-1, 0)]
    piece = [{shift(x, e, (5, 5)) for e in pieces} for x in cells]
    found = set()
    for B in combinations(range(25), 5):
        if len(set().union(*(piece[i] for i in B))) == 25:
            found.add(frozenset(cells[i] for i in B))
    lines = {frozenset((x, (s*x + b) % 5) for x in range(5))
             for s in (2, -2) for b in range(5)}
    check(found == lines, "planar cross centers")
    return len(found)


def main():
    groups = [(m,) for m in range(1, 19)] + [(2, 2), (2, 3), (3, 3), (4, 2)]
    cases = [endpoint(m) for m in groups]
    print("Completions:", sum(x for x, _ in cases), "cyclic:", sum(y for _, y in cases))
    counts = Counter()
    for p in (3, 5, 7, 11):
        for m in ((1,), (2,), (3,), (2, 2)):
            H = elements(m)
            for carry, *u in product(H, repeat=(p - 1) // 2):
                layer(m, p, carry, [H[0]] + u)
                counts[p] += 1
    cube()
    print("Layer constructions:", dict(counts), "planar cross tilings:", cross())
    print("PASS")


if __name__ == "__main__":
    main()
