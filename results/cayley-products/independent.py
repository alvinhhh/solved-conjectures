"""Exact finite checks for induced 3 by s grids in abelian Cayley graphs."""

from collections import Counter
from itertools import combinations, product
from math import comb, gcd, prod


# Invariant factors for each possible order.
GROUPS = {
    12: [(12,), (2, 6)], 13: [(13,)], 14: [(14,)], 15: [(15,)],
    19: [(19,)], 23: [(23,)], 27: [(27,), (3, 9), (3, 3, 3)],
}


def cases():
    for s in range(3, 7):
        for n in range(3 * s, 4 * s + 4):
            for d in (range(4, n) if s == 3 else (6,)):
                if d * n % 2 == 0 and d * (6 * s - n) <= 10 * s - 6:
                    for factors in GROUPS[n]:
                        if prod(factors) != n:
                            raise ValueError("wrong group order", n, factors)
                        yield factors, s, d


def group(factors):
    # Lexicographic indices give zero index 0 and usual residues for cyclic groups.
    points = list(product(*(range(m) for m in factors)))
    index = {x: i for i, x in enumerate(points)}
    add = [[index[tuple((a + b) % m for a, b, m in zip(x, y, factors))]
            for y in points] for x in points]
    neg = [row.index(0) for row in add]
    return add, neg


def connections(orbits, need):
    if need == 0:
        yield frozenset()
    elif orbits and 0 < need <= 2 * len(orbits):
        head, *tail = orbits
        yield from connections(tail, need)
        for rest in connections(tail, need - len(head)):
            yield head | rest


def grids(adj, s):
    # blocked contains all closed neighborhoods strictly before the last column.
    closed = [row | {i} for i, row in enumerate(adj)]

    def extend(columns, blocked):
        if len(columns) == s:
            yield columns
            return
        a, b, c = columns[-1]
        top = adj[a] - (blocked | closed[b] | closed[c])
        mid = adj[b] - (blocked | closed[a] | closed[c])
        bot = adj[c] - (blocked | closed[a] | closed[b])
        older = blocked | closed[a] | closed[b] | closed[c]
        for y in mid:
            for x, z in product(top & adj[y], bot & adj[y]):
                if z not in closed[x]:
                    yield from extend(columns + ((x, y, z),), older)

    for b in adj[0]:
        for c in adj[b] - closed[0]:
            yield from extend(((0, b, c),), frozenset())


def check_leaf(columns, s, steps, add, neg):
    labels = {(i, j): x for j, col in enumerate(columns) for i, x in enumerate(col)}
    if labels.keys() != set(product(range(3), range(s))) or labels[0, 0] != 0:
        raise ValueError("wrong grid domain or corner", columns)
    if len(set(labels.values())) != 3 * s:
        raise ValueError("repeated label", columns)
    for (i, j), (k, l) in combinations(labels, 2):
        delta = add[neg[labels[i, j]]][labels[k, l]]
        if (delta in steps) != (abs(i - k) + abs(j - l) == 1):
            raise ValueError("wrong adjacency", columns, (i, j), (k, l))


def affine_squares():
    # Apply units, reflections with the corner reset to zero, and axis exchange.
    maps = set()
    for u in range(1, 15):
        if gcd(u, 15) != 1:
            continue
        steps = frozenset(t * u % 15 for t in (1, -1, 4, -4))
        for a, b in ((u, 4 * u), (4 * u, u)):
            for p, q in product((-1, 1), repeat=2):
                cols = tuple(tuple((p * a * i + q * b * j) % 15 for i in range(3))
                             for j in range(3))
                maps.add(((15,), 3, steps, cols))
    return Counter(maps)


def main():
    found = Counter()
    rows = total = 0
    print("factors s d sets embeddings")
    for factors, s, d in cases():
        add, neg = group(factors)
        orbits = [frozenset((x, y)) for x, y in enumerate(neg) if 0 < x <= y]
        singles = sum(len(o) == 1 for o in orbits)
        pairs = len(orbits) - singles
        expected = sum(comb(pairs, k) * comb(singles, d - 2 * k)
                       for k in range(d // 2 + 1))
        seen = set()
        count = 0
        for steps in connections(orbits, d):
            if (steps in seen or len(steps) != d or 0 in steps
                    or {neg[x] for x in steps} != steps):
                raise ValueError("bad or duplicate connection set", factors, steps)
            seen.add(steps)
            adj = [frozenset(row[t] for t in steps) for row in add]
            for columns in grids(adj, s):
                check_leaf(columns, s, steps, add, neg)
                found[factors, s, steps, columns] += 1
                count += 1
        if len(seen) != expected:
            raise ValueError("missing connection sets", factors, s, d)
        print(",".join(map(str, factors)), s, d, len(seen), count)
        rows += 1
        total += len(seen)
    target = affine_squares()
    if found != target:
        raise ValueError("extra and missing maps", found - target, target - found)
    if (rows, total, found.total()) != (14, 1291, 16):
        raise ValueError("unexpected totals", rows, total, found.total())
    by_set = Counter(tuple(sorted(steps)) for _, _, steps, _ in found)
    for steps, count in sorted(by_set.items()):
        print("Z/15", steps, count, "affine maps")
    print("PASS", rows, "cases,", total, "sets,", found.total(), "embeddings")


if __name__ == "__main__":
    main()
