"""Finite checks for the edge-irregulator formula on 1 <= t < h/3.

Run with Python 3.9 or later. All comparisons use integers. The independent
reference calculation implements Theorem 1 and (24) of arXiv:2612.33060v1.
The smaller exhaustive search uses only necessary conditions on degree classes.
"""

from functools import lru_cache
from itertools import combinations, islice, product
from math import comb, isqrt
from typing import NamedTuple


class Plan(NamedTuple):
    edges: int
    sizes: tuple[int, int, int]  # U, V, W
    counts: tuple[int, int, int]  # UV, UW, VW


def check(condition, case, detail):
    if not condition:
        raise ValueError(f"{case}: {detail}")


def plan(h, t):
    case = (h, t)
    check(1 <= t and 3 * t < h, case, "outside the formula's range")
    D = h - t
    B = 2 * comb(h, 3) + (h - 1) * t
    M = t * D + (t - 1) * (2 * t - 1)
    z = 1 + isqrt(4 * M - 1)
    edges = (B + z - 3 * t + 3) // 2
    K = 2 * edges - B

    # K is the least integer of the required parity meeting the root bound.
    check((z - 1) ** 2 < 4 * M <= z ** 2, case, "root ceiling")
    check((K + 3 * t - 4) ** 2 < 4 * M <= (K + 3 * t - 2) ** 2,
          case, "parity rounding")
    b = (K - t + 2) // 4
    a = K - 2 * b
    sizes = (h - 2 - b, h - 1 - a, t + a + b)
    demand = []
    for i, s in enumerate(sizes, h - 2):
        check(0 <= s <= i, case, "class size")
        demand.append(s * (i - s))

    # Half the total demand counts each edge between classes once.
    total, odd = divmod(sum(demand), 2)
    check(not odd, case, "odd demand")
    counts = tuple(total - d for d in reversed(demand))
    for (s, r), count in zip(combinations(sizes, 2), counts):
        check(0 <= count <= s * r, case, "edge count outside pair capacity")
    internal = comb(h - 2, 3) + sum(comb(s, 2) for s in sizes)
    check(internal + sum(counts) == edges, case, "edge total")
    return Plan(edges, sizes, counts)


def partition_costs(limit):
    """Minimum sum of squared row lengths by weight q and area U."""
    costs = [{0: 0}]
    for q in range(1, limit + 1):
        row = {}
        a = 1
        while (weight := a * (a + 1) // 2) <= q:
            # Prepending a column shifts all other cells one place right.
            for area, cost in costs[q - weight].items():
                U = area + a
                value = cost + 2 * area + a
                if U not in row or value < row[U]:
                    row[U] = value
            a += 1
        costs.append(row)
    return costs


def reference_values(limit):
    """Yield edge minima, including the uniqueness correction of Theorem 1."""
    costs = partition_costs(limit)
    for t in range(1, (limit - 1) // 3 + 1):
        q = 0
        for h in range(3 * t + 1, limit + 1):
            # At fixed t the feasibility test only gets harder as h grows.
            while q <= h - t:
                feasible = [U for U, cost in costs[q].items()
                            if (t + U) ** 2 >= h * t + cost + q]
                if feasible:
                    break
                q += 1
            else:
                raise ValueError(f"{(h, t)}: no feasible partition")
            B = sum(i * (i - 1) for i in range(1, h)) + (h - 1) * t
            unique_single_row = min(feasible) == q
            slack = (t + q) ** 2 - h * t - q * q - q
            extra = (B + q) % 2 == 0 and unique_single_row and slack > 0
            yield h, t, (B + q + 1) // 2 + int(extra)


def possible_below(n, edges):
    """Could any class sizes pass the cut tests with fewer than edges deletions?"""
    classes = []

    @lru_cache(maxsize=None)
    def cheapest(d, remaining):
        # Ignoring all cuts, fill the cheapest remaining degree first.
        if not remaining:
            return 0
        size = min(remaining, d + 1)
        return d * size + cheapest(d + 1, remaining - size)

    def passes_cuts(total):
        # For each suffix of the degree classes, its demand is at most
        # twice its internal capacity across classes plus all other demand.
        vertices = demand = capacity = 0
        for size, need in reversed(classes):
            capacity += vertices * size
            vertices += size
            demand += need
            if demand > 2 * capacity + (total - demand):
                return False
        return True

    def visit(d, remaining, budget, total):
        if not remaining:
            return budget % 2 == 0 and passes_cuts(total)
        if d == n:
            return False
        for size in range(min(d + 1, remaining), -1, -1):
            rest = remaining - size
            left = budget - d * size
            if cheapest(d + 1, rest) > left:
                # Reducing this class moves another vertex to a higher degree.
                break
            need = size * (d + 1 - size)
            classes.append((size, need))
            if visit(d + 1, rest, left, total + need):
                return True
            classes.pop()
        return False

    return visit(0, n, 2 * (edges - 1), 0)


def verify_graph(h, t, p):
    """Build the deletion graph and count degrees in its complement directly."""
    case = (h, t)
    n = comb(h, 2) + t
    adj = [set() for _ in range(n)]

    def add(x, y):
        adj[x].add(y)
        adj[y].add(x)

    groups = []
    start = 0
    for size in (*range(1, h - 2), *p.sizes):
        group = range(start, start + size)
        groups.append(group)
        for x, y in combinations(group, 2):
            add(x, y)
        start += size
    check(start == n, case, "vertex count")
    pairs = list(combinations(groups[-3:], 2))
    for (first, second), count in zip(pairs, p.counts):
        for x, y in islice(product(first, second), count):
            add(x, y)

    def degree(x):
        return len(adj[x])

    for target, group in enumerate(groups):
        if not group:
            continue
        while True:
            x = max(group, key=degree)
            y = min(group, key=degree)
            if degree(x) == degree(y):
                break
            check(degree(y) < target < degree(x), case, "wrong mean degree")
            # Each transfer decreases the sum of squared degrees.
            z = min(adj[x] - adj[y] - {y})
            adj[x].remove(z)
            adj[z].remove(x)
            add(y, z)
        check(degree(x) == target, case, "wrong deletion degree")

    for (first, second), count in zip(pairs, p.counts):
        actual = sum(y in adj[x] for x in first for y in second)
        check(actual == count, case, "pair count changed")
    kept = [0] * n
    for x, y in combinations(range(n), 2):
        if y not in adj[x]:
            kept[x] += 1
            kept[y] += 1
    check(sum(kept) == n * (n - 1) - 2 * p.edges, case, "complement size")
    for x, y in combinations(range(n), 2):
        if kept[x] == kept[y]:
            check(y in adj[x], case, "equal-degree neighbors in complement")


def rounding_cases():
    # For t = 1, M = h - 1. Straddle both integer and half-integer roots
    # including scales beyond the precision of floating-point arithmetic.
    for x in (3, 4, 10**20, 10**60 + 1):
        for center in (x * x, x * (x + 1)):
            for delta in (-1, 0, 1):
                yield center + delta + 1, 1
    for t in (10**18, 10**18 + 1):
        for delta in (1, 2, 3, 4):
            yield 3 * t + delta, t


def main():
    compared = constructed = boundary = 0
    for h, t, expected in reference_values(220):
        p = plan(h, t)
        check(p.edges == expected, (h, t), f"{p.edges} != {expected}")
        compared += 1
        if h <= 23:
            verify_graph(h, t, p)
            n = comb(h, 2) + t
            check(not possible_below(n, p.edges), (h, t), "lower bound failed")
            check(possible_below(n, p.edges + 1), (h, t), "missed witness")
            constructed += 1
    for h, t in rounding_cases():
        plan(h, t)
        boundary += 1
    check((compared, constructed, boundary) == (7957, 77, 32),
          "coverage", "unexpected number of cases")
    print(f"Passed {compared} reference comparisons, {constructed} graph and "
          f"lower-bound checks, {boundary} boundary checks.")


if __name__ == "__main__":
    main()
