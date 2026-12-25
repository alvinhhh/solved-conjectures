"""Check the sum, sharpness and uniqueness directly from the definition.

Each edge mask occurs once. For each clique C the isolating set D must
intersect the closed neighborhood of C. This is a hitting-set computation,
independent of the deletion argument. Requires Python 3.10 or later.
"""
from itertools import combinations
from math import comb, factorial


def require(condition, witness):
    if not condition:
        raise ValueError(witness)


def check(n):
    edges = list(combinations(range(n), 2))
    subsets = sorted(range(1 << n), key=int.bit_count)
    members = {s: [i for i in range(n) if s >> i & 1] for s in subsets}
    counts = {}
    for graph in range(1 << len(edges)):
        closed = [1 << i for i in range(n)]
        for bit, (i, j) in enumerate(edges):
            if graph >> bit & 1:
                closed[i] |= 1 << j
                closed[j] |= 1 << i

        obligations = [set() for _ in range(n)]
        for c in subsets[1:]:
            if all(c & ~closed[i] == 0 for i in members[c]):
                neighborhood = 0
                for i in members[c]:
                    neighborhood |= closed[i]
                obligations[c.bit_count()-1].add(neighborhood)

        values = tuple(next(d.bit_count() for d in subsets if all(
            d & mask for mask in level)) for level in obligations)
        require(sum(values) <= n, (n, graph, values))
        # A graph is a union of cliques exactly when adjacent vertices
        # have identical closed neighborhoods.
        cluster = all(closed[i] == closed[j] for i, j in edges if closed[i] >> j & 1)
        require(cluster == (sum(values) == n), (n, graph, values, cluster))
        if cluster:
            counts[values] = counts.get(values, 0) + 1

    # For each partition, count labelings of its disjoint union of cliques.
    # The (i-1)st difference specifies the number of components of size i.
    expected = {}
    for rows in partitions(n, n):
        a = rows + (0,) * (n - len(rows))
        aut = 1
        for i, (x, y) in enumerate(zip(a, a[1:] + (0,)), 1):
            aut *= factorial(i)**(x-y) * factorial(x-y)
        expected[a] = factorial(n) // aut
    require(counts == expected, (n, counts, expected))
    size = 1 << comb(n, 2)
    print(n, size, sum(counts.values()), len(counts))
    return size


def partitions(n, bound):
    if n == 0:
        yield ()
    for j in range(1, min(n, bound)+1):
        for tail in partitions(n-j, j):
            yield (j,) + tail


if __name__ == "__main__":
    print("vertices graphs equality_graphs equality_sequences")
    total = sum(check(n) for n in range(7))
    require(total == 33868, total)
