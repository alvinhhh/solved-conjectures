"""Verify the last support gap by two exact, independent enumerations."""
from heapq import heappop, heappush
from itertools import combinations
from math import gcd

G = (128, 192, 224, 264, 272, 290, 324, 847)
X = 2541
M = 8196
W = M + G[0]


def check(statement, data):
    if not statement:
        raise ArithmeticError(data)


def factorizations(gens, n):
    if len(gens) == 1:
        q, r = divmod(n, gens[0])
        if not r:
            yield (q,)
        return
    a = gens[-1]
    for count in range(n // a + 1):
        for prefix in factorizations(gens[:-1], n - a * count):
            yield prefix + (count,)


def insert_generators():
    """Support sizes by sum. Extend by zero, exactly one, or more copies."""
    sizes = [set() for _ in range(W)]
    sizes[0].add(0)
    for a in reversed(G):
        positive = [set() for _ in range(W)]
        for n in range(a, W):
            positive[n].update(positive[n-a])
            positive[n].update(j + 1 for j in sizes[n-a])
        for n in range(a, W):
            sizes[n].update(positive[n])
    return sizes, positive


def least_with_support(atoms):
    """Start with one of each atom and minimize the total in each residue."""
    step, start = min(atoms), sum(atoms)
    first = {start % step: start}
    queue = [(start, start % step)]
    while queue:
        n, r = heappop(queue)
        if first[r] != n:
            continue
        for a in atoms:
            x = n + a
            t = x % step
            if t not in first or x < first[t]:
                first[t] = x
                heappush(queue, (x, t))
    # Edge inequalities certify the lower bounds. Every finite label traces
    # back through decreasing equalities to the initial positive vector.
    for r, n in first.items():
        check(n % step == r and n >= start, (atoms, r, n))
        check(all(first[(r+a) % step] <= n+a for a in atoms), (atoms, r))
        check(n == start or any(first.get((r-a) % step) == n-a for a in atoms),
              (atoms, n))
    return first.values()


def from_supports():
    sizes = [set() for _ in range(W)]
    sizes[0].add(0)
    anchored = [set() for _ in range(W)]
    for k in range(1, len(G)+1):
        for atoms in combinations(G, k):
            for start in least_with_support(atoms):
                for n in range(start, W, min(atoms)):
                    sizes[n].add(k)
                    if G[0] in atoms:
                        anchored[n].add(k)
    return sizes, anchored


def main():
    check(gcd(*G) == 1 and len(G) == len(set(G)) and min(G) > 0, G)
    for i, a in enumerate(G):
        others = G[:i] + G[i+1:]
        check(next(factorizations(others, a), None) is None, a)
    vectors = sorted(factorizations(G, X))
    check(vectors == [(0, 0, 0, 0, 0, 0, 0, 3),
                      (0, 0, 0, 1, 3, 1, 1, 1),
                      (1, 1, 1, 1, 1, 1, 1, 1)], vectors)
    sizes, positive = insert_generators()
    sizes2, positive2 = from_supports()
    for n in range(W):
        check(sizes[n] == sizes2[n] and positive[n] == positive2[n], n)
    check(sizes[X] == {1, 5, 8}, sizes[X])
    print("Support sizes at 2541", sorted(sizes[X]))
    last = []
    intersections = []
    for j in range(1, len(G)-2):
        pair = [n for n, row in enumerate(sizes) if {j, j+3} <= row]
        missing = [n for n in pair if not ({j+1, j+2} & sizes[n])]
        last.append(max(missing))
        intersections.append(sum(X < n < M for n in pair))
    check(last == [1694, 1822, 1987, 2277, 2541], last)
    check(intersections == [152, 2812, 5360, 5541, 4509], intersections)
    print("Last gap of three by lower endpoint", last)
    print("Endpoint pairs strictly between 2541 and 8196", intersections)
    for n in range(M, W):
        check({3, 5, 7} <= positive[n], n)
    print("All 128 residue classes have sizes 3, 5 and 7 using 128")
    print("Both methods agree on all", W, "values, including the positive-128 rows")


if __name__ == "__main__":
    main()
