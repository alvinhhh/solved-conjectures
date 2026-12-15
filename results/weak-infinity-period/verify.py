"""Two finite computations of the weak infinity-catenary degree."""
from itertools import combinations
from math import gcd, lcm


def check(condition, case):
    if not condition:
        raise ValueError(case)


def fiber(a, n):
    if len(a) == 1:
        if n % a[0] == 0:
            yield (n // a[0],)
    else:
        for k in range(n // a[-1] + 1):
            for tail in fiber(a[:-1], n - k*a[-1]):
                yield tail + (k,)


def weight(u, v):
    overlap = max(map(min, u, v))
    return max(max(u) - overlap, max(v) - overlap)


def degree(vertices):
    # Prim's algorithm, retaining the largest edge in a minimum spanning tree.
    if not vertices:
        return 0
    costs = {v: weight(vertices[0], v) for v in vertices[1:]}
    bottleneck = 0
    while costs:
        x = min(costs, key=costs.get)
        bottleneck = max(bottleneck, costs.pop(x))
        for y in costs:
            costs[y] = min(costs[y], weight(x, y))
    return bottleneck


def cliques(vertices):
    # At threshold h, a factorization v belongs to clique (i,b)
    # precisely when max(v) - h <= b <= v[i].
    if len(vertices) < 2:
        return 0
    for h in range(max(map(max, vertices))+1):
        labels = {}
        parent = list(range(len(vertices)))

        def root(x):
            while x != parent[x]:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for j, v in enumerate(vertices):
            lo = max(max(v)-h, 0)
            for i, t in enumerate(v):
                for b in range(lo, t+1):
                    first = labels.setdefault((i, b), j)
                    parent[root(j)] = root(first)
        if len({root(j) for j in range(len(vertices))}) == 1:
            return h
    raise ValueError(vertices)


def gap(vertices):
    heights = sorted(set(map(max, vertices)))
    return max((y-x for x, y in zip(heights, heights[1:])), default=0)


def small():
    cases = 0
    for k in (1, 2, 3, 4):
        for a in combinations(range(2, 10), k):
            if gcd(*a) > 1 and k != 1:
                continue
            for n in range(36):
                v = list(fiber(a, n))
                c = degree(v)
                check(c == cliques(v) and c >= gap(v), (a, n, c))
                cases += 1
    print(f"Complete graph and clique computations agreed on {cases} fibers")
    v = list(fiber((2, 3, 5), 21))
    u, w = (3, 0, 3), (0, 2, 3)
    check(u in v and w in v and weight(u, w) == 0, v)
    check(weight((4, 0, 3), (1, 2, 3)) == 1, v)
    v = list(fiber((4, 6, 7, 9), 18))
    check((degree(v), gap(v)) == (2, 1), v)
    print("Weak degree 2 and maximum height gap 1 at 18 in <4,6,7,9>")


def large():
    # Test the implication strictly beyond the proved bound. The small
    # lists also cover redundant and repeated generators.
    count = 0
    for a in ((1, 1), (1, 2), (2, 3), (2, 2), (1, 1, 1)):
        A = sum(a)
        p = lcm(A, *a)
        start = A * (3*p + 2*p*A) + 1
        for n in range(start, start + p):
            c = cliques(list(fiber(a, n)))
            d = cliques(list(fiber(a, n+p)))
            check(d <= c, (a, n, c, d))
            count += 1
    print(f"Checked {count} transitions past the monotonicity bound")


if __name__ == "__main__":
    small()
    large()
