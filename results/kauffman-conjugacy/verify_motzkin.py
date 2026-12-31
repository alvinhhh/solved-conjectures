"""Exact small Motzkin cyclic shift graphs. Python 3.10+, standard library.

A diagram stores its two row sizes and a tuple of mates in left-to-right
order on each row, upper row first. Singletons are their own mates.
"""
from collections import defaultdict
from math import comb

def check(p, *context):
    if not p:
        raise ValueError(context)


def cat(n):
    return comb(2*n, n)//(n+1)


def completions(n, partial):
    if not partial:
        return cat(n//2) if n % 2 == 0 else 0
    return sum(comb(n, 2*i)*cat(i) for i in range(n//2+1))


def matchings(row, partial):
    if not row:
        yield ()
        return
    x = row[0]
    if partial:
        for rest in matchings(row[1:], partial):
            yield ((x, x),) + rest
    for j in range(1, len(row), 1 if partial else 2):
        for a in matchings(row[1:j], partial):
            for b in matchings(row[j+1:], partial):
                yield ((x, row[j]),) + a + b


def rect(a, b, edges):
    mates = [-1]*(a+b)
    for i, j in edges:
        check(mates[i] == mates[j] == -1)
        mates[i] = j
        mates[j] = i
    check(-1 not in mates)
    return a, b, tuple(mates)


def diagrams(n, partial=False):
    row = tuple(range(n)) + tuple(reversed(range(n, 2*n)))
    ds = [rect(n, n, pairs) for pairs in matchings(row, partial)]
    check(len(set(ds)) == len(ds) == completions(2*n, partial))
    return ds


def identity(n):
    return rect(n, n, ((i, n+i) for i in range(n)))


def rank(x):
    a, _, m = x
    return sum(j >= a for j in m[:a])


def stack(x, y):
    a, b, m = x
    r, c, h = y
    check(r == b)
    # Outer degrees are at most one and internal degrees at most two.
    live = set(range(a+b+c))
    out = [-1]*(a+c)
    circles = 0
    while live:
        todo = [live.pop()]
        tips = []
        while todo:
            i = todo.pop()
            if i < a:
                tips.append(i)
            if i >= a+b:
                tips.append(i-b)
            if i < a+b and m[i] in live:
                live.remove(m[i])
                todo.append(m[i])
            if i >= a and a+h[i-a] in live:
                live.remove(a+h[i-a])
                todo.append(a+h[i-a])
        if tips:
            check(len(tips) <= 2)
            i, j = tips[0], tips[-1]
            out[i], out[j] = j, i
        else:
            circles += 1
    check(-1 not in out)
    return (a, c, tuple(out)), circles


def table(ds):
    index = {x: i for i, x in enumerate(ds)}
    def mul(x, y):
        z, loops = stack(x, y)
        return index[z], loops
    return [[mul(x, y) for y in ds] for x in ds]


def diameter(nodes, graph):
    greatest = 0
    for x in nodes:
        seen = {x}
        front = {x}
        dist = 0
        while front:
            more = set()
            for u in front:
                more.update(graph[u])
            front = more - seen
            if front:
                dist += 1
                seen.update(front)
        check(seen == nodes, "component", x)
        greatest = max(greatest, dist)
    return greatest


def predicted(n, s):
    if s == 0:
        return 0 if n < 2 else n
    return n-s + (max(0, (n-s)//4 - 1) if s > 1 else 0)


def graphs():
    for n in range(5):
        ds = diagrams(n, partial=True)
        tab = table(ds)
        graph = [set() for _ in ds]
        groups = defaultdict(set)
        for i in range(len(ds)):
            k = i
            for _ in range(n):
                k = tab[k][i][0]
            check(k == tab[k][i][0], "stabilization", n, i)
            groups[rank(ds[k])].add(i)
            for j in range(len(ds)):
                # Forget every interior component in each of the two products.
                a = tab[i][j][0]
                b = tab[j][i][0]
                graph[a].add(b)
        check(set(groups) == set(range(n+1)), n, "stable rank")
        result = []
        for s in range(n+1):
            nodes = groups[s]
            check(all(graph[i] <= nodes for i in nodes), "rank changes", n, s)
            d = diameter(nodes, graph)
            check(d == predicted(n, s), n, s, d, predicted(n, s))
            result.append(d)
        print(f"n={n} diagrams={len(ds)} products={len(ds)**2} diameters={result}")


def fold(k):
    # Double each strand, reversing the order of the two copies at a hook.
    n = 4*k + 2
    edges = [(0, 3), (1, 2), (2*n-4, 2*n-1), (2*n-3, 2*n-2)]
    edges.extend((i, n+i-4) for i in range(4, n))
    return rect(n, n, edges)


def witnesses():
    for k in range(1, 10):
        n = 4*k + 2
        y = fold(k)
        shift = [(0, n), (n-1, 2*n-1), (n-2, n-2), (n+1, n+1)]
        shift.extend((i, n+i+1) for i in range(1, n-2))
        for diagram in (y, rect(n, n, shift)):
            # A noncrossing matching has properly nested pairs in boundary order.
            opened = []
            seen = set()
            for i in list(range(n)) + list(reversed(range(n, 2*n))):
                j = diagram[2][i]
                if i != j:
                    if j in seen:
                        check(opened and opened.pop() == j, n, "crossing")
                    else:
                        seen.add(i)
                        opened.append(i)
            check(not opened, n)
            power = diagram
            for _ in range(n):
                power, _ = stack(power, diagram)
            check(rank(power) == 2 and power == stack(power, diagram)[0], n)
    print("Shift and cable endpoints for k=1..9 are planar of stable rank 2.")


if __name__ == "__main__":
    graphs()
    witnesses()
