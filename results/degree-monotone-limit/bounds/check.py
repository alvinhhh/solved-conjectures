"""Direct finite checks of the two degree-monotone saturation constructions."""
from collections import defaultdict
from itertools import combinations

def block(t=None):
    g = defaultdict(set)

    def join(x, y):
        g[x].add(y)
        g[y].add(x)

    def subdivide(order):
        for x, y in zip(order, order[1:] + order[:1]):
            join(('a', x), ('b', x))
            join(('b', x), ('a', y))

    if t is None:
        for i in range(2):
            for x, y in combinations(range(4), 2):
                join(('c', (i, x)), ('c', (i, y)))
        subdivide([(i, j) for j in range(4) for i in range(2)])
    else:
        for j in range(t):
            for i in range(5):
                join(('c', (i, j)), ('c', (i, (j+1) % t)))
                join(('c', (i, j)), ('h', j))
            subdivide([(i, j) for i in range(5)])
    for kind, x in list(g):
        if kind == 'a':
            join(('a', x), ('c', x))
    return g

def verify(t):
    g = block(t)
    q = 6 if t is None else t + 3
    d = {x: len(g[x]) for x in g}

    def walk(v, seen, remaining, backwards=False):
        return remaining == 1 or any(
            u not in seen and (d[u] <= d[v] if backwards else d[u] >= d[v])
            and walk(u, seen | {u}, remaining - 1, backwards)
            for u in g[v]
        )

    def forbidden():
        return any(walk(v, {v}, q+1) for v in g)

    if not (not forbidden()):
        raise AssertionError('check.py failed at check 48')
    for x in g:
        d[x] += 1
        if not (walk(x, {x}, q, True) or forbidden()):
            raise AssertionError(x)
        d[x] -= 1
    checked = 0
    for x, y in combinations(g, 2):
        if y in g[x]:
            continue
        g[x].add(y)
        g[y].add(x)
        d[x] += 1
        d[y] += 1
        if not (forbidden()):
            raise AssertionError((x, y))
        g[x].remove(y)
        g[y].remove(x)
        d[x] -= 1
        d[y] -= 1
        checked += 1
    print(f"k={q+1} n={len(g)} m={sum(d.values())//2} nonedges={checked} ready=yes")

if __name__ == '__main__':
    for t in (None, 3, 4, 5):
        verify(t)
