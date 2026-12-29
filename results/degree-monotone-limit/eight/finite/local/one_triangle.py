"""Small local checks for the single high triangle. No graph classification."""
from itertools import product


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def inputs(m, shared):
    # Cubics are numbered from 1 to m. Low labels are 0 and optionally m+1.
    adj = {i: set() for i in range(m + 2)}
    for u, v in [(0, 1), (m, 0 if shared else m+1)] + [
            (i, i+1) for i in range(1, m)]:
        adj[u].add(v)
        adj[v].add(u)
    paths = {i: [] for i in range(1, m+1)}

    def extend(path):
        u = path[-1]
        if u in paths:
            paths[u].append(path)
        for v in adj[u]:
            if v in paths and v not in path:
                extend(path + (v,))

    for i in adj:
        extend((i,))
    supplies = {i for i in paths if max(map(len, paths[i])) == 4}
    require(supplies == ({1, 3} if m == 3 else {2, 3}), (m, shared, supplies))
    for v in supplies:
        for path in paths[v]:
            if len(path) == 4:
                require(supplies.issubset(path), (m, shared, path))


def assignments(k):
    # Each component can send its two suppliers to triangle vertices 0,1,2
    # or elsewhere (-1). Avoidance tests only at suppliers are necessary.
    count = 0
    for dest in product(range(-1, 3), repeat=2*k):
        if not all(1 <= dest.count(u) <= 2 for u in range(3)):
            continue
        if all(any(i//2 != j//2 and w == other for j, other in enumerate(dest))
               for i, u in enumerate(dest) if u >= 0
               for w in range(3) if w != u):
            count += 1
    return count


def minimum_positions():
    # To check the minimum up through 12, bound each variable by its
    # individual contribution to the number of positions.
    best = 13
    for t, p, a, y, E, z in product(range(5), range(4), range(7),
                                    range(7), range(13), range(13)):
        if t+p < 3 or 3*t+6*p+2*a > 3*z+E:
            continue
        best = min(best, 3*t+4*p+2*a+2*y+E+z)
    return best


for n, e in [(40, 58), (47, 68)]:
    require(7*e-10*n == 6, (n, e))
for m, shared in product((3, 4), (False, True)):
    inputs(m, shared)
max_cross = max(c for c in range(7) if c + (c+1)//2 + 3 <= 6)
require(max_cross == 2, max_cross)
counts = [assignments(k) for k in (1, 2, 3)]
require(counts[:2] == [0, 0] and counts[2] > 0, counts)
minimum = minimum_positions()
require(minimum == 12, minimum)
print("OK: both sizes, four path cases, max cross count", max_cross,
      "assignments for 1/2/3 components", counts, "minimum positions", minimum)
