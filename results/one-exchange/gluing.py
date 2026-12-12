"""Small distance-table checks for the deterministic replacement argument.

Each update is compared with independent all-pairs shortest paths.
These examples test the metric lemmas, not the large existence estimates.
"""
from collections import Counter
from itertools import combinations


def require(condition, name):
    if not condition:
        raise ValueError(name)


def separated(n, L):
    return [[0 if x == y else L for y in range(n)] for x in range(n)]


def path(n):
    return [[abs(x-y) for y in range(n)] for x in range(n)]


def unique(d, group, R):
    for row in d:
        short = [row[x] for x in group]
        if min(short) <= R and short.count(min(short)) != 1:
            return False
    return True


def floyd(d, label, e):
    candidate = [r.copy() for r in d]
    for i, a in enumerate(label):
        for j, b in enumerate(label):
            candidate[a][b] = min(d[a][b], e[i][j])
    for k, row in enumerate(candidate):
        for r in candidate:
            for j, x in enumerate(row):
                r[j] = min(r[j], r[k]+x)
    return candidate


def join(d, label, e):
    out = []
    for x, row in enumerate(d):
        to = [min(row[a]+e[i][j] for i, a in enumerate(label)) for j in range(len(e))]
        out.append([min(old, min(to[j]+d[b][y] for j, b in enumerate(label)))
                    for y, old in enumerate(row)])
    require(out == floyd(d, label, e), "distance table")
    require([[out[i][j] for j in label] for i in label] == e, "copy isometry")
    return out


def trial(R, counts):
    h, L = 2*R+3, 2*R+2
    m = 2*h
    d = separated(m, L)
    nb = [{x} for x in range(m)]
    edges = []
    for offset in (0, h):
        for i in range(h):
            a, b = offset+i, offset+(i+1) % h
            require(d[a][b] == L, "portal separation")
            d = join(d, (a, b), path(2))
            edges.append((a, b))
            nb[a].add(b)
            nb[b].add(a)
            for pair in edges:
                require(unique(d, pair, R), "old and new minima")
            for x, row in enumerate(d):
                for y, z in enumerate(row):
                    if 0 < z < L:
                        require(any(d[t][y] < z for t in nb[x]), "local descent")
            counts["edges"] += 1
    for A in combinations(range(m), h):
        require(any(x in A and y in A for x, y in edges), "unhit half")
        counts["halves"] += 1
    L2 = L+2*R+1
    domain = 2*m-1
    big = separated(domain, L2)
    for J in (range(m), range(m-1, domain)):
        require(all(big[x][y] == L2 for x, y in combinations(J, 2)), "nested separation")
        big = join(big, J, d)
    for J in (range(m), range(m-1, domain)):
        require(unique(big, J, R), "nearest child")
        for x, y in edges:
            require(unique(big, (J[x], J[y]), R), "nearest descendant")
            counts["nested_edges"] += 1
    # Separation cannot simply be omitted. On the length-2R path,
    # adding a unit shortcut between endpoints creates a tie at radius R.
    old = path(2*R+1)
    Q = [2*R-1, 2*R]
    require(unique(old, Q, R), "negative-control premise")
    new = join(old, (0, 2*R), path(2))
    require(new[R-1][Q[0]] == new[R-1][Q[1]] == R, "tie at R")
    require(not unique(new, Q, R), "missing separation")
    counts["negative_controls"] += 1


if __name__ == "__main__":
    counts = Counter()
    for R in (2, 3):
        trial(R, counts)
    print(dict(sorted(counts.items())))
