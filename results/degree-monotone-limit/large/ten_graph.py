"""A finite, unlifted order-ten example with an all-nonedges certificate.

Standard library only. Every tested path is checked with the updated degrees.
For a pair outside the designated endpoint's witness, the final extension or
the unchanged path is justified by the universal test in verify().
"""
from collections import Counter
from math import comb


def check(ok, *why):
    if not ok:
        raise ValueError(why)


def graph():
    adj = []

    def vertex(*neighbors):
        i = len(adj)
        adj.append([])
        for v in neighbors:
            link(i, v)
        return i

    def link(i, j):
        check(i != j and j not in adj[i] and i not in adj[j], i, j)
        adj[i].append(j)
        adj[j].append(i)

    def path(n):
        result = [vertex()]
        for _ in range(1, n):
            result.append(vertex(result[-1]))
        return result

    rows = [path(6) for _ in range(60)]
    for i in range(60):
        link(vertex(rows[i][0]), vertex(rows[(i+1) % 60][5]))
    short, long, internal = [], [], []

    def weak(v):
        short.extend((vertex(v), vertex(v)))

    for i in range(60):
        weak(vertex(rows[i][0], rows[(i+2) % 60][5]))
    cycles = [path(8) for _ in range(15)]
    for c in cycles:
        link(c[7], c[0])
    for i in range(60):
        for j in range(2):
            c = cycles[(i+j) % 15][2*(i//15)+j]
            weak(vertex(rows[i][1+3*j], c))

    centers = [vertex() for _ in range(40)]
    for i in range(60):
        weak(vertex(rows[i][2], centers[i % 20]))
        weak(vertex(rows[i][3], centers[20+(i+i//20) % 20]))

    pairs = []
    for _ in range(400):
        root = path(2)
        parents = [vertex(root[j//2]) for j in range(4)]
        internal.append(parents + root)
        ys, zs = [], []
        for j in range(8):
            end = vertex(parents[j//2])
            if j in (0, 4, 6):
                ys.append(vertex(end))
            else:
                zs.append(vertex(end))
            zs.extend((vertex(end), vertex(end)))
        pairs.append(ys)
        long.append(zs)
    for i, group in enumerate(pairs):
        for j, y in enumerate(group):
            if i < 200:
                link(y, pairs[i+200][j])
            vertex(y, short[(3*i+j) % 600])
    for i in range(400):
        for j in range(21):
            vertex(long[i][j], long[(i+1) % 400][j])
    hubs = [vertex() for _ in range(488)]
    ports = [t[j] for j in range(4) for t in internal]
    ports.extend(centers)
    ports.extend(t[j] for j in (4, 5) for t in internal)
    for i, v in enumerate(ports):
        link(v, hubs[i % 488])
    return [tuple(sorted(n)) for n in adj]


def old_longest(adj, deg):
    """Enumerate increasing paths. A visit to ten distinct vertices is fatal."""
    def go(p):
        if len(p) >= 10:
            raise ValueError(("old path", p))
        v = p[-1]
        best = len(p)
        for u in adj[v]:
            if deg[v] <= deg[u] and u not in p:
                best = max(best, go(p+(u,)))
        return best

    return max(go((v,)) for v in range(len(adj)))


def search(adj, deg, x, y=None):
    """Try prefixes into a changed vertex, longest first, with disjoint suffixes."""
    def extend(p):
        if len(p) == 10:
            return p
        v = p[-1]
        for u in adj[v]:
            if deg[v] <= deg[u] and u not in p:
                ans = extend(p+(u,))
                if ans:
                    return ans
        return None

    def back(p):
        if len(p) == 10 or (y is None and len(p) == 9):
            return p
        v = p[0]
        for u in adj[v]:
            if deg[u] <= deg[v] and u not in p:
                ans = back((u,)+p)
                if ans:
                    return ans
        return extend(p)

    deg[x] += 1
    if y is not None:
        deg[y] += 1
        adj[x] += (y,)
        adj[y] += (x,)
    try:
        ans = back((x,))
        if not ans and y is not None:
            ans = back((y,))
        return ans
    finally:
        deg[x] -= 1
        if y is not None:
            deg[y] -= 1
            adj[x] = adj[x][:-1]
            adj[y] = adj[y][:-1]


def validate(adj, p, x, y=None):
    """Recompute all changed labels and edges from the unchanged graph."""
    check(p, "missing witness", x, y)
    check(len(p) == 10 or (y is None and len(p) == 9 and p[-1] == x), p, x, y)
    check(len(set(p)) == len(p), "repetition", p)
    check(x in p or (y is not None and y in p), "unchanged", p)
    labels = [len(adj[u]) + (u == x or u == y) for u in p]
    check(labels == sorted(labels), "labels", p, labels)
    for u, v in zip(p, p[1:]):
        check(v in adj[u] or (y is not None and {x,y} == {u,v}), "edge", p, u, v)


def verify(adj):
    n = len(adj)
    deg = list(map(len, adj))
    for x, neighbors in enumerate(adj):
        check(len(set(neighbors)) == len(neighbors) and x not in neighbors, x)
        for y in neighbors:
            check(0 <= y < n and x in adj[y], x, y)
    check(Counter(deg) == {2:9720, 3:10680, 4:5940, 5:488}, "counts")
    e = sum(deg)//2
    check((n,e) == (26828,38840) and 6707*e == 9710*n, n, e)
    print("order", n, "edges", e)
    print("old maximum", old_longest(adj,deg))
    key = lambda u: (deg[u],u)
    order = sorted(range(n), key=key)
    remaining, exceptional, ready = 0, 0, Counter()
    for i, x in enumerate(order):
        p = search(adj,deg,x)
        validate(adj,p,x)
        ready[len(p)] += 1
        # Orient every missing pair by increasing key. For every later nonneighbor y
        # outside p, a length-ten p remains valid when y is raised. For a length-nine
        # p ending in x, append y. It is fresh, xy is new, and d(x)+1 <= d(y)+1.
        # Only the following later nonneighbors within p need their own witnesses.
        affected = [y for y in p if key(x) < key(y) and y not in adj[x]]
        for y in affected:
            q = search(adj,deg,x,y)
            validate(adj,q,x,y)
        later = n-i-1-sum(key(x) < key(y) for y in adj[x])
        check(later >= len(affected), x)
        remaining += later-len(affected)
        exceptional += len(affected)
    check(remaining+exceptional == comb(n,2)-e, "exhaustion")
    check(deg == list(map(len,adj)), "graph restoration")
    print("single raises", sum(ready.values()), "ending nine", ready[9], "ten", ready[10])
    print("outside witness", remaining, "explicit insertions", exceptional)
    print("all insertions", remaining+exceptional)


if __name__ == "__main__":
    verify(graph())
