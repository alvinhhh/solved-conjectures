"""Small exact tests of the directed hitting time extrema. Python 3.10+, standard library."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations, product, chain
from math import comb


def require(ok, *why):
    if not ok:
        raise AssertionError(why)


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        require(0 <= u < n and 0 <= v < n and u != v and v not in adj[u], u, v)
        adj[u].add(v)
        adj[v].add(u)
    return tuple(map(frozenset, adj))


def edge_list(g):
    return [(u, v) for u, ws in enumerate(g) for v in ws if u < v]


def key(g):
    # Canonicalize within degree classes only.
    groups = defaultdict(list)
    for i, a in enumerate(g):
        groups[len(a)].append(i)
    best = None
    for blocks in product(*(permutations(groups[d]) for d in sorted(groups))):
        order = list(chain.from_iterable(blocks))
        bit = 0
        for j, v in enumerate(order):
            for w in order[:j]:
                bit = (bit << 1) | (w in g[v])
        if best is None or bit < best:
            best = bit
    return best


def connected(max_n):
    # Every connected graph has a spanning tree. Delete a leaf of that tree
    # and the other vertices still induce a connected graph.
    old = [graph(1, [])]
    for n in range(2, max_n+1):
        fresh = {}
        for g in old:
            edges = edge_list(g)
            for mask in range(1, 1 << (n-1)):
                h = graph(n, edges+[(i, n-1) for i in range(n-1) if mask >> i & 1])
                fresh.setdefault(key(h), h)
        yield from fresh.values()
        old = list(fresh.values())


def times(g):
    # Invert L+J once, where J has all entries 1. Column y has RHS d-2m e_y.
    n = len(g)
    d = list(map(len, g))
    twice = sum(d)
    r = range(n)
    a = [[Q(1 + d[i]*(i==j) - (j in g[i])) for j in r] +
         [Q(i==j) for j in r] for i in r]
    for i in r:
        pivot = a[i][i]
        require(pivot > 0)
        a[i] = [v/pivot for v in a[i]]
        for j in r:
            if i != j and (c := a[j][i]):
                a[j] = [u-c*v for u, v in zip(a[j], a[i])]
    inv = [row[n:] for row in a]
    w = [sum(x*y for x, y in zip(row, d)) for row in inv]
    h = [[w[x]-w[y]+twice*(inv[y][y]-inv[x][y]) for y in r] for x in r]
    for x, hx in enumerate(h):
        for y, val in enumerate(hx):
            if x == y:
                require(val == 0)
            else:
                require(val >= 1 and val*d[x] == d[x]+sum(h[z][y] for z in g[x]), x, y)
    return h


def params(n, m):
    t = 2
    k = m-n+1
    while comb(t, 2) <= k:
        t += 1
    r = k-comb(t-1, 2)+1
    ell = n-t-1
    require(1 <= r < t and m == comb(t, 2)+r+ell)
    return t, r, ell


def maximum(n, m):
    t, r, ell = params(n, m)
    if ell < 0:
        return n-1
    return ell*(2*m-ell) + 1 + Q(t*t-1, r)


def ordered_shape(g, x, y):
    if x == y:
        return False
    t, r, ell = params(len(g), len(edge_list(g)))
    if ell < 0:
        return True
    left = set(range(len(g)))
    for _ in range(ell):
        nb = g[y] & left
        if len(nb) != 1 or x == y:
            return False
        left.remove(y)
        y, = nb
    left.remove(y)
    return (x in left and x not in g[y] and len(left & g[y]) == r and
            all(len(g[i] & left) == t-1 for i in left))


def matched_star(g):
    n = len(g)
    return any(len(ws) == n-1 and all(len(g[i]) <= 2 for i in ws) for ws in g)


def check_atlas():
    counts = defaultdict(int)
    winners = defaultdict(int)
    pairs = ties = leaves = lower_eq = 0
    for g in connected(6):
        n = len(g)
        counts[n] += 1
        m = len(edge_list(g))
        goal = maximum(n, m)
        h = times(g)
        phi = max(map(max, h))
        winners[n, m] += (phi == goal)
        for x, row in enumerate(h):
            for y, val in enumerate(row):
                if x != y:
                    pairs += 1
                    ties += (val == goal)
                    require(val <= goal and ((val == goal) == ordered_shape(g,x,y)), g, x, y)
        if m >= n and any(len(a) == 1 for a in g):
            leaves += 1
            lower_eq += (phi == 2*m+1)
            require(phi >= 2*m+1 and ((phi == 2*m+1) == matched_star(g)), g)
    require(list(counts.values()) == [1, 2, 6, 21, 112], counts)
    require(len(winners) == 25 and set(winners.values()) == {1}, winners)
    return sum(counts.values()), pairs, len(winners), ties, leaves, lower_eq


def path_complete(t, r, ell):
    edges = [(i, j) for i in range(t) for j in range(i)]
    edges.extend((i, t) for i in range(r))
    edges.extend((i, i+1) for i in range(t, t+ell))
    return graph(t+ell+1, edges)


def check_families():
    upper = 0
    for t in range(2, 9):
        for r in range(1, t):
            for ell in (0, 1, 3):
                g = path_complete(t, r, ell)
                h = times(g)
                goal = maximum(len(g), len(edge_list(g)))
                require(max(map(max, h)) == h[t-1][-1] == goal, t, r, ell)
                upper += 1
    for k in range(1, 5):
        n = max(8*k-7, 5*k+6)
        g = graph(n, [(i, 0) for i in range(1,n)] + [(i,i+1) for i in range(1,2*k+1,2)])
        require(max(map(max, times(g))) == 2*n+2*k-1, k)
    for ell in (3, 4, 5, 10):
        g = path_complete(4, 2, ell)
        printed = 16+ell*(ell+14)
        actual = times(g)[3][-1]
        require(actual-printed == 2*ell-Q(15,2))
        require((actual > printed) == (ell >= 4))
    return upper, 4, 4


if __name__ == "__main__":
    print("Graphs, ordered pairs, sizes, sharp pairs, cyclic leaf cases, lower equalities:",
          *check_atlas())
    print("Path-complete, star-plus-matching and printed-formula tests:", *check_families())
