"""Bounded checks of the transformation, path and intermediate-size formulas."""
from collections import Counter, defaultdict
from itertools import product


def require(ok, *context):
    if not ok:
        raise AssertionError(context)


def compose(a, b):
    return tuple(b[x] for x in a)


def image_step(a, b, pointed):
    """Search just the map from A to B, inducing the quotient and its isomorphism."""
    X = set(range(len(a)))
    A, B = set(a), set(b)
    AA, BB = {a[x] for x in A}, {b[x] for x in B}
    for values in product(B, repeat=len(A)):
        g = dict(zip(A, values))
        K = set(values)
        if (pointed and g[0] != 0) or not BB <= K:
            continue
        if any(g[a[x]] != b[g[x]] for x in A):
            continue
        if len({(g[x], a[x]) for x in A}) != len(K):
            continue
        for v in K:
            T = {x for x in A if g[x] == v}
            lo = max(len(T-AA), sum(b[y] == v for y in B-K))
            hi = min(sum(a[x] in T for x in X-A), sum(b[y] == v for y in X-K))
            if lo > hi:
                break
        else:
            return True
    return False


def extend(a, b, am, bm, g):
    """Assume ag=gb. Construct the possible lifts above each outside vertex."""
    X, J = set(range(len(a))), set(g)
    if not set(bm) <= J:
        return False
    h = dict(zip(g, am))
    if any(h[g[x]] != am[x] for x in X):
        return False
    rest = X-J
    F = {}
    while rest:
        leaves = rest - {b[y] for y in rest}
        require(leaves, "outside cycle")
        for y in leaves:
            choices = {x for x in X if g[x] == bm[y]}
            for z in F:
                if b[z] == y:
                    choices &= {a[v] for v in F[z]}
            if not choices:
                return False
            if b[y] in J and h[b[y]] not in {a[v] for v in choices}:
                return False
            F[y] = choices
        rest -= leaves
    return True


def profile(a):
    """Profile of a partial injection encoded with undefined value 0."""
    unused = set(range(1, len(a)))
    cycles, paths = Counter(), Counter()
    starts = unused-set(a)
    for x in sorted(starts):
        size = 0
        while x:
            unused.remove(x)
            x = a[x]
            size += 1
        paths[size] += 1
    while unused:
        x = min(unused)
        size = 0
        while x in unused:
            unused.remove(x)
            x = a[x]
            size += 1
        cycles[size] += 1
    return cycles, paths


def interval(pa, pb, n, m):
    if pa[0] != pb[0]:
        return False
    for f, g in ((pa[1], pb[1]), (pb[1], pa[1])):
        for l in range(m+1, n+1):
            for u in range(l, n+1):
                left = sum(f[r] for r in range(l, u+1))
                right = sum(g[r] for r in range(l-m, u+m+1))
                if left > right:
                    return False
    return True


def check_monoid(kind, n, bound):
    pointed = kind != "T"
    N = n+int(pointed)
    maps = []
    for row in product(range(N), repeat=n):
        if kind == "I" and len(set(row)-{0}) != sum(x != 0 for x in row):
            continue
        maps.append(((0,) if pointed else ()) + row)
    index = {row: i for i, row in enumerate(maps)}
    ids = range(len(maps))
    mul = [[index[compose(a, b)] for b in maps] for a in maps]
    witnesses = defaultdict(list)
    for g in ids:
        for h in ids:
            witnesses[mul[g][h], mul[h][g]].append((g, h))
    step = [{b for b in ids if (a, b) in witnesses} for a in ids]
    reach = step
    powers = list(ids)
    if kind == "I":
        profiles = [profile(a) for a in maps]
    for m in range(1, bound+1):
        if m > 1:
            powers = [mul[powers[a]][a] for a in ids]
            reach = [set().union(*(step[c] for c in reach[a])) for a in ids]
        success = 0
        for i, a in enumerate(maps):
            for j, b in enumerate(maps):
                am, bm = powers[i], powers[j]
                pairs = witnesses.get((am, bm), ())
                lag = size_ok = False
                for g, h in pairs:
                    if mul[i][g] != mul[g][j] or mul[j][h] != mul[h][i]:
                        continue
                    lag = True
                    if kind == "I":
                        break
                    # Both powers are computed directly for the small exponents.
                    ax, by = [tuple(range(N))], [tuple(range(N))]
                    for _ in range(m):
                        ax.append(compose(ax[-1], a))
                        by.append(compose(by[-1], b))
                    if all(len(set(zip(ax[t], maps[g])) | set(zip(maps[h], by[m-t]))) <= N
                           for t in range(1, m)):
                        size_ok = True
                        break
                actual = j in reach[i]
                success += actual
                if kind == "I":
                    expected = interval(profiles[i], profiles[j], n, m)
                    require(lag == expected == actual, kind, a, b, m)
                    if m == 1:
                        def directed(s, t):
                            return any(mul[s][g] == mul[g][t] and
                                       all(maps[g][y] for y in set(maps[s])-{0})
                                       for g in ids)
                        c = directed(i, j) and directed(j, i)
                        require(c == (profiles[i] == profiles[j]), "c", a, b)
                else:
                    require(actual == size_ok, "carrier", a, b, m)
                    if m == 1:
                        require(actual == image_step(a, b, pointed), "image", a, b)
                    lift = any(mul[i][g] == mul[g][j] and
                               extend(a, b, maps[am], maps[bm], maps[g]) for g in ids)
                    require(lift == lag, "lift", a, b, m)
        print(kind, n, "steps", m, "pairs", len(maps)**2, "reachable", success)


def check_trees(q, k):
    cells = list(product(range(q), repeat=2))
    D = {p: 6*k + 4*k*i for i, p in enumerate(cells)}
    black = {p for p in cells if sum(p) % 2 == 0}
    n = 1+q*k+sum(D.values())-3*q*q*k//2
    lengths = [{p: D[p]-k*((p in black) == bool(side)) for p in cells}
               for side in (0, 1)]

    def vertex(side, p, d):
        if d <= 0:
            return None
        return (p[side] if d <= k else p, d)

    def arrows(side, to, delta):
        edges = {None: None}
        for p in cells:
            for d in range(1, lengths[side][p]+1):
                x = vertex(side, p, d)
                y = vertex(to, p, d-delta[p])
                require(edges.setdefault(x, y) == y, "stem", side, p, d)
        require(len(edges) == n, "size", n)
        return edges

    a, b = (arrows(s, s, dict.fromkeys(cells, 1)) for s in (0, 1))

    def powers_of(f):
        levels = [{x: x for x in f}]
        for _ in range(3*k):
            levels.append({x: f[y] for x, y in levels[-1].items()})
        return levels

    aa, bb = powers_of(a), powers_of(b)
    first = None
    for t in range(k+1):
        m = 2*k+t
        g = arrows(0, 1, {p: k+t*(p in black) for p in cells})
        h = arrows(1, 0, {p: k+t*(p not in black) for p in cells})
        require(all(g[a[x]] == b[g[x]] and h[g[x]] == aa[m][x] for x in a), "g")
        require(all(h[b[y]] == a[h[y]] and g[h[y]] == bb[m][y] for y in b), "h")
        H = 1+sum(D.values())-q*q*(k+t)+q*t
        sizes = []
        for i in range(m+1):
            Z = {(aa[i][x], g[x]) for x in a} | {(h[y], bb[m-i][y]) for y in b}
            j = min(i, m-i)
            expected = (n-q*q*j//2 if j <= t else
                        H-(q*q//2-q)*(k-j) if j < k else H)
            require(len(Z) == expected, "level", q, k, t, i, len(Z), expected)
            sizes.append(len(Z))
        require(max(sizes) == max(n, H), "maximum")
        if first is None and max(sizes) <= n:
            first = m
    require(first == 2*k+((q-2)*k+2*q-3)//(2*(q-1)), "ceiling")
    print("trees", q, k, "size", n, "first fitting construction", first)


if __name__ == "__main__":
    for kind, n in (("T", 3), ("P", 3), ("I", 4)):
        check_monoid(kind, n, 3)
    for q, k in ((4, 1), (4, 2), (4, 4), (6, 3), (6, 5), (8, 4)):
        check_trees(q, k)
