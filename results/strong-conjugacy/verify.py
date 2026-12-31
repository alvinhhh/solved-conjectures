"""Finite checks of strong witnesses, idempotent separation and the product criteria."""
from collections import Counter
from itertools import product


def require(test, *data):
    if not test:
        raise AssertionError(data)


def associative(t):
    for i, row in enumerate(t):
        for j, ij in enumerate(row):
            lhs = t[ij]
            for k, jk in enumerate(t[j]):
                if lhs[k] != row[jk]:
                    return False
    return True


def check(table):
    n = len(table)
    S = range(n)
    zero = next((z for z in S if all(table[z][a] == table[a][z] == z for a in S)), None)
    one = next((e for e in S if all(table[e][a] == table[a][e] == a for a in S)), n)
    if one == n:
        t = tuple(row+(i,) for i, row in enumerate(table))+(tuple(range(n+1)),)
    else:
        t = table
    M = range(len(t))

    def mul(*args):
        value = args[0]
        for a in args[1:]:
            value = t[value][a]
        return value

    def omega(x):
        cur = x
        for _ in M:
            if t[cur][cur] == cur:
                return cur
            cur = t[cur][x]
        raise AssertionError(("no idempotent power", table, x))

    w = [omega(x) for x in M]
    inv = [next(y for y in M if t[y][x] == t[x][y] == w[x]
                and t[y][w[x]] == t[w[x]][y] == y) for x in M]
    group = [t[x][w[x]] == x for x in M]
    reg = [any(mul(x, y, x) == x for y in S) for x in S]
    square = {t[a][b] for a, b in product(S, repeat=2)}
    in_W = all(group[x] for x in square)
    E = [x for x in S if t[x][x] == x]

    def admissible(x, g):
        if zero is None:
            return True
        if x == zero:
            return g in (zero, one)
        return all(t[z][x] == zero or mul(z, x, g) != zero for z in M)

    P = [{g for g in M if admissible(x, g)} for x in S]
    witnesses = {(a, b): [g for g in P[a] if t[a][g] == t[g][b]]
                 for a, b in product(S, repeat=2)}
    swaps = {(t[g][h], t[h][g]) for g, h in product(M, repeat=2) if t[g][h] < n}
    trace, natural, ordinary, strong = (set() for _ in range(4))
    inverses = [(g, h) for g, h in product(M, repeat=2)
                if mul(g, h, g) == g and mul(h, g, h) == h]
    by_ids = {}
    for g, h in inverses:
        by_ids.setdefault((t[g][h], t[h][g]), []).append((g, h))
    for a, b in product(S, repeat=2):
        if any(mul(h, w[a], a, g) == t[w[b]][b]
               for g, h in by_ids.get((w[a], w[b]), [])):
            trace.add((a, b))
        fwd = [g for g in M if t[a][g] == t[g][b]]
        rev = [h for h in M if t[b][h] == t[h][a]]
        if any(mul(h, a, g) == b and mul(g, b, h) == a for g, h in product(fwd, rev)):
            natural.add((a, b))
        for g, h in product(witnesses[a, b], witnesses[b, a]):
            ordinary.add((a, b))
            if mul(g, h, g) == g and mul(h, g, h) == h:
                strong.add((a, b))
            if a == zero or b == zero:
                continue
            x = t[g][h]
            u, v = t[w[x]][g], t[h][inv[x]]
            require(u in witnesses[a, b] and v in witnesses[b, a] and
                    mul(u, v, u) == u and mul(v, u, v) == v, "round trips", table, a, b, g, h)
    require(ordinary == strong and natural <= ordinary and natural <= swaps <= trace, table)
    if zero is None:
        return "without zero"

    comp = [(d, f) for d, f in product(E, repeat=2)
            if d != f and t[d][f] == t[f][d] == d]
    A = all(any(x != zero and t[x][f] == x and t[x][d] == zero for x in S) for d, f in comp)
    B = all(a in square or t[a][a] == zero for a in S)
    idem = all(any(k != zero and t[k][f] == t[f][k] == k and t[k][d] == zero
                   for k in E) for d, f in comp)
    require(A == (ordinary <= trace), "separation", table)
    if A:
        require(all((a, b) in natural for a, b in ordinary if reg[a] and reg[b]),
                "regular pairs", table)
    if all(reg):
        require(A == idem == (ordinary <= swaps) == (ordinary == natural), "regular", table)
    if in_W:
        require(A == idem and swaps <= ordinary and (ordinary <= swaps) == (A and B),
                "W", table)
        for a in S:
            if t[a][a] == zero:
                require(all(t[a][x] == t[x][a] == zero for x in S), "annihilation", table)
            else:
                require((a, t[a][w[a]]) in ordinary, "group part", table)
    return "W" if in_W else "other with zero"


def tables(n, fix_zero):
    if fix_zero:
        for data in product(range(n), repeat=(n-1)**2):
            yield ((0,)*n,) + tuple((0,)+data[i*(n-1):(i+1)*(n-1)] for i in range(n-1))
    else:
        for data in product(range(n), repeat=n*n):
            yield tuple(data[i*n:(i+1)*n] for i in range(n))


def finite_monoid(elements, compose):
    ix = {x: i for i, x in enumerate(elements)}
    table = tuple(tuple(ix[compose(x, y)] for y in elements) for x in elements)
    require(associative(table))
    return check(table)


def matrix(a, b):
    return tuple((a[2*i]*b[j]+a[2*i+1]*b[2+j]) % 2 for i, j in product(range(2), repeat=2))


if __name__ == "__main__":
    for n in range(1, 5):
        counts = Counter(check(t) for t in tables(n, n == 4) if associative(t))
        print("size", n, "fixed zero" if n == 4 else "all", sum(counts.values()), sorted(counts.items()))
    for n, injective in ((2, False), (2, True), (3, True)):
        maps = [(0,)+x for x in product(range(n+1), repeat=n)
                if not injective or len(set(x)-{0}) == sum(i != 0 for i in x)]
        print("I" if injective else "P", n, len(maps),
              finite_monoid(maps, lambda a, b: tuple(b[i] for i in a)))
    print("2x2 matrices over F2", finite_monoid(list(product(range(2), repeat=4)), matrix))
