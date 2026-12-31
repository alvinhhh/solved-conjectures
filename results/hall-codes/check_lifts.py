"""Exact tests of ambient lifts, constrained reduction and their overlaps."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import prod
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("check_maximal.py")))
Abelian, inside, require, positions, bits = (
    base[key] for key in ("Abelian", "inside", "require", "positions", "bits"))


def prime(n):
    return n > 1 and all(n % i for i in range(2, n))


def dim(n, p):
    d = 0
    while n > 1:
        require(n % p == 0, n, p)
        n //= p
        d += 1
    return d


def matrix_count(p, rows, cols, rank):
    # Factor into an injection and a surjection modulo a change of basis.
    x = prod((p**rows - p**i) * (p**cols - p**i) for i in range(rank))
    return x // prod(p**rank - p**i for i in range(rank))


def check(g, tile, d, tally):
    whole, m, r = g.top, tile.bit_count(), g.n // d.bit_count()
    detail = g.orders, tile, d
    require(1 < r and inside(tile, d), detail)
    require(next(h for h in g.groups if inside(tile, h)) == d, detail)
    subgroups = [h for h in g.groups if inside(h, d)]
    image = {h: g.spread(tile, h) for h in g.groups}
    size = {h: x.bit_count() // h.bit_count() for h, x in image.items()}
    period = {h: g.periods(x) for h, x in image.items()}
    local = g.through_zero(tile, 1, d)
    ambient = g.through_zero(tile, 1)
    require(len(ambient) == m**(r-1) * len(local)**r, detail, "independent cosets")
    tally["inputs"] += 1
    tally["codes"] += len(ambient)

    def paths(top, pool):
        def extend(path):
            h = path[-1]
            if h == top:
                yield path
                return
            for i in g.super[h]:
                if size[h] != size[i] or not inside(i, top):
                    continue
                for j in g.super[i]:
                    if inside(j, period[i] & top):
                        yield from extend(path + (i, j))

        for h in pool:
            if inside(h, period[1]):
                yield from extend((h,))

    @lru_cache(maxsize=None)
    def plus(x, h):
        return g.spread(x, h)

    def family(codes, path):
        return frozenset(b for b in codes if all(
            plus(b, h) == plus(b, k) for h, k in zip(path[::2], path[1::2])))

    f = {path: family(ambient, path) for path in paths(whole, g.groups)}
    fd = {s: family(local, s) for s in paths(d, subgroups)}
    require(all(f.values()) and all(fd.values()), detail, "empty family")
    tally["series"] += len(f)
    maximal = {x for x in f if not any(f[x] < y for y in f.values())}
    require(len({f[x] for x in maximal}) == len(maximal), detail, "nonunique maximal")
    tally["maximal"] += len(maximal)
    best = max(map(len, f.values()), default=0)
    opt = {x for x in f if len(f[x]) == best}
    tally["optima"] += len(opt)

    def reduced(s, u):
        def end(h):
            return d if period[h] == d else period[h] & u

        if s[0] != end(1):
            return False
        for h, i, j in zip(s[::2], s[1::2], s[2::2]):
            if j != end(i):
                return False
            if any(x != i and inside(x, i) and size[h] == size[x] and end(x) != x
                   for x in g.super[h]):
                return False
        return True

    def terminal(s):
        return s[-2] if len(s) > 1 else 1

    def lift(s, k):
        u = k & d
        require(inside(terminal(s), u), detail, "kernel", s, k)
        if len(s) > 1 and terminal(s) == u:
            return s[:-2] + (k, whole)
        return s[:-1] + (u, k, whole)

    def restrict(x):
        out = [x[0] & d]
        for k, h in zip(x[1::2], x[2::2]):
            if out[-1] == k & d:
                out[-1] = h & d
            else:
                out.extend((k & d, h & d))
        return tuple(out)

    def anchored(b):
        rows = []
        while b:
            i = (b & -b).bit_length()-1
            row = g.shift(d, i)
            rows.append(g.shift(b & row, g.neg[i]))
            b &= ~row
        require(len(rows) == r, detail, "empty coset")
        return frozenset(rows)

    rows = {b: anchored(b) for b in ambient}
    kernels = {k: g.n // k.bit_count() for k in g.groups
               if prime(g.n // k.bit_count()) and plus(d, k) == whole}
    expected, lifts = set(), {}
    for s, family_d in fd.items():
        all_rows = {b for b in ambient if rows[b] <= family_d}
        require(len(all_rows) == m**(r-1) * len(family_d)**r, detail, s, "row count")
        for p in range(2, m+1):
            if not prime(p) or m % p:
                continue
            mult = g.encode(tuple(p*z for z in y) for y in g.points)
            factor = plus(mult, terminal(s))
            outer = plus(mult, d)
            a = dim(outer.bit_count() // factor.bit_count(), p)
            bdim = dim(g.n // outer.bit_count(), p)
            ell = r-1-bdim
            require(ell >= 0, detail, s, p)
            ks = [k for k, prime_index in kernels.items()
                  if p == prime_index and inside(terminal(s), k)]
            require(len(ks) * (p-1) == p**(a+bdim) - p**bdim, detail, s, p, "dual")
            if not ks:
                continue
            counts = Counter()
            for k in ks:
                x = lift(s, k)
                require(x in f and x not in lifts and restrict(x) == s, detail, s, k, x)
                require(f[x] == {b for b in all_rows if inside(b, k)}, detail, x, "membership")
                require(len(f[x]) == (m//p)**(r-1) * len(family_d)**r, detail, x, "size")
                counts.update(f[x])
                lifts[x] = s, k
                if reduced(s, k & d):
                    expected.add(x)
            actual = Counter(counts[b] for b in all_rows)
            predicted = Counter()
            for rank in range(min(ell, a)+1):
                amount = matrix_count(p, ell, a, rank) * len(all_rows)
                require(amount % p**(ell*a) == 0, detail, "integrality")
                predicted[(p**(a-rank)-1)//(p-1)] += amount // p**(ell*a)
            require(actual == predicted, detail, s, p, actual, predicted)
            tally["distributions"] += 1
            tally["multiple"] += sum(v for k, v in actual.items() if k > 1)
            tally["missed"] += actual[0]

    require(maximal == expected, detail, "maximal", maximal, expected)
    require(opt <= expected, detail, "optimum", opt)
    require(len({kernels[x[-2]] for x in opt}) <= 1, detail, "prime tie")
    for x, family_g in f.items():
        for k in kernels:
            if not inside(x[-2], k):
                continue
            y = lift(restrict(x), k)
            require(family_g <= f[y] and len(f[y]) % len(family_g) == 0, detail, x, y)
            require(x == y or family_g < f[y], detail, "proper lift", x, y)
            tally["early_or_composite"] += x != y
        require(any(family_g <= f[y] and len(f[y]) % len(family_g) == 0
                    for y in expected), detail, "extension", x)
    tally["lifts"] += len(lifts)
    for n in (2, 3):
        if n == 3 and len(lifts) > 24:
            continue
        for xs in combinations(lifts, n):
            left, joint, kernel = set(ambient), set(local), whole
            for x in xs:
                s, k = lifts[x]
                left.intersection_update(f[x])
                joint.intersection_update(fd[s])
                kernel &= k
            value = 0
            if joint and plus(d, kernel) == whole:
                idx = g.n // kernel.bit_count()
                require(m % idx == 0, detail, "intersection denominator", xs)
                value = len(joint)**r * (m//idx)**(r-1)
            require(len(left) == value, detail, "intersection", xs, value, len(left))
            tally["intersections"] += 1
            tally["distinct_local"] += len({lifts[x][0] for x in xs}) > 1
    plus.cache_clear()


def main():
    tally = Counter()
    # All normalized inputs in proper subgroups up to order 12 with
    # cardinality dividing the generated subgroup order, then larger tests.
    small = [(2,), (3,), (2, 2), (4,), (5,), (6,), (7,), (8,), (4, 2),
             (2, 2, 2), (9,), (3, 3), (10,), (11,), (12,), (6, 2)]
    extra = [(16,), (4, 4), (8, 2), (4, 2, 2), (2, 2, 2, 2),
             (9, 2), (3, 3, 2), (6, 2, 2), (12, 2), (5, 5), (3, 3, 3)]
    for orders in small + extra:
        g = Abelian(orders)
        for d in g.groups:
            if d == g.top:
                continue
            if orders in extra and d.bit_count() < 4:
                continue
            for m in range(1, d.bit_count()+1):
                if d.bit_count() % m:
                    continue
                for rest in combinations(positions(d-1), m-1):
                    tile = 1 | bits(rest)
                    if not any(h != d and inside(tile, h) and inside(h, d)
                               for h in g.groups):
                        check(g, tile, d, tally)
        g.shift.cache_clear()
    for orders, coords in [
            ((6, 2, 2), [(i,j,0) for i in (-1,0,1) for j in range(2)]),
            ((10, 3, 2), [(i,j,0) for i in range(-2,3) for j in range(3)]),
            ((4, 2, 2, 2), [(i,j,k,0) for i in (0,1) for j in (0,1) for k in (0,1)])]:
        g = Abelian(orders)
        tile = g.encode(coords)
        d = next(h for h in g.groups if inside(tile, h))
        check(g, tile, d, tally)
        g.shift.cache_clear()
    require(all(tally[k] for k in ("lifts", "distinct_local", "multiple", "missed",
                                    "early_or_composite", "maximal")), tally)
    print(dict(sorted(tally.items())))


if __name__ == "__main__":
    main()
