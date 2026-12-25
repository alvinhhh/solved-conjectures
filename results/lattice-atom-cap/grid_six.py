#!/usr/bin/env python3
"""Exact checks for all six-cell laws. See GRID.md for the proof."""
from itertools import accumulate, combinations_with_replacement, permutations, product
from math import gcd

# Each row lists w, ordered pairs in E and F, then the two seam indices.
# The law has numerator w and denominator 9 (odd) or 12 (even).
TABLE = """
00006020010 040413152222313140404554 041522334051 4 5
00400102020 020211112020324345455454 021125344350 4 3
01005010020 040413152222313140404554 011022334554 4 5
00008021010 040413152222313140404554 040413152225313340405152 4 5
00107020020 040413152222313140404554 020413152022313340455154 4 5
00501102030 020211112020324345455454 020511132020313443455254 4 3
01007011020 040410131322223131454554 040410132225313340455152 1 5
01106010030 040413152222313140404554 010210132022313345455454 4 5
01400104020 020211112020324345455454 010210112525343443435052 4 3
01400202030 020211112020324345455454 010510112023323443455254 4 3
"""

N = range(6)
T = range(11)
MEAN = tuple(i - 5 for i in T)
COORD = [tuple(int(i == j) for j in T) for i in T]


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def primitive(v):
    d = gcd(*v)
    return tuple(x // d for x in v) if d else tuple(v)


def rank(rows):
    """Eliminate the leftmost nonzero coordinate over the rationals."""
    pivots = {}
    for row in rows:
        for j in T:
            if row[j] == 0:
                continue
            if j not in pivots:
                pivots[j] = row
                break
            p = pivots[j]
            row = tuple(p[j] * b - row[j] * a for a, b in zip(p, row))
    return len(pivots)


def simplex():
    """Primitive rays of the nonnegative cone with centered mean zero."""
    rays = {COORD[5]}
    for i in range(5):
        for j in range(6, 11):
            v = [0] * 11
            v[i], v[j] = j - 5, 5 - i
            rays.add(primitive(v))
    return rays


def cut(rays, old, form):
    """Intersect a pointed cone with form >= 0. Always retain rays on the cut."""
    values = {r: dot(form, r) for r in rays}
    plus = [r for r in rays if values[r] > 0]
    minus = [r for r in rays if values[r] < 0]
    if not minus:
        return rays
    out = rays.difference(minus)
    active = {r: {a for a in old if dot(a, r) == 0} for r in plus + minus}
    for p, n in product(plus, minus):
        common = active[p] & active[n]
        # Shared constraints and the mean must cut out a two-dimensional face.
        if len(common) < 8 or rank([MEAN, *common]) != 9:
            continue
        r = tuple(values[p] * y - values[n] * x for x, y in zip(p, n))
        out.add(primitive(r))
    return out


def intersect(rays, old, forms):
    old = set(old)
    for a in sorted(forms):
        rays = cut(rays, old, a)
        old.add(a)
    return rays, old


def test(d, m):
    """Integer multiple of RHS minus LHS, with no normalization of the input."""
    u = list(accumulate(d, initial=0))
    require(len(u) == 6 * m, "step length")
    row = []
    for t in T:
        s = (t + 1) * m - 1
        v = min(u[i] + u[s - i] for i in range(6 * m) if 0 <= s - i < 6 * m)
        row.append(sum(u) - 3 * m * v)
    return tuple(row)


def steps(m):
    return {primitive(test(d, m)) for d in product((0, 1), repeat=6 * m - 1)}


def permutations6():
    result = set()
    for p in permutations(N):
        w = [0] * 11
        for i in N:
            w[i + p[i]] += 1
        result.add(primitive(w))
    return result


def pairs(s):
    require(len(s) % 2 == 0 and set(s) <= set("012345"), "bad index")
    return [(int(a), int(b)) for a, b in zip(s[::2], s[1::2])]


def check_table(w, e, f, a, b):
    h = sum(w) // 3
    require(h in (3, 4) and sum(w) == 3 * h and len(w) == 11, "mass")
    require(1 <= a <= 5 and 1 <= b <= 5 and a != b, "seams")
    require(dot(w, MEAN) == 0, "mean")
    require([sum(i + j == t for i, j in e + f) for t in T] == [2 * x for x in w], "diagonals")
    for i in N:
        require(sum(x == i for x, y in e) == 2 + (i == a) - (i == b), "E row")
        require(sum(y == i for x, y in e) == 2 - (i + 1 == a) + (i + 1 == b), "E column")
        require(sum(x == i for x, y in f) == h - 2, "F row")
        require(sum(y == i for x, y in f) == h - 2, "F column")
    return h


def tables():
    result = {3: set(), 4: set()}
    for line in TABLE.splitlines():
        if not line.strip():
            continue
        w, e, f, a, b = line.split()
        w, e, f, a, b = tuple(map(int, w)), pairs(e), pairs(f), int(a), int(b)
        h = check_table(w, e, f, a, b)
        # Reflection exchanges the two sides of each ordered pair.
        rev = lambda z: [(5 - j, 5 - i) for i, j in z]
        check_table(w[::-1], rev(e), rev(f), 6 - b, 6 - a)
        result[h].update([w, w[::-1]])
    return result


def denominators(missing, small, extra):
    def first(c):
        if any(dot(q, c) < 0 for q in small):
            return 1
        if any(dot(q, c) < 0 for q in extra):
            return 2
        z = max(-dot(q, c) for q in missing)
        return sum(c) // z + 1 if z > 0 else 0

    maxima = []
    examined = 0
    for q in range(1, 11):
        best = 0
        for sites in combinations_with_replacement(T, q):
            if sum(sites) != 5 * q:
                continue
            examined += 1
            best = max(best, first(tuple(sites.count(t) for t in T)))
        maxima.append(best)
    require(maxima == [0, 1, 1, 1, 2, 1, 1, 9, 2, 2], "small denominators")
    for string, z in (("01200103010", 1), ("01400302030", 2), ("01400202030", 3),
                      ("00101000010", 0)):
        c = tuple(map(int, string))
        require(dot(c, MEAN) == 0 and -dot(missing[0], c) == z, "seed gap")
        require(all(dot(t, c) >= 0 for t in small | extra), "seed grid tests")
        require(max(-dot(t, c) for t in missing) == z, "other gaps")
    print(f"Denominators 1 through 10: {examined} laws, maxima {maxima} (0 means empty)")


def prior_family(missing, small, extra):
    c = (1, 2, 23, 2, 2, 8, 1, 10, 2, 14, 1)
    direction = (0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0)
    for s in (0, 2):
        x = tuple(a + s * b for a, b in zip(c, direction))
        require(sum(x) == 66 and min(x) >= 0 and dot(x, MEAN) == 0, "prior data")
        require(all(dot(t, x) >= 0 for t in small | extra), "prior tests")
        require(-dot(missing[0], x) == 3 * s, "prior gap")
        require(all(dot(q, x) > 0 for q in missing[1:]), "prior other gaps")
    print("Both endpoints of the 66-count segment checked")


def main():
    rows = tables()
    v = permutations6()
    a = test((1, 1, 0, 2, 0), 1)
    b = test((2, 0, 1, 1, 0), 1)
    missing = (a, b, a[::-1], b[::-1])
    small = steps(1)
    odd, old = intersect(simplex(), COORD, small)
    # It suffices to impose just those factor-two tests cutting an odd vertex.
    fine = steps(2)
    extra = {q for q in fine if any(dot(q, r) < 0 for r in odd - v)}
    require(len(extra) == 8, "factor-two cuts")
    even, _ = intersect(odd, old, extra)
    actual, _ = intersect(odd, old, missing)
    require(actual <= v and len(actual) == 118, "permutation hull")
    require(all(dot(q, r) >= 0 for q in fine for r in even), "all factor-two tests")
    for h, cone, count in ((3, odd, 120), (4, even, 132)):
        require(len(cone) == count and cone - actual == rows[h], "extra vertices")
        for w in rows[h]:
            gaps = sorted(-dot(q, w) for q in missing)
            require(gaps[-1] == 3 and gaps[-2] <= -3, "one positive gap and pairwise sums")
        print(f"h={h}: {len(cone)} vertices, {len(rows[h])} exceptional, all tables valid")
    denominators(missing, small, extra)
    prior_family(missing, small, extra)
    # Factor two can succeed while every factor-three test fails.
    ex = tuple(map(int, "00400102020"))
    require(ex in odd and ex not in even, "nonmonotonicity")
    require(dot(test(tuple(int(i in (3, 8)) for i in range(1, 12)), 2), ex) < 0, "two steps")
    print("PASS: 118 attainable vertices, 8 additional cuts, 20 exceptional tables")


if __name__ == "__main__":
    main()
