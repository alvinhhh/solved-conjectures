"""Exact replay of the two old instances and the inequalities for cloning.
Python 3.10+, standard library. No floating point or external solvers.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def subsets(x):
    y = x
    while y:
        yield y
        y = x & (y-1)
    yield 0


def wang():
    rows = (
        (4703, 39948, 16687, 48865, 89337, 171359, 177245, 187496, 264359),
        (58827, 9195, 99687, 40617, 49755, 144753, 199135, 194389, 203642),
        (63340, 9132, 99455, 58774, 67906, 122166, 190130, 171985, 217114),
    )
    q = Fraction(87151, 88293)
    w = rows[1]
    L, H = 700000, 2000000
    check(sum(w) <= q*H and L <= q*(L+min(w)), 'Wang clone')
    full = (1 << 9)-1
    val, share = [], []
    for row, cut in zip(rows, (119, 209, 218), strict=True):
        v = [sum(r for j, r in enumerate(row) if s >> j & 1) for s in range(full+1)]
        val.append(v)
        share.append([max(min(v[t], v[s^t]) for t in subsets(s)) for s in range(full+1)])
        diff = sum(max(a-b, 0) for a, b in zip(row, w, strict=True))
        t = min(v[cut], v[full^cut])
        check(1 < q*min(row) and sum(w)-L+diff < q*t, (cut, diff, t))
        print('Wang split', v[cut], v[full^cut], 'excess', diff)

    # Test all labelled complete allocations against this exact threshold.
    count, attained = 0, []
    for x in subsets(full):
        for y in subsets(full^x):
            count += 1
            parts = (x, y, full^x^y)
            slack = [val[i][a]*q.denominator - share[i][a | b]*q.numerator
                     for i, a in enumerate(parts) for j, b in enumerate(parts)
                     if i != j and share[i][a | b] > 0]
            check(slack and min(slack) <= 0, ('better allocation', parts))
            if min(slack) == 0:
                attained.append(parts)
    check(count == 3**9 and attained == [(96, 148, 267)], (count, attained))
    print('Wang', count, 'allocations, optimum', q, 'at', attained)


# Pairs represent x+y*sqrt(79). The floor of y*sqrt(79) is obtained
# by integer square root and irrationality whenever y is nonzero.
def sign(x, y):
    if not y:
        return (x > 0) - (x < 0)
    r = isqrt(79*y*y)
    return 1 if x + (r if y > 0 else -r-1) >= 0 else -1


def plus(a, b):
    return (a[0]+b[0], a[1]+b[1], a[2]+b[2])


def minus(a, b):
    return (a[0]-b[0], a[1]-b[1], a[2]-b[2])


def flip(a):
    return a[1], a[0], a[2]


def box(a):
    return product(*(range(x+1) for x in a))


def first_value(z):
    # A = sqrt(79)-8, B = 36-4sqrt(79), C = 1.
    a, b, c = z
    return c-8*a+36*b, a-4*b


def feldman_nissan():
    full = (5, 5, 15)
    bundles = list(box(full))
    val = {z: first_value(z) for z in bundles}
    # Rank by the integer part at a certified precision. Check every
    # consecutive comparison exactly, including any rounded key ties.
    def key(z):
        x, y = z
        return x*10**8 + y*isqrt(79*10**16)

    order = sorted(set(val.values()), key=key)
    for (x, y), (a, b) in zip(order, order[1:]):
        check(sign(a-x, b-y) > 0, 'rank')
    rank = {z: i for i, z in enumerate(order)}
    r = {z: rank[val[z]] for z in bundles}
    share = {z: order[max(min(r[u], r[minus(z, u)]) for u in box(z))] for z in bundles}

    def compare(x, y):
        # Sign of four times (own - q * benchmark) for the first type.
        # A zero benchmark places no upper bound on the achieved factor.
        p, s = share[plus(x, y)]
        if not (p or s):
            return 1
        a, b = val[x]
        return sign(4*a+5*p-79*s, 4*b+5*s-p)

    witness = [(1, 0, 3)]*3 + [(0, 2, 2)]*2 + [(2, 1, 2)]
    check(tuple(map(sum, zip(*witness))) == full, 'witness totals')
    tests = [compare(x, y) if i < 3 else compare(flip(x), flip(y))
             for i, x in enumerate(witness) for j, y in enumerate(witness) if i != j]
    check(min(tests) == 0, 'witness factor')

    # For each type separately, build every unordered triple passing
    # all strict internal comparisons. The second type swaps A and B.
    # Join on complementary total bundles, then test all cross pairs.
    neighbors = defaultdict(set)
    for z in bundles:
        for x in box(z):
            y = minus(z, x)
            if x <= y and compare(x, y) > 0 and compare(y, x) > 0:
                neighbors[x].add(y)
    triples = defaultdict(list)
    for x in bundles:
        for y in neighbors[x]:
            for z in neighbors[x] & neighbors[y]:
                s = plus(plus(x, y), z)
                if s in val:
                    triples[s].append((x, y, z))
    joins = 0
    for s, group in triples.items():
        others = triples.get(flip(minus(full, s)), ())
        for left, right in product(group, others):
            joins += 1
            check(any(compare(x, flip(y)) <= 0 or compare(y, flip(x)) <= 0
                      for x, y in product(left, right)), ('strict improvement', left, right))
    print('Feldman and Nissan', sum(map(len, triples.values())), 'triples,',
          joins, 'joins, no strict improvement')

    # q=(sqrt(79)-5)/4. All bounds below use rational endpoints.
    lo, hi = Fraction(972, 1000), Fraction(973, 1000)
    check((4*lo+5)**2 < 79 < (4*hi+5)**2, 'root')
    amin, amax, bmin, bmax = 4*lo-3, 4*hi-3, 16*(1-hi), 16*(1-lo)
    check(0 < bmin < bmax < amin < amax < 1, 'ordering')
    check(16*lo > 15, 'q(15+b)-15=(1-q)(16q-15)')
    check(23*lo > 80-60*lo and lo*bmin > Fraction(1, 4), 'specials')
    for a, b in ((amin, bmin), (bmin, amin)):
        check(min(3*a+2*b+7, 2*a+3*b+8) > 10, 'partition')
    check(80-60*lo-15+5*(amax-bmin) < 10*lo, 'outside bound')


if __name__ == '__main__':
    wang()
    feldman_nissan()
    print('PASS')
