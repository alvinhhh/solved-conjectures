"""Finite exact tests for the comparison formulas. Run with Python 3.10+."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import isqrt, prod


def require(ok, *data):
    if not ok:
        raise ArithmeticError(data)


@lru_cache(maxsize=None)
def profile(indices, radius):
    """For weights k_i / m return tails and exponentials of m times the log terms."""
    m = sum(indices)
    w = [F(k, m) for k in indices if k]
    pos = sum(2 * x / radius for x in w)
    neg = sum(x * x / (radius * (radius + x)) for x in w)
    entropy = prod(F(m, k) ** k for k in indices if k)
    residual = prod((1 + radius * m / k) ** k for k in indices if k)
    derivative = sum(x / (x + radius) for x in w)
    # Independently integrate 2/s - 1/[s(1+s)] over each logarithmic window.
    primitive = lambda s: s * (1 + s)  # exponential of an antiderivative
    integral = prod((primitive(radius * m / k) / primitive(radius)) ** k
                    for k in indices if k)
    require(integral == entropy * residual / (1 + radius) ** m, indices, radius)
    return pos, neg, entropy, residual, derivative, integral


def clipped_tests():
    comparisons = set()
    for a in combinations_with_replacement(range(13), 4):
        if not 1 <= sum(a) <= 12:
            continue
        for i in range(4):
            for j in range(i + 1, 4):
                for transfer in range(1, (a[j] - a[i]) // 2 + 1):
                    b = list(a)
                    b[i] += transfer
                    b[j] -= transfer
                    comparisons.add((a, tuple(sorted(b))))
    levels = [F(1, 10**6), F(1, 17), F(1, 4), F(1), F(13)]
    for a, b in sorted(comparisons):
        previous = F(1)
        for r in levels:
            pa, na, ha, ja, ua, ca = profile(a, r)
            pb, nb, hb, jb, ub, cb = profile(b, r)
            require(pa == pb and na > nb, a, b, r)
            require(hb > ha and jb / ja > previous, a, b, r)
            require(cb / ca == (hb / ha) * (jb / ja), a, b, r)
            require(ub - ua == pb - pa + na - nb, a, b, r)
            previous = jb / ja
    require(len(comparisons) > 200, "incomplete transfer enumeration")
    return len(comparisons), len(levels)


def cutoff_test():
    # Two rate-one compound Poisson laws with jumps p < q and zero raw drift.
    p, q = F(1, 5), F(3, 4)
    for r in [p / 2, p, (p + q) / 2, q, 2 * q]:
        gap = (q > r) - (p > r)
        clipped = min(r, q) - min(r, p)
        hard = q * (q <= r) - p * (p <= r)
        require(clipped >= 0 and hard == clipped - r * gap, r)
        require((hard < 0) == (p <= r < q), r)


# Enclose fourth roots with integer arithmetic. The endpoints include exact roots.
scale = 10**23


@lru_cache(maxsize=None)
def root(x):
    k = isqrt(isqrt(x.numerator * scale**4 // x.denominator))
    lo, hi = F(k, scale), F(k + 1, scale)
    require(lo**4 <= x < hi**4, x)
    return lo, hi


def bounds(w):
    m = sum(w)
    roots = [root(F(x, m)**2) for x in w if x]
    q = sum(F(x, m)**2 for x in w)
    return sum(t[0] for t in roots), sum(t[1] for t in roots), *root(q)


def mixed_tests():
    # alpha=1/2. With s=2^(1/4), A=1/[s(s+1)] and S=s.
    sl, su = root(F(2))
    require(1 / (sl * (sl + 1)) < 1 < sl, "threshold separation")
    n = 0
    for w in combinations_with_replacement(range(9), 4):
        if sum(w) == 0:
            continue
        lo, hi, ql, qu = bounds(w)
        if sum(x > 0 for x in w) == 1 or (w[1] == 0 and w[2] == w[3]):
            require(lo - 1 <= su * (su + 1) * (1 - ql)
                    and hi - 1 >= sl * (sl + 1) * (1 - qu), "equality", w)
        else:
            require(lo - 1 > su * (su + 1) * (1 - ql), "vertex", w)
        n += 1
    require(n == 494, "incomplete direction enumeration", n)
    # K=c=1 passes the vertex threshold but violates Schur concavity.
    alo, _, aqlo, _ = bounds((9, 7))
    _, bhi, _, bqhi = bounds((1, 1))
    require(alo + aqlo > bhi + bqhi, "strict failure for a two-coordinate transfer")
    return n


if __name__ == "__main__":
    pairs, radii = clipped_tests()
    cutoff_test()
    directions = mixed_tests()
    print(f"PASS: {pairs} transfers at {radii} radii; 5 two-atom cutoff checks")
    print(f"PASS: {directions} directions at alpha=1/2 and a strict failure at K=c=1")
