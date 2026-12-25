"""Exact parameter and Mellin-factor checks for the stable branch comparisons."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def require(p):
    if not p:
        raise ArithmeticError("identity failed")


def gamma(*pairs):
    """Exponent of each Gamma(1 - x s) in a formal product."""
    out = Counter()
    for x, power in pairs:
        out[x] += power
    return out


def law(A, r):
    return gamma((A, 1), (-1, 1), (r, -1), (-r, -1))


def inc(u, v):
    """Transform of Z_(u/v)^u with finite positive mean."""
    require(0 < u / v <= 1 and u < u / v)
    return gamma((v, 1), (u, -1))


def compare(A, r, B, s):
    require(max(r, 1-r) <= A < 1 and max(s, 1-s) <= B < 1)
    if r > s:
        # The excluded direction has unequal moments in the
        # independent exponential identity at -1/r.
        p = -1 / r
        require(p * (-r) == 1 and max(p * A, p * s, p * (-s)) < 1)
        return 0
    if B > A and B > s:
        # A finite versus infinite positive moment.
        p = (1/A + 1/B) / 2
        require(1 < p and p * A < 1 < p * B)
        return 1
    base = law(B, s)
    if B == s:
        base.update(inc(r, A))
        base.update(inc(-r, -s))
    else:
        base.update(inc(B, A))
        base.update(inc(r, s))
        base.update(inc(-r, -s))
    base.subtract(law(A, r))
    require(not any(base.values()))
    return 2 if B == s else 3


def main():
    points = [(Q(i, 16), Q(j, 16)) for j in range(1, 16)
              for i in range(max(j, 16-j), 16)]
    counts = Counter(compare(*x, *y) for x, y in product(points, repeat=2))
    require(len(counts) == 4)
    tests = 0
    for i in range(8, 16):
        b = Q(i, 16)
        H = 1 / b
        for path in (lambda r: max(r, b, 1-2*(1-b)*r),
                     lambda r: 1/(1+(H-1)*r/(1-r)) if r <= Q(1, 2) else max(b, r)):
            require([path(x) for x in (Q(0), Q(1, 2), Q(1))] == [1, b, 1])
            for j in range(1, 32):
                s = Q(j, 32)
                B = path(s)
                if 2*s >= 1:
                    require(B == max(b, s))
                    for l in range(16, 32):
                        candidate = Q(l, 32)
                        if candidate >= max(b, s):
                            require((candidate <= b or candidate == s) == (candidate == B))
                for k in range(1, j+1):
                    r = Q(k, 32)
                    require(compare(path(r), r, B, s) in (2, 3))
                    tests += 1
    print("ordered pairs by case", [counts[i] for i in range(4)])
    print("comparisons along paths", tests)


if __name__ == "__main__":
    main()
