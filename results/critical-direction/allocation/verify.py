"""Integer checks for the sharp test and the two density reversals."""
from fractions import Fraction
from itertools import combinations_with_replacement


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def passes(a, b, c):
    if c >= b:
        return True
    h, k, j = b - a, b - c, c - a
    return (h*k)**h * k**a <= ((a+b)*(b-j))**h * j**a


def divided_score(a, b, r, s):
    # For the uniform density f at r/s, return (f, x f') in common units.
    # The multiplier is s**b / x**(a-1), strictly positive.
    u, v, w = a*s**b, b*r**(b-a)*s**a, (a+b)*r**b
    f = u + v - w
    check(f > 0, ("positive", a, b, r, s))
    return f, (a-1)*u + (b-1)*v - (a+b-1)*w


def reversed_score(a, b, c, d, r, s):
    f, fx = divided_score(a, b, r, s)
    g, gx = divided_score(c, d, r, s)
    return f*gx < g*fx


def failure_witness(a, b, c):
    # Locate x**a = (b-a)(b-c)/((a+b)(a+b-c)) by integer bisection.
    h, k, D = b-a, b-c, (a+b)*(a+b-c)
    for bits in (12, 24, 48, 96):
        s = 1 << bits
        lo, hi = 0, s
        while hi - lo > 1:
            m = (lo + hi)//2
            if D*m**a < h*k*s**a:
                lo = m
            else:
                hi = m
        for r in (lo, hi):
            if not 0 < r < s:
                continue
            f, fx = divided_score(a, b, r, s)
            if fx <= (c-1)*f:
                continue
            d = max(c, a+b-c)
            while d <= 4096:
                if reversed_score(a, b, c, d, r, s):
                    return d, r, s
                d *= 2
    raise ArithmeticError(("witness", a, b, c))


def density(a, b, x):
    # Differentiate the two factors of survival separately.
    return a*x**(a-1)*(1-x**b) + b*x**(b-1)*(1-x**a)


def main():
    counts = {"positive_triples": 0, "score_checks": 0, "certified_failures": 0}
    for extra in (0, 1):
        a, b, c, d = [z+extra for z in (12, 20, 13, 40)]
        x, y = Fraction(3, 4), Fraction(4, 5)
        u, v = density(c, d, x), density(c, d, y)
        f, g = density(a, b, x), density(a, b, y)
        check(300*(u*g-v*f) > f*g > 0, ("drop", extra))
        check(not passes(a, b, c), ("test", extra))
    check(passes(2, 5, 3), "unrestricted example")
    for a, b in combinations_with_replacement(range(1, 19), 2):
        for c in range(a, b+3):
            if not passes(a, b, c):
                d, r, s = failure_witness(a, b, c)
                check(d >= c and c+d >= a+b and reversed_score(a, b, c, d, r, s),
                      (a, b, c, d, r, s))
                counts["certified_failures"] += 1
                continue
            counts["positive_triples"] += 1
            low = max(c, a+b-c)
            for d in {low, low+1, low+4, low+30, low+127}:
                for r, s in [(1, 101), (1, 3), (1, 2), (3, 4), (4, 5), (100, 101)]:
                    check(not reversed_score(a, b, c, d, r, s), (a, b, c, d, r, s))
                    counts["score_checks"] += 1
    print("Both density drops exceed 1/300")
    print("Exact checks passed", counts)


if __name__ == "__main__":
    main()
