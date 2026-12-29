#!/usr/bin/env python3
"""Exact identities for the transition proof and a rational enclosure at n=7.

Uses only the Python standard library. The symbolic variables N,H are
independent, with H=n+2a at specialization. No floating-point comparisons.
"""
from fractions import Fraction as F
from sys import argv


def require(condition, message):
    if not condition:
        raise ValueError(message)


# Sparse integer polynomials in N and H.
def add(p, q):
    r = p.copy()
    for k, v in q.items():
        r[k] = r.get(k, 0) + v
    return {k: v for k, v in r.items() if v}


def mul(p, q):
    r = {}
    for (i, j), v in p.items():
        for (k, l), w in q.items():
            key = i + k, j + l
            r[key] = r.get(key, 0) + v*w
    return {k: v for k, v in r.items() if v}


def lift(x):
    if isinstance(x, Rat):
        return x
    if isinstance(x, int):
        return Rat({(0, 0): x} if x else {})
    raise TypeError(x)


class Rat:
    def __init__(self, p, q=None):
        self.p = p
        self.q = {(0, 0): 1} if q is None else q
        require(bool(self.q), "zero formal denominator")

    def __add__(self, other):
        b = lift(other)
        return Rat(add(mul(self.p, b.q), mul(self.q, b.p)), mul(self.q, b.q))

    __radd__ = __add__

    def __neg__(self):
        return Rat({k: -v for k, v in self.p.items()}, self.q)

    def __sub__(self, other):
        return self + (-lift(other))

    def __rsub__(self, other):
        return lift(other) - self

    def __mul__(self, other):
        b = lift(other)
        return Rat(mul(self.p, b.p), mul(self.q, b.q))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = lift(other)
        return Rat(mul(self.p, b.q), mul(self.q, b.p))

    def __rtruediv__(self, other):
        return lift(other) / self


def same(p, q, name):
    discrepancy = lift(p) - lift(q)
    require(not discrepancy.p, f"{name} failed: {discrepancy.p}")


def symbolic(jacobi, even, bad):
    n = Rat({(1, 0): 1})
    h = Rat({(0, 1): 1})

    def edge(k, stars=0):
        # Monic edge of index n+k for a+stars.
        j = n + k
        v = h + k + 2*stars
        return j*v/((j+v-1)*(j+v+1)) if jacobi else j/2

    def eigen(k):
        return (n+k)*(h+k+1) if jacobi else 2*(n+k)

    def delta(k):
        u, v = n+k, h+k
        if jacobi:
            d = (v-1)/((u+v-3)*(v+1))
            return d*2*(u-1)/u if even else d
        return (u-1)/u if even else lift(1)/2

    e, d, d2 = edge(-1), delta(0), delta(2)
    factor = eigen(0)/eigen(-2)
    if even:
        same(factor*(e-d), e, "even polynomial collision")
        same(factor*e*(n-2)/(n*(n-1)), edge(-3, 2)/(n-3),
             "even derivative at limiting coefficient")
    else:
        same(factor*(e-d)*(n-2)/n, edge(-2, 1), "odd common collision")
    large = edge(0)*d/(e-d) - d2
    if jacobi:
        upper = d2*(1+(n+h+1)*d2)/((n+h+3)*(edge(1)-d2))
        if even:
            expected = 2*((3*n+2)*h+n-2)/((n-2)*(h-1)*(n+2)*(h+3))
            top = 2/(n*(h+1))+4*(n+1)/(n*(n+2)*(h+3))
            gap = 2*((4*n+8)*h*h+(2*n*n+8)*h+(n-2)*(6*n+8))
            gap = gap/(n*(n-2)*(h-1)*(n+2)*(h+1)*(h+3))
        else:
            expected = 2/((n-2)*(h+3))
            top = 2/(n*(h+3))
            gap = 4/(n*(n-2)*(h+3))
    else:
        upper = d2*(1+2*d2)/(2*(edge(1)-d2))
        if even:
            expected = (3*n+2)/((n-2)*(n+2))
            top = (3*n+4)/(n*(n+2))
            gap = 4/(n*(n-2))
        else:
            expected = 1/(n-2)
            top = 1/n
            gap = 2/(n*(n-2))
    if bad and jacobi and even:
        gap = gap + 1/(n+h)
    same(large, expected, "two-step threshold difference")
    same(upper, top, "Riccati upper bound at n+2")
    same(large-upper, gap, "positive gap")
    print("Jacobi" if jacobi else "Hermite", "even" if even else "odd",
          "polynomial identities passed")


def enclose(t, depth=140):
    # r_depth is strictly between 0 and B_depth/t.
    def b(j):
        return F(j*j, (2*j-1)*(2*j+1))
    require(t > 0 and depth > 6, "invalid enclosure parameters")
    lower, upper = F(0), b(depth)/t
    for j in range(depth-1, 5, -1):
        lower, upper = b(j)/(t+upper), b(j)/(t+lower)
    require(0 < lower < upper, "enclosure reversed")
    return t*lower, t*upper


def main():
    require(argv[1:] in ([], ["--bad"]), "usage: transition_check.py [--bad]")
    for jacobi in (False, True):
        for even in (False, True):
            symbolic(jacobi, even, bool(argv[1:]))
    left, right = F(159036544329, 10**12), F(159036544330, 10**12)
    target = F(6, 11*8)
    require(F(36, 143)-target == F(105, 572), "critical coefficient")
    require(enclose(left)[1] < target < enclose(right)[0], "interval missed transition")
    print(f"Degree 7, a = 0, {left} < t_7 < {right}")
    print("All exact checks passed")


if __name__ == "__main__":
    main()
