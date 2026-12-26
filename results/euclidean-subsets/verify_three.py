#!/usr/bin/env python3
"""Exact algebra for the finite dimension-three subset bounds.

Run with python3 -IB verify_three.py or python3 -IBO verify_three.py.
Standard library only. Identities are formal over Q, with no sample cutoff.
For a half-line x >= 0, coefficient signs suffice for the tests below.
The geometric reductions, continuity and probability arguments require review.
"""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import prod


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


class Poly:
    """Sparse rational polynomial. Monomials are sorted tuples of variable names."""

    def __init__(self, terms):
        self.terms = {m: c for m, c in terms.items() if c}

    @staticmethod
    def lift(value):
        if isinstance(value, Poly):
            return value
        if not isinstance(value, (int, Q)):
            raise TypeError("exact scalars only")
        return Poly({(): Q(value)})

    def __add__(self, other):
        result = self.terms.copy()
        for m, c in self.lift(other).terms.items():
            result[m] = result.get(m, 0) + c
        return Poly(result)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-self.lift(other))

    def __rsub__(self, other):
        return self.lift(other) + (-self)

    def __mul__(self, other):
        result = {}
        for m, c in self.terms.items():
            for n, d in self.lift(other).terms.items():
                key = tuple(sorted(m + n))
                result[key] = result.get(key, 0) + c * d
        return Poly(result)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        if not isinstance(exponent, int) or exponent < 0:
            raise ValueError("expected nonnegative integer power")
        return prod([self] * exponent, start=Poly.lift(1))

    def __truediv__(self, denominator):
        return self * Q(1, denominator)


def variables(names):
    return tuple(Poly({(name,): Q(1)}) for name in names.split())


def equal(left, right, label):
    diff = (Poly.lift(left) - right).terms
    check(not diff, f"{label} residual {diff}")


def nonnegative(value, label, *, strict=False):
    """All indeterminates in such a certificate range over [0, infinity)."""
    coeffs = Poly.lift(value).terms
    check(all(c >= 0 for c in coeffs.values()), f"{label} signs {coeffs}")
    if strict:
        check(coeffs.get((), 0) > 0, f"{label} at origin")


def positive(value, label):
    nonnegative(value, label, strict=True)


def reduction_and_construction():
    bounds = {(p, q): Q(q * (p - q), p - 1)
              for p in range(2, 5) for q in range(1, p)}
    check({key for key, v in bounds.items() if v > 1} == {(4, 2)}, "rounding")
    equal(max(bounds.values()), Q(4, 3), "central value")
    x, y = variables("x y")
    equal((y - Q(1, 2))**2, y * (y - 1) + Q(1, 4), "integer cost")
    for residue in range(4):
        ell = 1 + x
        k = 4 * ell + residue
        offset, j = divmod(residue - 2, 4)
        b = [ell + offset + int(i < j) for i in range(4)]
        copies = [2 * t + 1 for t in b]
        d = [k - count for count in copies]
        D = 2 * k
        equal(sum(b), k - 2, "balanced sum")
        equal(sum(copies), D, "length")
        equal(sum(d), D, "sum of d")
        for i in range(4):
            nonnegative(b[i], "base count")
            nonnegative(copies[i] - b[i] - 1, "binary choices fit")
            positive(d[i], "positive d")
            equal(2 * (k * copies[i] - D * b[i]), D, "fractional offset")
        # Multiply H by product(d), and A_i and G by (H - 4) product(d).
        denominator = prod(d)
        cofactors = [prod(d[:i] + d[i + 1:]) for i in range(4)]
        H_num = D * sum(cofactors)
        scale = H_num - 4 * denominator
        positive(scale, "Gram scale")
        A = [4 * D * v for v in cofactors]
        for i in range(4):
            row = [scale - (A[i] + A[j]) / 2 + int(i == j) * A[i]
                   for j in range(4)]
            equal(row[i], scale, "unit diagonal")
            equal(sum(g * count for g, count in zip(row, copies)), 0, "kernel")
        equal(sum(A), 4 * H_num, "binary cost")
        # gamma squared = a / r, positive denominator, including k=4 and 6.
        a, r = ((4, 3*k**2 + 4), (1, (k+1)**2), (0, 1), (1, (k-1)**2))[residue]
        positive(r, "gamma denominator")
        nonnegative(r - 13*a, "gamma squared <= 1/13")
        equal(3*r*H_num, 4*(r-a)*scale, f"B for residue {residue}")


def weights_and_exchange():
    a, w, x = variables("a w x")
    equal(1 - (1-a**2)*(1-w**2 + a**2*(1+w)**2),
          ((1-a**2)*w - a**2)**2, "completed square (3)")
    B = Q(16, 13)
    equal((1-1/B)/4, Q(3, 64), "endpoint in (4)")
    lo = Q(433, 2000)
    hi = Q(1, 2) - lo
    positive(Q(3, 64) - lo**2, "strict rational lower bound")
    equal(hi - Q(1, 4), Q("0.0335"), "weight deviation")
    lower, upper, small = Q("0.76"), Q("1.32"), Q("0.31")
    check(lower < lo/hi and hi/lo < upper and (hi-lo)/lo < small, "exchange")
    check(lower/upper > small and small/lower < Q("0.41") < lower, "pivot")
    check(small*(1+Q("0.41")) < lower, "other coordinates")
    check(16*(hi-Q(1, 4)) < Q("0.54"), "crude T bound")
    # (1-t)/(1-2t) increases on [0,1/2), by cross multiplication.
    t, = variables("t")
    equal((1-t-x)*(1-2*t) - (1-t)*(1-2*t-2*x), x, "monotonicity")
    check(lo > Q(1, 5) and (1-lo)/(1-2*lo) > Q(4, 3), "deficit and radius")
    positive((B+x-1)*Q(16, 9) - (B+x)/4, "diagonal excess")
    equal(4*(B+x-1)*Q(9, 4)-(B+x), Q(11, 13)+8*x, "positive delta radius")


def transversal():
    # A scalar coordinate checks each inner product identity by summation.
    # The constant B is counted once. Keep the barycenter residual explicit.
    t = list(variables("t0 t1 t2"))
    t.append(1-sum(t))
    y = variables("y0 y1 y2 y3")
    B, c, u, L = variables("B c u L")
    pairs = list(combinations(range(4), 2))
    d = [v-Q(1, 4) for v in t]
    a = {(i, j): (y[i]+y[j])**2-B for i, j in pairs}
    A = sum(v*z**2 for v, z in zip(t, y))
    mu = sum(v*z for v, z in zip(t, y))
    local = [sum(t[j]*((y[i]+y[j])**2-B) for j in range(4) if i != j)
             for i in range(4)]
    for i in range(4):
        equal(local[i], A-3*B/4-d[i]*(4*y[i]**2-B)+2*y[i]*mu, "(6)")
    moment = sum(v*z for v, z in zip(d, y))
    equal(sum(y), 4*(mu-moment), "T")
    mixed = 2*sum(d[i]*d[j]*a[i, j] for i, j in pairs)
    equal(2*moment**2, sum(v**2*(4*z**2-B) for v, z in zip(d, y))+mixed,
          "energy before (6)")
    equal(sum(d[i]*(A-3*B/4-local[i]) for i in range(4))+mixed,
          -sum((d[i]+d[j])*a[i, j] for i, j in pairs)/4, "energy after (6)")
    E = 1-3*B/4-c**2
    deficit = sum(1-(z+c)**2 for z in y)
    equal(sum(a.values()), 8*E-2*deficit-4*c*sum(y)+sum(y)**2, "six excesses")
    equal(8*u**2+L**2/2-4*u*L, (4*u-L)**2/2, "cross-term square")
    factor = 8*Q(1, 4)*2*Q(13, 11)
    equal(factor, Q(52, 11), "energy factor")
    positive(5-factor*(Q(8, 13)+Q(3, 2)*Q("0.54")**2), "strict 5E margin")


def group_inequality():
    k, alpha, s, V, total_s, dot, u, g2 = variables("k alpha s V D dot u g2")
    m, B = k+2, 4*(1-g2)/3
    n = m/4 + alpha
    # dot = <W,c>, total_s = total norm deficit. For the group itself
    # the second draw is independent with replacement, including the diagonal.
    whole = m*(1-s)+(m-total_s)+4*m*u**2+4*dot-4*m*dot-8*u**2-m*B
    inside = 2*(1-s)+2*(1-s-V)-8*dot+4*u**2-B
    equal(inside, 4*(1-s-2*dot+u**2)-B-2*V, "internal average")
    residual = whole - n*inside - (n*s-total_s)
    base = m*g2-alpha*(4-B)+(4*alpha-n)*s+(3*k-2-4*alpha)*u**2+2*n*V
    equal(residual, base-(2*k-8*alpha)*dot, "signed coefficient in (10)")


def thresholds():
    x, g, u = variables("x g u")
    k = 7+x
    n = (k+5)/4
    nonnegative(n-3, "k=3 mod 4 deficit sign")
    positive(2*k-6, "linear coefficient")
    # Multiply (10) at u=gamma, s=V=0 by (k-1)^2.
    r = k-1
    equal(k+2 - Q(3, 4)*(4*r**2-Q(4, 3)*(r**2-1)) +
          (2*k-6)*r+3*k-5, 0, "endpoint for k=3 mod 4")
    positive(3*k-5 + (k-3)*r - 10*n, "contradiction from k=7")
    for residue, start, alpha in [(1, 1, Q(5, 4)), (0, 2, Q(3, 2))]:
        ell = start + x
        k = 4*ell+residue
        n = ell+2
        equal(n, (k+2)/4+alpha, "size threshold")
        nonnegative(2-(4*alpha-n), "deficit coefficient")
        nonnegative(2*k-8*alpha, "linear sign")
        positive(3*k-2-4*alpha, "quadratic sign")
        nonnegative(8*alpha/3-Q(10, 3), "constant lower bound")
        nonnegative(8*alpha-10, "linear relaxation")
        nonnegative(Q(13, 2)*k+25 - (k+2+10+3*k-2-4*alpha+10*n),
                    "quadratic relaxation")
        a, r = (1, (k+1)**2) if residue else (4, 3*k**2+4)
        nonnegative(r-36*a, "gamma <= 1/6")
        nonnegative(4*r-3*k**2*a, "k gamma <= 2/sqrt(3)")
    cap = Q("1.16")
    positive(cap**2-Q(4, 3), "rational cap")
    def envelope(z):
        return 2*cap+(Q(13, 2)*cap-10)*z+25*z**2
    equal(envelope(g), Q("2.32")-Q("2.46")*g+25*g**2, "envelope")
    end = Q(1, 6)
    for z in (0, end):
        positive(Q(10, 3)-envelope(z), "convex endpoint")
    equal((1-6*g)*envelope(0)+6*g*envelope(end)-envelope(g),
          25*g*(end-g), "chord gap")
    # k=4, exceptional sign. Use the absolute value before substituting u.
    k, n = 4, 3
    alpha = n-Q(k+2, 4)
    rhs = (Q(k+2, 13)-alpha*(4-Q(16, 13))+abs(2*k-8*alpha)*u +
           (3*k-2-4*alpha)*u**2 + 5*(4*alpha-n+2*n)*(Q(1, 13)-u**2))
    equal(rhs, -Q(3, 13)+Q(4, 41)-(41*u-2)**2/41, "k=4 square")
    positive(Q(3, 13)-Q(4, 41), "k=4 gap")


def patterns():
    for excess, expected in [(1, {(0, 0, 0, 1)}), (2, {(0, 0, 0, 2), (0, 0, 1, 1)})]:
        choices = combinations_with_replacement(range(excess+1), 4)
        check({v for v in choices if sum(v) == excess} == expected, "deficits")
    choices = combinations_with_replacement(range(1, 4), 4)
    check({v for v in choices if sum(v) == 6} == {(1, 1, 1, 3), (1, 1, 2, 2)},
          "k=4 partitions")
    v = variables("v1 v2 v3")
    x, c, w, u, g, T = variables("x c w u g T")
    equal(sum((a+b-2*c)**2 for a, b in combinations(v, 2)),
          sum(a**2 for a in v)+(sum(v)-4*c)**2-4*c**2, "three pairs")
    for d in (1, 2):
        ell = x+d
        h = 4*ell+2
        equal(2*c-(ell+1-d)*w-4*c*(ell+1), -h*c-(ell+1-d)*w, "mean shift")
        a, r = (1, h**2) if d == 1 else (4, 48*ell**2+4)
        nonnegative(d*d*r-h**2*a, "h gamma <= d")
        nonnegative(h**2*r-18**2*(ell+1)**2*a, "h >= 18 gamma (ell+1)")
        if d == 2:
            nonnegative(r-49*a, "gamma <= 1/7")
            nonnegative(3*h-10*(ell+1), "h/(ell+1) >= 10/3")
    equal(3-4*u**2+1-9*(g**2-u**2)+5*(g**2-u**2), 4*(1-g**2),
          "three larger groups")
    ell = x+1
    k = 4*ell
    plus, minus = -k*c-ell*T, k*c+(ell+1)*T
    equal(plus+minus, T, "unweighted means")
    equal((ell+1)*plus+ell*minus, -k*c, "weighted means")
    # The proposed cancellation fails. Certify the exact surviving term,
    # including its sign, then verify the replacement using only the larger pair.
    residual = ((ell+1)*plus**2 + ell*minus**2
                - (2*ell+1)*(k**2*c**2+ell*(ell+1)*T**2))
    equal(residual, 4*k*ell*(ell+1)*c*T, "uncancelled numerator")
    check(bool(residual.terms), "cross term must be nonzero as a polynomial")
    equal(plus, -ell*(4*c+T), "larger pair")
    # The energy estimate gives (11/4)||T||^2 <= sum a. Retain the
    # signed dot product in the six-excess identity. All deficits are >= 0.
    equal(Q(52, 11)*Q(1, 13), Q(4, 11), "uniform energy constant")
    deficit, vplus, vminus = variables("deficit vplus vminus")
    sum_a = 8*(g**2-c**2)-2*deficit-4*c*T+T**2
    equal(16*g**2-(4*c+T)**2,
          2*(sum_a-Q(11, 4)*T**2)+4*deficit+Q(5, 2)*T**2,
          "signed energy repair")
    # Here T denotes the mean T_0. The squared random sum has the extra
    # variance vplus+vminus by independent choices from the four groups.
    average = (4*c+T)**2+vplus+vminus
    gap = ell**2*average - (plus**2+vplus)
    equal(gap, (ell**2-1)*vplus+ell**2*vminus, "variance comparison")
    nonnegative(gap, "larger pair dominated for every ell >= 1")
    equal(4*k**2, Q(4, 3)*(3*k**2+4-4), "k squared gamma squared = B")


def triple_law():
    t, s, z, b, r = variables("t s z b r")
    equal((3-2*t)*s**2+2*s*(-t*s), (3-4*t)*s**2, "top tie")
    equal(sum((z+sign*r*b)*(1-z-sign*r*b) for sign in (-1, 1))/2,
          z*(1-z)-r**2*b**2, "two-point deficits")
    equal(Q(1, 4)-z*(1-z), (z-Q(1, 2))**2, "deficit cap")
    equal(3-3*Q(1, 4), Q(9, 4), "second moment threshold")
    # Work pointwise on the entire hyperplane sum z_i = 3. Discard no
    # terms except multiples of delta, whose expectation vanishes after mixing.
    Z = list(variables("z0 z1 z2 z3"))
    Z.append(3-sum(Z))
    delta = sum(v**2 for v in Z)-Q(9, 4)
    pairs = list(combinations(range(5), 2))
    weights = {ij: (1-Q(2, 3)*sum(Z[i] for i in ij))**2 for ij in pairs}
    equal(sum(weights.values()), 1+Q(4, 3)*delta, "total omitted-pair mass")
    for i in range(5):
        for j in range(i, 5):
            # Direct enumeration of triples containing both indices.
            mass = sum(p for pair, p in weights.items() if i not in pair and j not in pair)
            target = Q(8, 9)*Z[i]*Z[j]
            if i == j:
                target += Q(4, 3)*Z[i]*(1-Z[i])
            equal(mass, target + (Q(8, 9) if i == j else Q(4, 9))*delta,
                  f"selection moment {i},{j}")
    equal(Q(4, 3)*sum(v*(1-v) for v in Z), 1-Q(4, 3)*delta, "trace budget")
    equal(3+6*Q(-1, 3), 1, "tetrahedron triple")


if __name__ == "__main__":
    for section in (reduction_and_construction, weights_and_exchange, transversal,
                    group_inequality, thresholds, patterns, triple_law):
        section()
        print("PASS", section.__name__)
