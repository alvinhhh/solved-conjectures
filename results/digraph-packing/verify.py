"""Exact arithmetic and finite digraph checks for Wojda's packing bound.

Run with python3 -IB verify.py or python3 -IBO verify.py. No input files.
Equation numbers refer to the accompanying proof. See scope.md for coverage.
"""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial, perm


def require(condition, *context):
    if not condition:
        raise ValueError(" ".join(map(str, context)))


def equal(actual, expected, *context):
    require(actual == expected, *context, "got", actual, "expected", expected)


class Poly:
    """Sparse polynomials in x,y over the rationals, with no degree cutoff."""

    def __init__(self, terms):
        self.terms = {key: c for key, c in terms.items() if c}

    @staticmethod
    def lift(value):
        if isinstance(value, Poly):
            return value
        require(isinstance(value, (int, F)), "nonrational coefficient", value)
        return Poly({(0, 0): value})

    def __add__(self, other):
        out = self.terms.copy()
        for key, c in self.lift(other).terms.items():
            out[key] = out.get(key, 0) + c
        return Poly(out)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1) * other

    def __rsub__(self, other):
        return other + (-1) * self

    def __mul__(self, other):
        out = {}
        rhs = self.lift(other).terms
        for (i, j), a in self.terms.items():
            for (k, l), b in rhs.items():
                key = i + k, j + l
                out[key] = out.get(key, 0) + a * b
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        require(isinstance(exponent, int) and exponent >= 0, "power", exponent)
        result = self.lift(1)
        for _ in range(exponent):
            result = result * self
        return result


X, Y = Poly({(1, 0): 1}), Poly({(0, 1): 1})


def identity(lhs, rhs, *context):
    equal(Poly.lift(lhs).terms, Poly.lift(rhs).terms, *context)


def positive(value, *context, strict=True):
    """Certify the sign for all x,y >= 0 by coefficients in the power basis."""
    terms = Poly.lift(value).terms
    require(all(c >= 0 for c in terms.values()), *context, "negative coefficient", terms)
    if strict:
        require(terms.get((0, 0), 0) > 0, *context, "zero constant", terms)


def target(n, q):
    return 2*n - q - 1


def pair_margin(n, q, d, R):
    return 2*(target(n, q) - d) - (n-1)*(R-1) - (d//2)*max(0, d-1-R)


def reduction():
    """Section 1. Separate uniform inequalities from a finite floor check."""
    m = 2 + X
    positive(2*m*(2*m-1) - m*target(2*m, 2), "n=2m product")
    for n, expected in ((5, (4, 2)), (7, (4, 4)), (9, (4, 2))):
        q = n//2
        c = n-q+2
        equal(tuple(pair_margin(n, q, c-R, R) for R in (2, 1)), expected, "(2)", n)

    # Write q-t = g and r = I(m-1) + r', with r' <= m-2.
    # This certifies floor((g+r')/(m-1)) <= ceil(g/2) for both parities.
    m = 3 + Y
    for parity in (0, 1):
        g = 2*X + parity
        positive((X+parity+1)*(m-1) - g - (m-2), "floor bound", parity)
    for q, n0 in ((2, 7), (3, 9)):
        n = n0 + X
        positive(2*target(n, q) - 3*n, "average degree", q)
    for n0, qmax, dmax in ((7, 3, 4), (10, 5, 5)):
        n = n0 + X
        # t=2, d < c and floor((q-2+r)/(m-1)) <= 1+floor((q-2)/2).
        equal(4 + (qmax-2)//2, dmax, "two-vertex degree cap", n0)
        for d, R in product(range(2, dmax+1), (1, 2)):
            positive(pair_margin(n, qmax, d, R), "(2) tail", n0, d, R)

    # Initial sparse sets in the two applications of subset exchange.
    t = 3 + X
    n = 2*t + Y
    positive((n-2)*(n-3) - (n-1)*(t-2), "m=2 first pool")
    P = n-t-1
    positive(P-2-(t-3), "m=2 second pool size", strict=False)
    positive(P*(P-1) - (P+1)*(P-2), "m=2 second pool")
    n = 3*t + Y
    positive(n-3 - 2*(t-2), "m>=3 first pool", strict=False)
    positive(n-t-2 - 2*(t-3), "m>=3 second pool", strict=False)

    cases = 0
    for m in range(2, 14):
        for n in range(2*m, 6*m+2):
            q, r = divmod(n, m)
            b = target(n, q)
            for t in range(1, q+1):
                p = n-t
                Q = p//(m-1)
                c = 2*t + Q-q
                label = ("reduction", m, n, t)
                require(p >= 2*(m-1) and Q >= q and 0 <= c <= n, label)
                equal(b-c, target(p, Q), label)
                require(b-c >= p-1, label)
                if m == 2:
                    equal(c-t, n-q, label)
                    equal(b-c, p-1, label)
                else:
                    I = int(r == m-1)
                    require(c-t <= q+I, label)
                    require(Q-q-I <= (q-t+1)//2, label)
                    for d in range(q+I, c):
                        if 2*b <= n*d and n > 2*m and t <= 2:
                            require(t == 2 and pair_margin(n, q, d, c-d) > 0, label, d)
                cases += 1
    print("Reduction:", cases, "residual parameter triples and uniform inequalities")


def scaled_leaf(N, M, D, K, h, saving, k=0):
    """2(N-1)(N-2) times the margin, directly from (6), (7), (8)."""
    b0 = K-h
    W = (D+1)*b0 - D*(N-k) if saving else (D-1)*b0
    ordinary = 2*(N-2)*(N-M)*b0
    extra = (N-M)*W
    markers = 2*(N-1)*(N-2)*h + 2*(N-2)*(h-k)*(D-2)
    return 4*N*(N-1)*(N-2) - ordinary - extra - markers


def regular_isolates():
    # Check all marker counts, at all endpoints of the two affine pieces of (9).
    count = 0
    for M, q0 in ((3, 5), (4, 4)):
        q = q0 + X
        n = M*q + Y
        for d in range(4):
            for s in range((d+1)//2, d+1):
                N, K = n-s-1, target(n, q)-d
                c0 = (d*(s+1)+1)//2 - d
                cap = s*q-d
                positive(cap-c0, "(9) endpoint order", M, d, s, strict=False)
                for l in range(s+1):
                    for h, loss in ((0, c0), (c0, c0), (cap, cap)):
                        free = (N-M+1+l)*(K-loss)
                        gap = max(1, s)*(2*N*(N-1)-free) - (N-1)*(s-l)*h
                        positive(gap, "(9)", M, d, s, l, count)
                        count += 1
    return count


def regular_leaves():
    # The displayed rows give the coefficients of 1, y, y^2 in ascending x order.
    table = {
        "A": ((357, 216, 31), (93, 29), (6,)),
        "B": ((324, 212, 56, 8), (99, 45, 6), (6, 1)),
        "C": ((138, 119, 41, 6), (51, 29, 5), (4, 1)),
        "D": ((171, 662, 284, 33), (177, 124, 20), (12, 3)),
    }
    for name, M, q0, shift, c in (
        ("A", 3, 4, 2, 2), ("B", 4, 4, 4, 4),
        ("C", 3, 4, 3, 3), ("D", 3, 6, 4, 4),
    ):
        q = q0 + X
        N = M*q - shift + Y
        K = 2*N + c - q
        H = {"A": q-1, "B": 3*q-3, "C": 2*q-2, "D": 9+q*F(1, 3)}[name]
        saving = name != "A"
        base = scaled_leaf(N, M, q, K, 0, saving)
        slope = base - scaled_leaf(N, M, q, K, 1, saving)
        positive(slope, name, "coefficient of h in cost")
        if saving:
            identity(slope, (q+2*M-7)*N+(M-4)*(q-3), name, "h")
            positive(scaled_leaf(N, M, q, K, 0, True, 1) - base, name, "k")
        else:
            identity(slope, (q+1)*N-q-3, name, "h")
        margin = scaled_leaf(N, M, q, K, H, saving)
        expected = {(i, j): a for j, row in enumerate(table[name]) for i, a in enumerate(row)}
        identity(margin * (3 if name == "D" else 1), Poly(expected), name, "table")
        positive(margin, name, "margin")

        for d in range(4):
            for s in range((d+1)//2, d+1):
                row = "A" if d <= 1 else "B" if M == 4 else "C" if s <= 2 else "D"
                if name != row:
                    continue
                require(shift >= s+1 and c >= 2*s+1-d, name, "N,K", d, s)
                if name == "D":
                    n = 3*q+2
                    positive(n - 3*(2*target(n, q)-3*n), "row D averaging")
                else:
                    positive(H-(s*q-d), name, "h bound", d, s, strict=False)


def regular_exceptions():
    for n in range(12, 18):
        q, r = divmod(n, 3)
        b, D = target(n, q), q-1+int(r == 2)
        if n <= 13:
            require(n*D < 2*b, "excluded order", n)
            continue
        if n <= 16:
            isolate_cap = 1+(n-1)//2-q
            require(n*isolate_cap < 2*b, "excluded isolate", n)
        N, K = n-4, b-3
        if n <= 16:
            high = 2*b-3*n
            require(D == 4 and 4*high < 2*(n-high), "degree-four neighbors", n)
            require(K <= 2*N, "small K", n)
            margin = scaled_leaf(N, 3, D, 2*N, 7, True)
            equal(margin, 2*N*N-19*N+7, "small margin", n)
        else:
            H = 9 + D*(2*b-3*n)//n
            equal((D, N, K, H), (5, 13, 25, 10), "order 17")
            margin = scaled_leaf(N, 3, D, K, H, True)
            equal(margin, 14, "order 17 margin")
        require(margin > 0, "small m=3 margin", n)


def regular_finite():
    """Re-evaluate (6)-(8) as fractions before relaxing m, h, k or K."""
    count = 0
    for m, q in product((3, 4, 5), range(4, 8)):
        for r in range(m):
            n, D = m*q+r, q-1+int(r == m-1)
            b = target(n, q)
            for d in range(4):
                if d+(n-1)*D < 2*b or n*d > 2*b:
                    continue
                for s in range((d+1)//2, d+1):
                    N, K = n-s-1, b-d
                    for j in range(s*(s-1)+1):
                        cap = s*D-d-2*j
                        if d == 3:
                            if m == 3 and 14 <= n <= 16:
                                cap = min(cap, 3*s-2-2*j)
                            else:
                                cap = min(cap, 4*s-3+D*(2*b-3*n)//n)
                        for h in range(cap+1):
                            if 2*(d+h+j) < d*(s+1):
                                continue
                            b0 = K-h-j
                            for k in range(h+1):
                                W = (D+1)*b0-D*(N-k) if d >= 2 else (D-1)*b0
                                if W < 0:
                                    continue
                                free = F((N-m)*b0, N-1) + F((N-m)*W, 2*(N-1)*(N-2))
                                marked = h+F((h-k)*(D-2), N-1)
                                gap = 2*N - free - marked
                                label = ("rational leaf", m, n, d, s, j, h, k)
                                require(gap > 0, label, gap)
                                equal(2*(N-1)*(N-2)*gap,
                                      scaled_leaf(N, m, D, K-j, h, d >= 2, k), label)
                                count += 1
    return count


def cycle_markers():
    """The ordered-pair bound (8) for the three degree-two prescriptions."""
    incoming, outgoing = X, Y
    total = incoming+outgoing
    identity(incoming*(incoming-1)+outgoing*incoming, incoming*(total-1),
             "one incoming and one outgoing arc")
    for sink in (True, False):
        # Choose the smaller external semidegree, breaking ties toward a sink.
        incoming, outgoing = (X, X+Y) if sink else (X+Y+1, X)
        total = incoming+outgoing
        charge = 2*(incoming if sink else outgoing)
        pairs = charge*(incoming-1 if sink else incoming)
        positive(total-charge, "alternating cycle charge", sink, strict=False)
        positive(incoming*(total-1)-pairs, "alternating cycle pairs", sink, strict=False)


def source_sizes():
    """Numerical implications of the choices of leaves in Section 3."""
    for s in (1, 2, 3):
        m = 2*s + X
        n = 2*m + Y
        positive(m*(n-s-1-m) - 2*s*n + 4*s*m, "m>=2s", s, strict=False)

    # With two markers and m=3, use t_1 <= n/3. A singleton costs at
    # most t_1 - 2 in the smaller tree, an independent pair at most t_1 - 3.
    n = 6 + X
    first = n*F(1, 3)
    positive(n-6 - 2*(first-2), "one exposed parent, m=3", strict=False)
    positive(n-6 - 2*(first-3), "pair in first tree, m=3")
    # A singleton from an edge or a four-vertex path contributes (a-2)/2.
    for a in (2, 4):
        b = a + X
        n = a + 2*b + Y
        positive(n-6 - (a-2) - 2*(b-2), "two singletons", a, strict=False)
        positive(n-7 - (a-2) - 2*(b-3), "singleton and pair", a)
    a = 3 + X
    positive(2*a+Y-5 - 2*(a-3), "pair, m=2")
    positive(8+X-5 - 2, "path, m=2")

    # Three markers, with the pair in one of the first three trees.
    for m in (4, 5):
        n = 2*m + X
        positive(m*(n-m-4) - 4*n + 10*m, "first two trees", m)
        for a, b in ((2, 2), (2, 4), (4, 4)):
            n = a+(m-1)*b+X
            positive((m-2)*(n-m-4 - (a-2) + 6) - 2*(n-a-b), "third tree", m, a, b)
        for paths in range(4):
            n = 2*m+2*paths+X
            positive(n-m-4 - 2*paths, "three singletons", m, paths, strict=False)
    a, b = 3+X, 3+X+Y
    n = a+2*b
    positive(n-7 - (2*a+b-8), "pair and nonstar")
    positive(n-7 - 2*(b-4), "three leaves of a star")
    for m, n0 in ((2, 9), (3, 14)):
        positive(n0+X-2*m-1 - 4, "extra cycle", m, strict=False)


def greedy_deletions():
    # Propagate every integer possibility between the average-degree lower
    # bound and the previous maximum. This can include unrealizable sequences.
    rows = (
        (5, 1, 0, 4), (6, 1, 0, 5), (7, 2, 0, 4), (8, 2, 0, 5), (9, 2, 4, 6),
        (6, 3, 0, 1), (7, 3, 0, 2), (8, 3, 0, 3),
        (9, 5, 0, 1), (10, 5, 0, 2), (11, 5, 0, 3),
    )
    for n, steps, first, upper in rows:
        states = {(target(n, n//2), n-n//2)}
        for i in range(steps):
            p = n-i
            states = {(b-d, d) for b, cap in states
                      for d in range(max((2*b+p-1)//p, first if i == 0 else 0),
                                     min(cap, b)+1)}
        require(states, "no deletion sequences", n, steps)
        equal(max(b for b, _ in states), upper, "greedy bound", n, steps)
        p = n-steps
        for b, cap in states:
            gap = p*(p-1) - (n-2)*b
            require(gap > 0 or (steps <= 2 and gap == 0 and cap <= 3),
                    "residual product or degree", n, steps, b, cap)
        equal((n-2)*upper == p*(p-1), steps <= 2, "product equality", n, steps)
    equal(max(2*i+(5-2*i)**2//4 for i in range(3)), 6, "no directed path")
    return len(rows)


def two_isolates():
    # Section 5.1. After the greedy cases, the inequalities depend on parity.
    for r in (0, 1):
        q = 3 + X
        n = 2*q+r
        b = target(n, q)
        positive(2*(n-1)-b, "no markers", r)
        positive(2*(n-2)-(b-1), "one active marker", r)
        q = 4 + X
        n = 2*q+r
        positive(2*(n-3)-(target(n, q)-2), "two active markers", r)
        q = 5 + X
        n = 2*q+r
        b, N = target(n, q), n-3
        positive(2*(n-3)-(b-1), "one isolated marker", r)
        positive(2*N*(N-1)-N*(b-3), "one of each marker", r)
        q = 6 + X
        n = 2*q+r
        N = n-3
        positive(2*N*(N-1)-(N+1)*(target(n, q)-3), "two isolated markers", r)

    # At n=7 the one-isolate estimate needs one of three strict savings.
    N, K = 4, 8
    for h in range(7):
        for j in range(3):
            b0 = K-h-j
            if b0 < 0:
                continue
            for a0, H in ((N-2, h), (N-1, h-1 if j == 0 else h)):
                require(F(a0*b0, N-1)+H < 2*N, "isolated reserve at 7", h, j, a0, H)

    # At n=9 the degree sum fixes one degree two and eight degrees three.
    equal(2*target(9, 4), 2+8*3, "degree sum at 9")
    require(target(9, 4)-2 < 2*(9-3), "one isolated marker at 9")
    equal(F(6*(11-2), 5)+1, F(59, 5), "one active marker at 9")
    for n in (9, 10, 11):
        b, N = target(n, n//2), n-3
        minimum = 2 if n == 9 else 1
        degree_sum = 8 if n == 9 else 6
        for h, j in product(range(b+1), range(3)):
            if 4+h+2*j < degree_sum:
                continue
            require(h+j >= minimum, "triple minimum coverage", n, h, j)
            if h+j == minimum:
                equal(h, 0, "closed triple", n)
        require((N+1)*(b-2-minimum-1) < 2*N*(N-1), "outside triple case", n)
        require((n-7)*(b-3) < N*(N-1), "triple residual product", n)
        for isolates in (3, 4):
            active = n-isolates
            require(active >= 5 and 2*(n-2) > 2*active, "active vertices", n, isolates)
            for ones in range(active+1):
                threes = 2*(n-2)-2*active+ones
                if ones+threes <= active:
                    require(threes >= 2 and (threes > 2 or ones == 0),
                            "maximum degree three", n, isolates, ones)


def base_margin(n, q, d, s, D):
    N, K = n-s-1, target(n, q)-d
    # Multiply (6) by z after cancelling A_* = N-2.
    return 4*N*(N-1) - (2*(N-2)+(D-1))*K


def two_table(q, r):
    """Margins in the order of Section 5.3, before small-order corrections."""
    n = 2*q+r
    b, D = target(n, q), n-q-1
    none = base_margin(n, q, 0, 0, D+2)
    edge = base_margin(n, q, 1, 1, D+1)
    N = n-2
    z, f = 2*(N-1), 2*N-5+D
    reciprocal = base_margin(n, q, 2, 1, D) - (D-2)*(z-f+2*(D-3))
    one = base_margin(n, q, 1, 1, D)
    h = D-1
    exposed = one - h*(z-f) + z - 2*(h-1)**2
    N = n-3
    z, f, K = 2*(N-1), 2*N-5+D, b-2
    path = 2*N*z*(N-2) - ((N-3)*f+4*(N-2))*(K-2)
    # Use (7) at h=D+3, k=0. The saving in (14) is one unit.
    h = D+3
    W = (D+1)*(K-h) - D*N
    mixed = 2*N*z - 2*(N-2)*(K-h) - W - z*(h-1) - 2*h*(D-2)
    return none, edge, reciprocal, one, exposed, path, mixed


def two_tails():
    table = (
        ((14, 7, 1), (3, 4, 1)),
        ((10, 5, 1), (0, 2, 1)),
        ((30, 12), (23, 7)),
        ((20, 8, 1), (12, 5, 1)),
        ((28, 10), (19, 5)),
        ((44, 54, 20, 2), (39, 40, 15, 2)),
        ((13, 6, 2), (4, 4, 2)),
    )
    # With h <= D-1 the edge contribution is absorbed in f*h.
    N, D = 3+X, 2+Y
    positive((2*N-5+D) - (N-1+(D-1)-1), "edge orientation")
    for r in (0, 1):
        q = 4 + X
        rows = two_table(q, r)
        equal(len(rows), len(table), "table length")
        for i, margin in enumerate(rows):
            expected = Poly({(j, 0): c for j, c in enumerate(table[i][r])})
            identity(margin, expected, "Section 5.3", r, i+1)
            if (r, i) == (1, 1):
                positive(two_table(5+X, r)[i], "edge beyond order nine")
            else:
                positive(margin, "Section 5.3", r, i+1)

        n = 2*q+r
        D, K = n-q-1, target(n, q)-1
        # (12) for h>0 improves strictly on B_*-2K by at least 2h.
        lower = rows[3]-2*K
        identity(lower, (X**2+2*X, X**2-X-12)[r], "(12)", r)
        start = (4, 8)[r] + X
        tail = two_table(start, r)[3] - 2*(target(2*start+r, start)-1)
        positive(tail, "(12) tail", r, strict=False)
        positive(D-3, "(12) slope", r, strict=False)
        positive(base_margin(n, q, 2, 1, D), "reciprocal at h=0", r)
        # The h=1 endpoint of (13) saves f over the base cost.
        positive(2*(n-2)-5+D, "(13) first endpoint", r)
        # In (16), retaining h and k gives slopes D-3 and 4-D.
        N = n-3
        z, f = 2*(N-1), 2*N-3+D
        identity(z-f+2*(D-2), D-3, "(16) h", r)
        identity(D-2*(D-2), 4-D, "(16) k", r)
        positive(f-z, "(16) internal arc", r)

    for q, expected in enumerate((3, 4, 14, 24), 4):
        n = 2*q+1
        K, D = target(n, q)-1, q
        base = base_margin(n, q, 1, 1, D)
        margins = [base-h*(3-D)-2*min(K-h, h*(h-1)) for h in range(D)]
        equal(min(margins), expected, "(12) minimum", n)
    equal(base_margin(9, 4, 1, 1, 4), 12, "edge at order nine")
    equal(two_table(4, 0)[6] - (4-3)*2*(3-1), 9, "(16) correction at eight")


def two_small():
    """Re-evaluate the unsimplified leaf bounds over integer parameters."""
    tested = 0
    ties = set()
    for n in range(5, 18):
        q = n//2
        b = target(n, q)
        possible = set()
        for kind, d, s in (("none", 0, 0), ("edge", 1, 1), ("one", 1, 1),
                           ("reciprocal", 2, 1), ("mixed", 2, 2)):
            D = n-q-1
            if kind in ("none", "edge") and n not in (5, 7, 9):
                D += 2-d
            if d+(n-1)*D < 2*b:
                continue
            possible.add(kind)
            N, K = n-s-1, b-d
            require(N >= 3, "free order", n, kind)
            for j in range(s*(s-1)+1):
                for h in range(s*D-d-2*j+1):
                    if d == s == 2 and n*(h-4) > D*(2*b-2*n):
                        continue
                    b0 = K-h-j
                    if b0 < 0:
                        continue
                    ordinary = F((N-2)*b0, N-1)
                    W = (D-1)*b0
                    free = ordinary + F(W, 2*(N-1))
                    label = ("leaf", n, kind, j, h)
                    if kind == "mixed":
                        for k in range(h+1):
                            if j == 0 and (k == 0 or k == h):
                                continue
                            W7 = (D+1)*b0-D*(N-k)
                            marker = h-int(j == 0)+F((h-k)*(D-2), N-1)
                            if n == 7 and free+marker >= 2*N:
                                ties.add((j, h, k, W, W7))
                            bound = ordinary + F(min(W, W7), 2*(N-1)) + marker
                            require(bound < 2*N, label, k, bound)
                            tested += 1
                        continue
                    if kind == "none":
                        marker = 0
                    elif kind == "edge":
                        marker = F(h, 2)*(1+F(h-1, N-1))
                    elif kind == "one":
                        safe = h+F(min(b0, h*(h-1)), N-1)
                        exposed = h-1+F((h-1)**2, N-1) if h else 0
                        marker = max(safe, exposed)
                    else:
                        marker = h+F(h*(D-3), N-1)
                    require(free+marker < 2*N, label, free+marker)
                    tested += 1
        if n <= 7:
            equal(possible, {5: set(), 6: {"none", "edge"},
                             7: {"reciprocal", "mixed"}}[n], "feasible cases", n)
        else:
            D, N, b0 = n-q-1, n-3, b-4
            path = F((N-3)*b0, N-1)*(1+F(D-1, 2*(N-2))) + F(2*b0, N-1)
            require(path < 2*N, "(15)", n)
            tested += 1

    equal(ties, {(0, 4, 1, 8, 7)}, "order seven tie")
    # At order eight, allow both residual arcs to force the same move.
    N, D = 5, 3
    for b0 in range(target(8, 4)-2+1):
        for W in range((D-1)*b0+1):
            for P in range(W+1):
                L = W-P
                cost = F(2*b0, N-1)+F(2*max(P, L), (N-1)*(N-2))
                bound = F((N-2)*b0, N-1)+F(W, 2*(N-1))
                require(cost <= bound, "order eight cycle", b0, P, L)
                tested += 1
    return tested


def arithmetic():
    reduction()
    cycle_markers()
    source_sizes()
    count = regular_isolates()
    regular_leaves()
    regular_exceptions()
    print("m >= 3:", count, "isolate endpoints, polynomial rows A-D, orders 12-17 and",
          regular_finite(), "rational leaf checks")
    rows = greedy_deletions()
    two_isolates()
    two_tails()
    tests = two_small()
    print("m = 2:", rows, "greedy rows, both parity tables and", tests, "finite leaf checks")


# Digraphs are sets of ordered pairs on range(n). Opposite arcs are distinct.
def path(start, stop):
    return {(i, i+1) for i in range(start, stop-1)}


def cycle(start, stop):
    return path(start, stop) | {(stop-1, start)}


def degree(E, v):
    return sum(v in e for e in E)


def incident(E, vertices):
    return sum(a in vertices or b in vertices for a, b in E)


def induced(E, vertices):
    return {(a, b) for a, b in E if a in vertices and b in vertices}


def validate(n, m, A, B, excess=0):
    require(n >= 2*m >= 4, "orders", n, m)
    require(all(0 <= a < n and 0 <= b < n and a != b for a, b in A | B),
            "invalid arc", n, m)
    equal((len(A), len(B)), (n-m, target(n, n//m)+excess), "arc counts", n, m)


def conflicts(A, B, f):
    return {(a, b) for a, b in A if (f[a], f[b]) in B}


def verify_packing(n, A, B, f):
    equal(set(f), set(range(n)), "domain")
    equal(set(f.values()), set(range(n)), "range")
    require(not conflicts(A, B, f), "invalid packing", f)


def extend(n, A, B, fixed):
    """Small, bounded search for a witness extending a prescribed partial map."""
    vertices = set(range(n))
    require(fixed.keys() <= vertices and set(fixed.values()) <= vertices, "fixed vertices")
    equal(len(set(fixed.values())), len(fixed), "fixed injection")
    require(not conflicts(induced(A, fixed), B, fixed), "fixed coincidence")
    order = sorted(vertices-fixed.keys(), key=lambda a: (-degree(A, a), a))
    f = fixed.copy()
    nodes = 0

    def place(i):
        nonlocal nodes
        nodes += 1
        require(nodes <= 2048, "search limit", n, fixed)
        if i == len(order):
            return True
        a = order[i]
        for b in sorted(vertices-set(f.values())):
            if any(((a, u) in A and (b, v) in B) or ((u, a) in A and (v, b) in B)
                   for u, v in f.items()):
                continue
            f[a] = b
            if place(i+1):
                return True
            del f[a]
        return False

    require(place(0), "no extension", n, fixed)
    verify_packing(n, A, B, f)


def exchange():
    """Test all eligible one- and two-vertex starts on four vertices."""
    V = frozenset(range(4))
    arcs = tuple(permutations(range(4), 2))
    subsets = [frozenset(S) for size in range(5) for S in combinations(V, size)]
    internal = {S: sum(1 << i for i, (a, b) in enumerate(arcs) if a in S and b in S)
                for S in subsets}
    starts = [(W, U, [(W-{a}) | {b} for a in W for b in U-W])
              for W in subsets if len(W) in (1, 2) for U in subsets if W < U]
    counts = [0, 0, 0]
    for mask in range(1 << len(arcs)):
        size = {S: (mask & bits).bit_count() for S, bits in internal.items()}
        total = size[V]
        cover = {S: total-size[V-S] for S in subsets}
        for W, U, moves in starts:
            w = len(W)
            if size[W] >= w or cover[W] >= cover[U]:
                continue
            p = len(V)-w
            for k in range(1, w+3):
                if not cover[W] < k <= cover[U]:
                    continue
                if k > w and total < p-1+k:
                    continue
                if k == w+1 and (len(V-U) > 1 or cover[V-U] > p):
                    continue
                if k == w+2 and V != U:
                    continue
                require(any(size[R] < w and cover[R] > cover[W] for R in moves),
                        "exchange", mask, W, U, k)
                counts[max(0, k-w)] += 1
    require(min(counts) > 0, "exchange coverage", counts)
    print("Subset exchange: 4096 digraphs, eligible starts for k<=w, w+1, w+2:", *counts)


def high_degree():
    """Check prescribed tree images, the residual bounds, and full extensions."""
    cases = []

    def add(n, m, A, B, image, degree_at_zero, covered):
        validate(n, m, A, B)
        t, q = len(image), n//m
        root = set(range(t))
        tree = induced(A, root)
        require(t <= q and len(tree) == t-1 == incident(A, root), "tree component", n, t)
        reached = {0}
        for _ in range(t-1):
            reached.update(v for e in tree if reached.intersection(e) for v in e)
        equal(reached, root, "tree connectivity", n, t)
        equal(degree(B, 0), degree_at_zero, "degree", n)
        equal(max(degree(B, i) for i in range(n)), degree_at_zero, "maximum", n)
        require(0 in image, "maximum vertex omitted", n)
        equal(incident(B, image), covered, "coverage", n)
        p = n-t
        Q = p//(m-1)
        c = 2*t+Q-q
        require(covered >= c and len(B)-covered <= target(p, Q), "residual target", n)
        equal(len(A)-len(tree), p-(m-1), "residual source", n)
        extend(n, A, B, dict(enumerate(image)))
        cases.append((n, m, t))

    add(7, 3, path(1, 4) | path(4, 7),
        cycle(0, 7) | {(0, 2), (0, 3), (1, 4), (2, 5)}, (0,), 4, 4)
    add(5, 2, {(0, 1)} | path(2, 5), cycle(0, 5) | {(0, 2), (1, 3)}, (2, 0), 3, 5)
    # Universal outdegree, small outdegree, and two high-degree residual vertices.
    add(6, 2, {(1, 0), (2, 0)} | path(3, 6),
        {(0, i) for i in range(1, 6)} | {(1, 0), (1, 4), (4, 5)}, (0, 2, 3), 6, 6)
    A = {(0, 1), (0, 2), (3, 4), (3, 5)}
    add(6, 2, A, cycle(1, 6) | {(0, 1), (2, 0), (3, 0)}, (0, 2, 3), 3, 6)
    add(6, 2, A, {(0, 4), (4, 0), (0, 5), (5, 0), (1, 2), (2, 1), (1, 3), (3, 2)},
        (3, 0, 4), 4, 6)
    # The parent image has residual degree zero or one.
    add(7, 2, {(0, 1), (0, 2)} | path(3, 7),
        cycle(1, 6) | {(4, 2), (0, 6), (0, 1), (2, 0), (3, 0)}, (6, 0, 4), 4, 7)
    star = {(0, 1), (0, 2), (0, 3)}
    add(8, 2, star | path(4, 8), cycle(1, 7) | {(7, 1), (0, 7), (0, 2), (3, 0), (4, 0)},
        (7, 0, 3, 4), 4, 8)
    A = star | path(4, 9) | path(9, 14)
    B = cycle(1, 13) | {(1, 5), (2, 6), (3, 7)} | {(0, i) for i in (13, 1, 2, 3)}
    B |= {(i, 0) for i in (4, 8, 10, 12)}
    add(14, 3, A, B, (13, 0, 9, 11), 8, 12)
    B = cycle(1, 13) | {(i, i+6) for i in (1, 2, 4, 6)} | {(3, 5), (7, 10)}
    B |= {(0, 13), (0, 1), (0, 2), (4, 0), (8, 0)}
    add(14, 3, A, B, (13, 0, 9, 11), 5, 9)
    print("High degree:", len(cases), "tree images extended to packings")


def small_packings():
    vertices = range(3)
    for arcs in combinations(permutations(vertices, 2), 4):
        E = set(arcs)
        for pattern in ({(0, 1), (0, 2)}, {(1, 0), (2, 0)},
                        {(0, 1), (1, 0)}, {(0, 1), (1, 2)}):
            require(any(all((f[a], f[b]) in E for a, b in pattern)
                        for f in permutations(vertices)), "four-arc triangle", E, pattern)

    A = cycle(0, 3)
    B = cycle(0, 5) | {(0, 2), (1, 3)}
    validate(5, 2, A, B)
    equal(degree(B, 0), 3, "greedy deletion")
    counts = [len(conflicts(A, B, images+(0,))) for images in permutations(range(1, 5))]
    require(sum(counts) == len(counts) and min(counts) == 0 and max(counts) >= 2,
            "product equality", counts)
    extend(5, A, B, {4: 0})
    A = {(0, 1), (2, 0), (0, 3)}
    validate(5, 2, A, B)
    extend(5, A, B, {0: 4, 4: 0})

    for n in (9, 10, 11):
        A = cycle(0, n-3) | {(0, 3)}
        B = cycle(0, 3)
        if n == 9:
            B |= {(2, 1)} | set(product(range(3, 6), range(6, 9)))
        else:
            B |= cycle(3, n) | {(i, i+2) for i in range(3, 3+n-n//2-1)}
        validate(n, 2, A, B)
        triple = {0, 1, 2}
        equal(incident(B, triple), len(induced(B, triple)), "isolated triple", n)
        equal(incident(A, {0, 3}), 5, "source pair", n)
        require(degree(A, n-1) == 0 and len(induced(A, {0, 3})) == 1, "triple source", n)
        extend(n, A, B, {0: 0, 3: 2, n-1: 1})
    print("Small packings: triangle patterns, product equality, mixed star and isolated triples")


def sharpness():
    """Use all inward-star parameters through order 17 and every arc deletion."""
    cases = deletions = trials = 0
    for n in range(4, 18):
        V = set(range(n))
        for m in range(2, n//2+1):
            q, r = divmod(n, m)
            A = set()
            start = 0
            for i in range(m):
                stop = start + q + int(i < r)
                A.update((v, start) for v in range(start+1, stop))
                start = stop
            equal(start, n, "star partition", n, m)
            B = {(0, i) for i in range(1, n)} | {(i, 0) for i in range(1, n-q+2)}
            validate(n, m, A, B, excess=1)
            for v in V:
                require(any(sum(e[j] == v for e in A)+sum(e[j] == 0 for e in B) >= n
                            for j in (0, 1)), "possible preimage of zero", n, m, v)
            if n <= 8:
                for f in permutations(range(n)):
                    trials += 1
                    require(any((f[a], f[b]) in B for a, b in A), "unexpected packing", n, m, f)
            cases += 1
            # The last star has size q. After an incoming deletion use its
            # center at 0. After an outgoing deletion use one of its leaves.
            center = n-q
            for arc in sorted(B):
                reduced = B-{arc}
                validate(n, m, A, reduced)
                if arc[1] == 0:
                    missing = [v for v in range(1, n) if (v, 0) not in reduced]
                    equal(len(missing), q-1, "missing in-neighbors", n, m)
                    f = {center: 0}
                    f.update(zip(range(center+1, n), missing))
                else:
                    f = {center+1: 0, center: arc[1]}
                f.update(zip(sorted(V-f.keys()), sorted(V-set(f.values()))))
                verify_packing(n, A, reduced, f)
                deletions += 1
    print("Sharpness:", cases, "obstructions,", trials, "bijections through order 8,",
          deletions, "single-arc deletions packed")


def exhaustive_repairs(n, A, B, x, fixed, U, V, A0):
    """Try both swaps on the whole bijection, without a precomputed exposed set."""
    counts = [0, 0, 0, 0]
    successes = 0
    for images in permutations(V):
        f = {**fixed, **dict(zip(U, images))}
        before = conflicts(A, B, f)
        if not before:
            successes += 1
        for e in before:
            group = 0 if e in A0 else 2
            counts[group] += 1
            for v in e:
                g = f.copy()
                g[x], g[v] = f[v], f[x]
                after = conflicts(A, B, g)
                if not any(x in arc or v in arc for arc in after):
                    require(after <= before-{e}, "swap introduced a coincidence", e, v)
                    if len(before) == 1:
                        verify_packing(n, A, B, g)
                        successes += 1
                    break
            else:
                counts[group+1] += 1
    require(successes > 0, "no successful outcome", n, fixed)
    return tuple(F(len(U)*c, factorial(len(U))) for c in counts)


def repair(name, n, m, A, B, x, markers, exception=None):
    """Compute N times the expected cost using at most three free images per arc."""
    validate(n, m, A, B)
    vertices = set(range(n))
    S = {v for e in B if 0 in e for v in e if v != 0}
    fixed = {x: 0, **markers}
    s, d = len(S), degree(B, 0)
    D = max(degree(B, v) for v in vertices)
    equal(min(degree(B, v) for v in vertices), d, name, "minimum degree")
    equal(set(markers.values()), S, name, "marked positions")
    equal(len(markers), s, name, "marker injection")
    require(x not in markers and fixed.keys() <= vertices and not induced(A, fixed),
            name, "reserve and markers")
    U, V = sorted(vertices-fixed.keys()), sorted(vertices-S-{0})
    N = len(U)
    equal(N, len(V), name, "free orders")
    A0, B0 = induced(A, U), induced(B, V)
    b0 = len(B0)
    parents = [a for a, b in A if b == x]
    require(degree(A, x) == len(parents) <= 1, name, "reserve orientation")
    y = parents[0] if parents else None
    exposed = {a for a in U if any(
        ((a, z) in A and (0, w) in B) or ((z, a) in A and (w, 0) in B)
        for z, w in markers.items())}
    require(y not in exposed, name, "exposed reserve parent")
    equal(len(induced(A0, exposed)), int(exception == "path"), name, "exposed arcs")
    if y is not None:
        require(len(A0) <= N-m, name, "free source")
        weight = sum(degree(A0, v) for v in exposed)
        if exception is None:
            require(2*weight <= N-m, name, "exposed degrees", weight)
        else:
            equal((n, m, D, weight), (8, 2, 3, 2), name, "exceptional degrees")
        for v in vertices:
            if degree(B, v) >= 2:
                require(all(any(e[j] == v for e in B) for j in (0, 1)), name, "pure target", v)

    # Compute external degrees and the exact ordinary charge of each marker.
    h = H = k = 0
    pair_limits = {}
    for z, w in markers.items():
        incoming = sum((v, w) in B for v in V)
        outgoing = sum((w, v) in B for v in V)
        external = incoming+outgoing
        charge = sum(incoming if b == z else outgoing for a, b in A if z in (a, b))
        require(charge <= external <= D-1, name, "marker charge", z)
        h += external
        k += outgoing
        H += charge
        pair_limits[z] = incoming*(external-1)
    j = len(induced(B, S))
    equal(b0, len(B)-d-h-j, name, "target decomposition")
    require(h <= s*D-d-2*j and 2*(h+j+d) >= d*(s+1), name, "(3)")
    if d == 3 or (m == 2 and d == 2):
        require(n*(h-(d+1)*s+d) <= D*(2*len(B)-n*d), name, "(4)")
    if m == 2 and d == s == 2 and y is not None and exception != "path":
        require(H <= h-int(j == 0), name, "(14)")

    # Each choice of distinct images extends to the same number of bijections.
    # Track ordinary and extra charges separately for free and marked arcs.
    counts = [F(), F(), F(), F()]
    pairs = {z: F() for z in markers}
    injections = 0
    for a, b in sorted(A):
        if x in (a, b):
            continue
        involved = sorted({a, b, y}.intersection(U))
        require(1 <= len(involved) <= 3, name, "number of free images")
        denominator = perm(N, len(involved))
        injections += denominator
        hits = blocked = 0
        for images in permutations(V, len(involved)):
            f = {**fixed, **dict(zip(involved, images))}
            if (f[a], f[b]) not in B:
                continue
            hits += 1
            for v in (a, b):
                if v in exposed:
                    continue
                if y is None or (0 if v == y else f[y], f[v]) not in B:
                    break
            else:
                blocked += 1
        group = 0 if (a, b) in A0 else 2
        counts[group] += F(N*hits, denominator)
        counts[group+1] += F(N*blocked, denominator)
        if group == 2:
            pairs[a if a in markers else b] += F(N*(N-1)*blocked, denominator)

    equal(counts[0], F(len(A0)*b0, N-1), name, "ordinary free")
    equal(counts[2], H, name, "ordinary marked")
    if y is None:
        equal(counts[1]+counts[3], 0, name, "(5)")
    else:
        W = sum(sum(b == v for a, b in B0)*(degree(B0, v)-1) for v in V)
        require(W <= (D-1)*b0, name, "elementary W")
        if d >= 2:
            require(W <= (D+1)*b0-D*(N-k), name, "(7)")
        if exception == "path":
            equal(H, 0, name, "interchanged leaves")
            free_bound = F((N-3)*b0+2*b0, N-1)+F((N-3)*W, 2*(N-1)*(N-2))
        else:
            extra_bound = F((N-m)*W, 2*(N-1)*(N-2))
            if exception is None:
                require(counts[1] <= extra_bound, name, "free extra")
            free_bound = F((N-m)*b0, N-1)+extra_bound
        require(counts[0]+counts[1] <= free_bound, name, "free cost")
        for z, limit in pair_limits.items():
            require(pairs[z] <= limit, name, "(8) marker pairs", z, pairs[z], limit)
        require(counts[3] <= F((h-k)*(D-2), N-1), name, "(8)")
    require(sum(counts) < 2*N, name, "repair cost", counts)

    full = 0
    if N <= 7:
        full = factorial(N)
        equal(tuple(counts), exhaustive_repairs(n, A, B, x, fixed, U, V, A0),
              name, "local versus full costs")
    return injections, full, sum(counts)*F(1, N)


def repair_examples():
    cases = []

    def add(*args):
        cases.append(repair(*args))

    A = {(0, 1)} | path(2, 6)
    add("no marked neighbors", 6, 2, A, cycle(1, 6) | {(1, 3), (2, 4), (3, 5)}, 5, {})
    add("one marked edge", 6, 2, A, cycle(1, 6) | {(0, 1), (2, 4), (3, 5)}, 5, {0: 1})
    A = path(0, 4) | path(4, 9)
    B = cycle(1, 9) | {(0, 1), (1, 3), (2, 4), (5, 7), (6, 8)}
    add("safe leaf (12)", 9, 2, A, B, 8, {0: 1})
    add("exposed leaf (13)", 9, 2, A, B, 8, {3: 1})
    B = cycle(2, 7) | {(0, 1), (1, 0), (1, 2), (3, 5), (4, 6)}
    add("reciprocal", 7, 2, path(0, 3) | path(3, 7), B, 6, {2: 1})

    B = cycle(3, 7) | {(0, 1), (2, 0), (1, 3), (4, 1), (5, 2), (6, 2)}
    A = {(0, 1), (0, 2)} | path(3, 7)
    add("order seven tie", 7, 2, A, B, 6, {1: 1, 2: 2})
    add("internal arc", 7, 2, A, (B-{(1, 3), (5, 2)}) | {(1, 2), (5, 3)}, 6, {1: 1, 2: 2})
    add("isolate at seven", 7, 2, path(0, 6), B, 6, {5: 1, 0: 2})
    add("shared safe parent", 7, 2, {(0, 1)} | {(2, i) for i in range(3, 7)}, B, 6, {0: 1, 3: 2})
    add("cycle marker", 7, 2, {(0, 1), (2, 3)} | cycle(4, 7), B, 1, {3: 1, 4: 2})

    B = cycle(3, 8) | {(0, 1), (2, 0), (1, 3), (1, 4), (5, 2), (6, 2)}
    add("path switch", 8, 2, path(0, 4) | path(4, 8), B, 7, {3: 1, 0: 2}, "path")
    A = {(0, 1), (2, 3), (4, 5), (4, 7), (6, 5), (6, 7)}
    add("alternating cycle", 8, 2, A, B, 1, {5: 1, 2: 2}, "cycle")
    B = cycle(0, 10) | {(1, 4), (2, 5), (3, 6), (7, 9)}
    add("isolated marker", 10, 2, path(0, 8) | {(0, 4)}, B, 9, {8: 1, 7: 9})

    B = cycle(0, 14) | {(i, i+7) for i in range(7)} | {(1, 4), (8, 12)}
    A = path(0, 4) | {(4, i) for i in range(5, 9)} | path(9, 14)
    add("shared exposed parent", 14, 3, A, B, 13, {0: 1, 5: 7, 6: 13})
    B2 = (B-{(0, 7), (1, 4)}) | {(0, 13), (7, 4)}
    add("opposite pair at reserve", 14, 3, A, B2, 13, {0: 1, 5: 13})
    A = path(0, 4) | path(4, 8) | path(8, 14)
    add("one safe path parent", 14, 3, A, B, 13, {4: 1, 7: 7, 0: 13})
    A = {(0, 1), (2, 3), (4, 5)} | {(i, 6+(i-6+j) % 8) for i in range(6, 14, 2)
                                    for j in (-1, 1)}
    add("alternating cycle with three markers", 14, 3, A, B, 1, {2: 1, 7: 7, 4: 13})
    A = {(0, 1), (2, 3)} | {(4, i) for i in range(5, 14)}
    add("leaf and reserve share a parent", 14, 3, A, B, 13, {0: 1, 2: 7, 12: 13})
    B = cycle(0, 17) | {(i, i+8) for i in range(8)} | {(16, 2), (1, 10)}
    A = path(1, 9) | path(9, 17)
    add("isolate and two trees", 17, 3, A, B | {(3, 12)}, 0, {1: 1, 8: 8, 9: 16})
    A = path(0, 5) | path(5, 11) | path(11, 17)
    add("degree five", 17, 3, A, B | {(1, 11)}, 16, {0: 1, 4: 8, 5: 16})
    local, full, costs = zip(*cases)
    print("Repairs:", len(cases), "examples,", sum(local), "local injections,",
          sum(full), "full bijections, maximum expected cost", max(costs))


def main():
    arithmetic()
    exchange()
    high_degree()
    small_packings()
    repair_examples()
    sharpness()
    print("All checks passed.")


if __name__ == "__main__":
    main()
