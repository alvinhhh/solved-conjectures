"""Exact arithmetic checks for four-index sums. Run with python3 -IB or -IBO.

Finite examples check arithmetic. The quadratic interpolation tests check the
stated polynomial identities after clearing denominators. Neither replaces the
geometric arguments or the external rounding theorem.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb


def check(condition, context):
    if not condition:
        raise ValueError(context)


def equal(actual, expected, context):
    if actual != expected:
        raise ValueError(f"{context} | got {actual}, expected {expected}")


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def norm(x):
    return dot(x, x)


def add(*xs):
    return tuple(map(sum, zip(*xs, strict=True)))


def scale(a, x):
    return tuple(a * b for b in x)


def rounding(a, q):
    return Q(q * (a - q), a - 1)


def preliminary():
    for n, value, gap, allowed in [
        (3, Q(16, 13), Q(4, 39), {(4, 2)}),
        (4, Q(11, 8), Q(1, 8), {(5, 2), (5, 3)}),
        (5, Q(8, 5), Q(1, 5), {(6, 2), (6, 3), (6, 4)}),
    ]:
        equal(rounding(n + 1, (n + 1) // 2) - value, gap, ("gap", n))
        equal({(a, q) for a in range(2, n + 2) for q in range(1, min(a, 5))
               if rounding(a, q) >= value}, allowed, ("rounding", n))
    for p in range(7, 41):
        allowed = {(p, 4)} | ({(7, 3)} if p == 7 else set())
        equal({(a, q) for a in range(2, p + 1) for q in range(1, min(a, 5))
               if rounding(a, q) >= rounding(p, 4)}, allowed, ("rounding", p))
    for u, B in [(Q(112, 39), Q(11, 8)), (Q(8, 3), Q(8, 5))]:
        equal(16 * (4 - u) / (16 - u), B, "cost at threshold")
    check(Q(433, 2000)**2 < Q(3, 64), "strict weight margin")
    check(Q(433, 567) > Q(76, 100) and Q(567, 433) < Q(132, 100)
          and Q(134, 433) < Q(31, 100), "replacement bounds")
    check(Q(76, 132) > Q(31, 100) and Q(31, 76) < Q(41, 100)
          and Q(31, 100) * Q(141, 100) < Q(76, 100), "label persistence")
    equal(2 - 3 * 4 * Q(335, 10000), Q(799, 500), "transversal constant")
    check(Q(61, 100)**2 < Q(3, 8) and Q(64, 225) < Q(2, 7), "triple margins")
    check(Q(1, 16) + Q(14, 100)**2 < Q(1, 12), "sign cap")
    print("Rounding, thresholds and rational margins passed")


def transversal():
    B = Q(16, 13)
    vectors = [(1, -2, 3), (-3, 0, 0), (0, 1, -1), (1, 2, 0)]
    pairs = list(combinations(range(4), 2))
    for weights in [(1, 1, 1, 1), (9, 10, 10, 11), (2, 5, 3, 7)]:
        t = [Q(i, sum(weights)) for i in weights]
        delta = [x - Q(1, 4) for x in t]
        c = add(*(scale(x, v) for x, v in zip(t, vectors)))
        y = [add(v, scale(-1, c)) for v in vectors]
        T = add(*y)
        a = {(i, j): norm(add(y[i], y[j])) - B for i, j in pairs}
        D = sum(a.values())
        equal(norm(T), -2 * sum((delta[i] + delta[j]) * a[i, j] for i, j in pairs),
              "weighted edge identity")
        equal(B - norm(add(*vectors)),
              2 * D + 4 * sum(1 - norm(v) for v in vectors) - 3 * norm(T),
              "transversal deficit identity")
    print("Transversal identities passed")


def quadratic_grid(n):
    # The first n-1 coordinates are 0, e_i, 2e_i or e_i+e_j.
    for degree in range(3):
        for indices in combinations_with_replacement(range(n - 1), degree):
            yield tuple(Q(indices.count(i)) for i in range(n - 1)) + (Q(4 - degree),)


def centered_sum(z, D):
    return sum(x - Q(1, 2) for i, x in enumerate(z) if i not in D)


def interpolations(n):
    # Multiply p and a by 16-u. Check identities before taking expectations.
    labels = range(n)
    pairs = list(combinations(labels, 2))
    count = 0
    for z in quadratic_grid(n):
        u = norm(z)
        den = 16 - u
        a = [16 * x - 4 * x**2 for x in z]
        equal(sum(a), 4 * den, "scaled mass")
        rows = [0] * n
        for i, j in pairs:
            x, y = z[i], z[j]
            s = x + y
            p = den - a[i] - a[j] + 12 * x * y
            rows[i] += p
            rows[j] += p
            equal(p / 2, 8 - u / 2 - 8 * s + 3 * s**2 - x**2 - y**2, "pair expansion")
            if n == 6:
                sos = Q(13, 4) * (s - Q(20, 13))**2 + sum(
                    (z[k] - (4 - s) / 4)**2 for k in labels if k not in (i, j))
                equal(p / 2, sos + Q(56, 13) - 3 * u / 2, "six-label squares")
                equal(p, 3 - u + 4 * (s - Q(3, 2))**2 + 4 * (1 - x) * (1 - y),
                      "deterministic pair")
            else:
                equal(sum(centered_sum(z, (i, j, k))**2 for k in labels if k not in (i, j)),
                      p / 2 + 3 * u / 2 - 4, "seven-label squares")
            count += 1
        equal(rows, [(n - 5) * (den - x) for x in a], "scaled rows")
    equal(count, comb(n + 1, 2) * comb(n, 2), "quadratic grid size")
    print(f"{n} labels, {count} pair evaluations on a determining quadratic grid passed")


def correction(D, z, c):
    ordinary = [i for i in D if i != 0]
    same = len({z[i] > Q(1, 2) for i in ordinary}) == 1
    if 0 in D:
        return c / 2 if same else Q(0)
    return -c / 4 if same else c / 4


def law(z, variance=Q(0), direction=None, expected_zero=None):
    # E[ZZ^T] = zz^T + variance * direction direction^T.
    # The symmetric two-point displacements may be irrational.
    n = len(z)
    labels = range(n)
    equal(sum(z), 4, "law mass")
    if direction is None:
        direction = (0,) * n
    equal(sum(direction), 0, "line direction")
    M = [[x * y + variance * direction[i] * direction[j]
          for j, y in enumerate(z)] for i, x in enumerate(z)]
    u = sum(M[i][i] for i in labels)
    d = [z[i] - M[i][i] for i in labels]
    check(min(d) >= 0, "negative expected deficit")
    alpha = Q(12) / (16 - u)
    eta = 4 * alpha / 3
    a = [alpha * M[i][i] + eta * d[i] for i in labels]
    pairs = list(combinations(labels, 2))
    p = {(i, j): 1 - a[i] - a[j] + alpha * M[i][j] for i, j in pairs}
    if n == 6:
        P = p
    else:
        c = 3 * u / 2 - 4
        check(c >= 0 and (not c or not variance), "triple correction regime")
        P = {}
        for D in combinations(labels, 3):
            expected_square = centered_sum(z, D)**2 + variance * sum(direction[i] for i in D)**2
            P[D] = alpha * (expected_square - correction(D, z, c)) / 6
        for i, j in pairs:
            through = [D for D in P if i in D and j in D]
            equal(sum(correction(D, z, c) for D in through), c, "correction sum")
            equal(sum(P[D] for D in through), p[i, j], "omission pair")
    equal(sum(P.values()), 1, "total probability")
    check(min(P.values()) >= 0, "negative omission probability")
    if expected_zero is not None:
        equal({D for D, weight in P.items() if not weight}, expected_zero, "zero omissions")
    for i, j in product(labels, repeat=2):
        equal(sum(weight for D, weight in P.items() if i not in D and j not in D),
              alpha * M[i][j] + (eta * d[i] if i == j else 0), ("selection moment", i, j))
    return u, d, P


def line_laws():
    for endpoint, target in [
        ((Q(1), Q(7, 13)) + (Q(8, 13),) * 4, Q(112, 39)),
        ((Q(1),) + (Q(1, 2),) * 6, Q(8, 3)),
        ((Q(1),) + (Q(1, 3),) * 3 + (Q(2, 3),) * 3, Q(8, 3)),
    ]:
        n = len(endpoint)
        other = (endpoint[1], endpoint[0], *endpoint[2:])
        b = add(other, scale(-1, endpoint))
        mid = scale(Q(1, 2), add(endpoint, other))
        h = mid[0] * (1 - mid[0]) / b[0]**2
        high = norm(mid) + h * norm(b)
        check(high >= 4 - Q(n - 2, 4), "raw tie law")
        check(h > Q(1, 4), "samples leave segment")
        low = endpoint if n == 6 else mid
        w = (target - norm(low)) / (high - norm(low))
        check(0 < w < 1, "positive mixing weights")
        mean = add(scale(1 - w, low), scale(w, mid))
        variance = w * h + (w * (1 - w) / 4 if n == 6 else 0)
        u, d, P = law(mean, variance, b, {(0, 1)} if n == 6 else None)
        equal(u, target, "mixed second moment")
        if n == 6:
            equal(norm(endpoint), Q(474, 169), "six-label endpoint")
            equal(sum(d[:2]), Q(92, 507), "varying deficits")
            equal(d[2:], [Q(40, 169)] * 4, "fixed deficits")
        else:
            check(min(d) > 0, "midpoint deficits")
            if endpoint[1] == Q(1, 3):
                equal(norm(endpoint), target, "both endpoints at threshold")
                for i in (0, 1):
                    check(sum(i not in D and weight == 0 for D, weight in P.items()) <= 1,
                          "missing four-set through full label")
    z = (Q(1),) + (Q(9, 10),) + (Q(21, 40),) * 4
    u, _, _ = law(z)
    check(Q(112, 39) < u < 3, "deterministic six-label regime")
    count = 0
    for magnitudes in [(19, 19, 19), (25, 13, 13), (24, 14, 14)]:
        side = tuple(Q(i, 100) for i in magnitudes)
        for deviations in sorted(set(permutations(side + scale(-1, side)))):
            check(max(abs(x + y) for x, y in combinations(deviations, 2)) < Q(39, 100),
                  "pair cap")
            z = (Q(1),) + tuple(Q(1, 2) + x for x in deviations)
            u, _, _ = law(z)
            c = 3 * u / 2 - 4
            check(0 < c < 3 * min(side)**2, "positive correction")
            count += 1
    print(f"Three mixed laws, one deterministic pair law and {count} corrected triple laws passed")


def triple_estimates():
    # Rational examples for the weighted row identity in (14), including
    # nonunit vectors, nonuniform weights and the case g = 0.
    for nums in [(1, 1, 1, 1, 1), (7, 6, 5, 4, 3), (4, 5, 6, 7, 8)]:
        t = [Q(i, sum(nums)) for i in nums]
        h = [1 / (1 - 2*x) for x in t]
        H = dot(t, h)
        g = H - Q(5, 3)
        equal(g, Q(50, 9) * dot(h, [(x - Q(1, 5))**2 for x in t]), "weight variance")
        check(dot(t, [(x - Q(5, 3))**2 for x in h]) <= 4*g/3, "weight estimate")
        for v in [(1, -1, Q(1, 3), Q(-1, 2), 0), (1,) * 5]:
            w = dot(t, v)
            y = [x - w for x in v]
            A = dot(t, [x*x for x in y])
            D = 1 - w*w
            U = sum(t[j]*h[j]*y[j] for j in range(5))
            check(U*U <= 4*D*g/3, "centered mean estimate")
            for e in [Q(0), Q(1, 7), Q(-1, 5)]:
                rows = [sum(t[l]*((y[j]+y[l]+e)**2 - e*e) for l in range(5) if l != j)
                        for j in range(5)]
                value = sum(t[j]*h[j]*rows[j] for j in range(5))
                equal(value, (H + 2)*A - sum(t[j]*h[j]*y[j]**2 for j in range(5)),
                      "conditional pair rows")
                slack = sum(t[j]*(1-v[j]**2)*(H+2-h[j]) for j in range(5))
                equal(value, 2*D + 2*U*w - slack, "norm deficit correction")
                check(slack >= 0, "sign of discarded terms")
    for v, w in product([Q(-1), Q(-3, 5), Q(0), Q(1)], repeat=2):
        equal(Q(3, 2) - w*w/6 + (v-w)**2/16,
              Q(3, 2) + v*v/10 - Q(5, 48)*(w+3*v/5)**2, "completed square")
    print("Conditional triple estimates passed")


def alternating():
    # Check cancellation of the constant, linear and quadratic monomials
    # in the six ordinary selection indicators, for each possible missing set.
    labels = range(6)
    count = 0
    for T in combinations(labels, 3):
        for match in permutations(i for i in labels if i not in T):
            signed = [(set(A), (-1)**len(set(A) - set(T)))
                      for A in product(*zip(T, match))]
            equal(len(signed), 8, "cube size")
            for degree in range(3):
                for monomial in combinations(labels, degree):
                    equal(sum(sign for A, sign in signed if set(monomial) <= A),
                          0, ("cube cancellation", T, match, monomial))
            count += 1
    print(f"All {count} matched cubes passed")


def histogram(labels, gram, B):
    # Labels may coincide. Combinations always select distinct indices.
    G = [[gram(x, y) for y in labels] for x in labels]
    check(all(0 <= G[i][i] <= 1 for i in range(len(labels))), "unit ball")
    equal(sum(map(sum, G)), 0, "squared total sum")
    hist = Counter(sum(G[i][j] for i in A for j in A)
                   for A in combinations(range(len(labels)), 4))
    equal(min(hist), B, "indexed minimum")
    equal(sum(hist.values()), comb(len(labels), 4), "indexed selections")
    return hist


def latitude(b, axial, h, special=0):
    # Label 0 is axial, -1 is exceptional, 1 through b are simplex labels.
    B = {4: Q(11, 8), 5: Q(8, 5)}[b]
    def gram(i, j):
        def height(i):
            return {0: Q(1), -1: Q(-1, 2)}.get(i, axial)
        transverse = 0
        if i > 0 and j > 0:
            transverse = (1 - axial**2) * (1 if i == j else -Q(1, b - 1))
        return height(i) * height(j) + transverse

    num = -h * b * axial + Q(special, 2)
    equal(num.denominator, 1, "axial multiplicity")
    labels = [0] * int(num) + [-1] * special + list(range(1, b + 1)) * h
    hist = histogram(labels, gram, B)
    if b == 4 and h == 1:
        equal(hist, {Q(11, 8): 60, Q(25, 4): 10}, "eight-member example")
    rows = {4: [Q(25, 4), B, B, Q(25, 4), 16],
            5: [Q(32, 5), B, B, Q(32, 5), 16]}
    for e in range(special + 1):
        for j in range(5 - e):
            l = 4 - j - e
            costs = []
            for idx in combinations_with_replacement(range(1, b + 1), l):
                A = [0] * j + [-1] * e + list(idx)
                costs.append(sum(gram(x, y) for x in A for y in A))
            lower = (j - Q(e, 2) + axial * l)**2 + (1 - axial**2) * rounding(b, l)
            equal(min(costs), lower, "latitude integer counts")
            equal(lower, rows[b][j], "latitude table")
    return sum(hist.values())


def simplex(p, h, extras=(), expected=None):
    # Coefficients on regular simplex columns, including signed additions.
    vertices = [tuple(Q(i == j) for j in range(p)) for i in range(p)]
    def gram(x, y):
        return (p * dot(x, y) - sum(x) * sum(y)) / (p - 1)
    hist = histogram(vertices * h + list(extras), gram,
                     rounding(p, 4) if expected is None else expected)
    return sum(hist.values())


def families():
    count = 0
    types = [(-1, 1, 0), (-1, -1, 0), (3, 0, 1), (3, 0, -1)]
    def gram3(x, y):
        return Q(x[0]*y[0] + 12*x[1]*y[1] + 4*x[2]*y[2], 13)
    for h in (1, 2):
        labels = (types[:2] * 3 + types[2:]) * h
        count += sum(histogram(labels, gram3, Q(16, 13)).values())
        count += latitude(4, Q(-5, 8), h, h % 2)
        count += latitude(5, Q(-3, 5), h)
    count += latitude(4, Q(-5, 8), 3, 1)
    zero = (Q(0),) * 6
    for h in (1, 2):
        count += simplex(6, h)
        count += simplex(6, h, [zero])
        for coeff in [(1, 0), (0, 0), (Q(1, 5), 0), (Q(1, 12), Q(-1, 12))]:
            x = tuple(map(Q, coeff)) + zero[2:]
            count += simplex(6, h, [x, scale(-1, x)])
    # A short pair that violates the triple test despite the radius bound.
    x = (Q(1, 10), Q(-1, 10)) + zero[2:]
    check(6 * norm(x) / 5 < Q(1, 25), "short pair")
    count += simplex(6, 1, [x, scale(-1, x)], Q(198, 125))
    for p in (7, 8, 9, 11):
        count += simplex(p, 2)
    count += simplex(7, 2, [(Q(0),) * 7])
    count += simplex(7, 1, [(Q(0),) * 7] * 2, Q(5, 3))
    print(f"{count} indexed four-sets passed, including two negative controls")


def main():
    preliminary()
    transversal()
    interpolations(6)
    interpolations(7)
    line_laws()
    triple_estimates()
    alternating()
    families()


if __name__ == "__main__":
    main()
