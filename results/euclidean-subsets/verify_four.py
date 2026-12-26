"""Supplementary exact arithmetic for dimension four. Run with python3 -IB or -IBO."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def check(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def equal(actual, expected, *context):
    check(actual == expected, *context, actual, expected)


def indices(n):
    return combinations(range(n), 2)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def add(a, b, factor=1):
    return tuple(x + factor * y for x, y in zip(a, b, strict=True))


def scale(a, factor):
    return tuple(x * factor for x in a)


def norm(a):
    return dot(a, a)


def linear(columns, weights):
    return tuple(dot(row, weights) for row in zip(*columns, strict=True))


def affine(columns, target):
    """Solve using augmented columns, independently of the pair identities."""
    rows = [list(row) + [rhs] for row, rhs in zip(zip(*columns), target, strict=True)]
    rows.append([F(1)] * (len(columns) + 1))
    for i in range(len(rows)):
        pivot = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = scale(rows[i], 1 / rows[i][i])
        for j in range(len(rows)):
            if i != j:
                rows[j] = add(rows[j], rows[i], -rows[j][i])
    return tuple(row[-1] for row in rows)


I = range(5)
PAIRS = tuple(indices(5))
ONES = (1,) * 5


def value(k):
    m = (k + 2) // 5
    r = k - 5 * m
    if r == 0:
        return F(27 * m * m, 18 * m * m + 1)
    if abs(r) == 1:
        return F(3, 2) - F(1, 2 * (3 * m + r) ** 2)
    return F(3, 2)


def counts(k, q):
    a, j = divmod(k - q, 5)
    return (a,) * (5 - j) + (a + 1,) * j


def parameters(k, q, b):
    d = tuple(k - 2 * x - 1 for x in b)
    D = sum(d)
    equal(D, 3 * k + 2 * q - 5, "mass")
    check(min(d) > 0, "domain")
    e = tuple(F(x, D) for x in d)
    H = sum(1 / x for x in e)
    theta = tuple(F(3 * x + q - 1, D) for x in b)
    return D, e, H, theta, 1 + 8 / (H - 9)


def model(k, q, b):
    D, e, H, theta, B = parameters(k, q, b)
    A = tuple(4 / (x * (H - 9)) for x in e)
    G = tuple(tuple(1 - (A[i] + A[j]) / 2 + (A[i] if i == j else 0)
                    for i in I) for j in I)
    equal(linear(G, theta), (0,) * 5, "kernel")
    equal(tuple(G[i][i] for i in I), ONES, "diagonal")
    equal(sum(theta), 1, "probability")
    for i, j in PAIRS:
        equal(2 - 2 * G[i][j], A[i] + A[j], "edges")
    check(all(D * theta[i] >= b[i] + 1 for i in I), "availability")
    def cost(y):
        z = add(b, y)
        return dot(z, linear(G, z))
    for subset in combinations(I, q):
        equal(cost(tuple(int(i in subset) for i in I)), B, "binary")
    if q == 3:
        equal(add(add(scale(b, 2), ONES), e), scale(theta, 2 * k), "exception counts")
        for i in I:
            unit = tuple(int(i == j) for j in I)
            equal(cost(add(scale(e, 2), unit)), 1, "two exceptions")
        for i, j in PAIRS:
            equal(cost(add(e, tuple(int(l in (i, j)) for l in I))), B, "one exception")
    if k <= 10:
        # Signed residuals include genuine selections, and also test the extension.
        for first in product(range(-1, 3), repeat=4):
            y = first + (q - sum(first),)
            equal(cost(y), B + sum(a * t * (t - 1) for a, t in zip(A, y)), "residual")
            if q == 3:
                equal(cost(add(e, add(ONES, y, -1))), cost(y), "complement")
    return B


def residues():
    choices = ((2, 3), (2,), (2,), (3,), (3,))
    for k in range(4, 106):
        vals = {q: model(k, q, counts(k, q)) for q in (2, 3)}
        equal(max(vals.values()), value(k), "residue", k)
        winners = tuple(q for q in vals if vals[q] == value(k))
        equal(winners, choices[k % 5], "maximizers", k)
        if 3 in winners:
            check(max(parameters(k, 3, counts(k, 3))[1]) <= F(1, 4), "outsider cap")
        if k >= 6:
            check(F(47, 32) <= value(k) <= F(3, 2), "uniform bound")
    # Count the original indexed four- and five-term examples directly.
    for k, q, multiplicities, histogram in (
            (4, 3, (1, 1, 1, 1, 3), {F(11, 8): 60, F(25, 4): 10}),
            (5, 3, (1, 1, 1, 3, 3), None)):
        b = counts(k, q)
        _, e, H, _, B = parameters(k, q, b)
        A = tuple(4 / (x * (H - 9)) for x in e)
        labels = [i for i in I for _ in range(multiplicities[i])] + [5]
        observed = {}
        for chosen in combinations(labels, k):
            z = tuple(chosen.count(i) + (5 in chosen) * e[i] for i in I)
            cost = k * k + sum(A[i] * z[i] * (z[i] - k) for i in I)
            observed[cost] = observed.get(cost, 0) + 1
        equal(min(observed), B, "indexed minimum")
        if histogram is not None:
            equal(observed, histogram, "four-term histogram")


def scalar_bounds():
    l, u = F(".1452"), F(".2176")
    l5, u5 = F(".0938"), F(".228")
    for low, high, B, cap, margin, ratio in (
            (l, u, F(47, 32), F(81, 13), F(13141, 4945512), F(887, 706)),
            (l5, u5, F(27, 19), F(49, 5), F(81381, 7325780), F(2031, 1360))):
        equal((4 - B) / (3 * B - 4), cap, "J")
        equal(low / (1 - 4 * low) + (1 - low) / low - cap, margin, "Jensen")
        check(4 * B * high * (1 - high) > 1, "conditional")
        equal((1 - 2 * low) / (1 - 2 * high), ratio, "exchange")
        check(ratio < F(3, 2), "exchange cap")
    equal(u / l, F(544, 363), "mass three")
    v = 1 - 3 * u
    check(v * v / (2 * (1 - 2 * v)) > F(".19"), "pair coefficient")
    equal((6 * (2 * u - v) / (2 * l * F(".19")), (u - l) / (2 * l * l)),
          (F(2000, 209), F(226250, 131769)), "energy ratios")
    check(-F(5, 2) + F(4, 3) + (3 / l + 20) / 48 < 0, "slope")
    equal(-F(5, 16) + F(1, 9) + F(20, 144), -F(1, 16), "maximum")
    check(F(10, 30) - 1 + 4 * l + F(1, 10) > 0 and 1 - 4 * u > F(1, 10),
          "group size")
    g = F(1, 19)
    for rho, expected in ((F(".43"), -F(2639433, 22277500)),
                          (F(".70"), -F(21213, 2227750))):
        B = F(27, 19)
        bound = (2 - B - rho * (4 - B) + F(".92") * abs(1 - 2 * rho)
                 + 4 * (1 - rho) * g + (3 * rho - 1) * g / l5
                 + 4 * g * max(0, 4 * rho - 2))
        equal(bound, expected, "eight indices")
    check(F(32, 95) * (F(3, 14) - l5) < F(".041") < F(6, 133), "five signs")
    check(F("1.2224") + (F(4, 3) - F("1.2224")) / 24 < F(5, 4), "pair loss")
    corners = tuple(product((F(6, 19), F(6, 17)), (F(13, 10), F(3, 2))))
    for C, M, row in ((20, 25, (151, 256, 188, 286)), (26, 30, (59, 38, 105, 45))):
        for (K, beta), lower in zip(corners, row):
            c = 1 - 2 * K
            def polynomial(s):
                return ((18 * beta * K - 3 * beta - 1) * s
                        + (beta - 1) * (c - s) * (C - M * s) - F(".352") - 5 * K / 4)
            # Recover the quadratic from values and check a negative discriminant.
            a0 = polynomial(0)
            a1 = (polynomial(1) - polynomial(-1)) / 2
            a2 = polynomial(1) - a0 - a1
            check(a2 > 0 and 4 * a2 * (a0 - F(lower, 1000)) > a1 * a1, "corner", C, K, beta)
    for x, qmin, rmin in ((F(1, 3), F(15917, 30000), F(8551, 22500)),
                          (F(1, 10), F(11029, 30000), F(87, 2500))):
        qs, rs = [], {1: [], -1: []}
        for sign, xi, beta in product((-1, 1), (F(0), F(1, 6)), (F(13, 10), F(3, 2))):
            d = 3 + sign * xi
            t, f = (1 - x) / 4, (1 - 3 * x) / 2
            gamma = ((beta - 1) / x - (9 * beta - 1) * x) / 4
            m = 2 * t if sign == 1 else 1 - 2 * t
            qs.append(d * (beta * f - F(".0362")) - gamma - t + l)
            rs[sign].append(d * (beta * f + l - m) - (1 + xi) * gamma
                            + F(23, 48) * (3 - sign) * m)
        equal(min(qs), qmin, "Q")
        equal(min(rs[1] + rs[-1]), rmin, "R")
        if x == F(1, 10):
            equal(min(rs[-1]), F(18059, 60000), "R negative sign")


def interpolate(polynomial, grids):
    """Convert a tensor of quadratic values to Bernstein coefficients."""
    data = {pt: polynomial(*pt) for pt in product(*grids)}
    for axis, (lo, mid, hi) in enumerate(grids):
        for pt in data:
            if pt[axis] == mid:
                other = lambda x: pt[:axis] + (x,) + pt[axis + 1:]
                data[pt] = 2 * data[pt] - (data[other(lo)] + data[other(hi)]) / 2
    return min(data.values())


def independent_signs():
    # After clearing denominators the three expressions have separate degrees
    # at most two in x,y,xi and at most one in beta.
    xs = (F(1, 10), F(13, 60), F(1, 3))
    xis = (F(0), F(1, 12), F(1, 6))
    for sign, beta in product((-1, 1), (F(13, 10), F(3, 2))):
        def coefficients(x, y, xi):
            d, n = 3 + sign * xi, 1 - beta * xi * xi
            def terms(x):
                return ((1 - x) / 2, (1 - 3 * x) / 2,
                        (beta * (1 - 9 * x * x) - (1 - x * x)) / 4)
            v, f, g = terms(x)
            w, h, j = terms(y)
            m, nu = (v, v) if sign == 1 else (1 - v, 2 * (1 - v))
            p = (x * y * (d * (v * w - beta * f * h - F(".044"))
                          - n * ((v + w) / 2 - F(".3472")))
                 + x * (d * v - 1) * j + y * (d * w - 1) * g)
            q = x * (d * (beta * f - F(".0362")) - n * (v / 2 - F(".1452"))) - g
            r = x * (d * (beta * f + F(".1452") - m) + n * nu) - (1 + xi) * g
            s = x + y
            expanded = ((18 * beta - d * (3 * beta + 1)) * s
                        + (beta - 1) * (d - 2 - d * s) * (1 / x + 1 / y)
                        - F(".352") * d - F("1.2224") + (1 - n) * (F("1.2224") - 2 * s))
            equal(8 * p, x * y * expanded, "pair expansion")
            return p, q, r
        for i in range(3):
            lower = interpolate(lambda *args: coefficients(*args)[i], (xs, xs, xis))
            check(lower > 0, "independent signs", sign, beta, i, lower)


def comparison(k, q, b):
    """Verify the matrix identity entrywise, then average distinct group draws."""
    sign = 2 * q - 5
    D, e, _, theta, beta = parameters(k, q, b)
    h = tuple(x + 1 if q == 3 else -x for x in b)
    f = tuple((1 - x) / 4 for x in e)
    lam = (k * k - beta) / (k * D)
    mu = F(1, 2) if k >= 6 else F(0)
    gam = tuple(((beta - 1) / x - (9 * beta - 1) * x) / 4 for x in e)
    delta = scale(gam, F(sign, D))
    w = add(scale(theta, beta), delta, -sign * k)
    p = {(i, j): 4 * f[i] * f[j] - beta * theta[i] * theta[j]
         + h[i] * delta[j] + h[j] * delta[i] for i, j in PAIRS}
    inc = tuple(sum(p[pair] for pair in PAIRS if i in pair) for i in I)
    pi = inc if q == 3 else add(ONES, inc, -1)
    equal(inc, add(scale(f, 2), delta), "incidence")
    equal(sum(p.values()), 1, "pair mass")
    equal(sum(w), beta, "diagonal mass")
    for i, j in product(I, repeat=2):
        entry = sum(p[pair] * ((i in pair) - h[i]) * ((j in pair) - h[j]) for pair in PAIRS)
        equal(entry, (w[i] if i == j else 0) + (k * k - beta) * theta[i] * theta[j],
              "centered moment")
    def nu(t):
        return scale(t, 2) if q == 3 else add((2,) * 5, t, -4)
    if k == 5:
        equal(lam, F(32, 95), "five multiplier")
        for i in I:
            equal(w[i], F(36 + 3 * b[i], 133), "five deficit")
            equal(w[i] - pi[i] + lam * nu(f)[i], F(9 - b[i], 95), "five variance")
        for i, j in PAIRS:
            equal(p[i, j], F((16, 12, 15)[b[i] + b[j]], 133), "five pair")
    # A small simplex translated so that its theta-weighted center is nonzero.
    # Perturb each column within its group, preserving its uniform mean.
    W = tuple(tuple(F(i == j) - theta[j] + F(j - 2, 1000) for j in range(4)) for i in I)
    groups = [tuple(add(W[i], (1, 3, -2, 4), F((i + 2) * (2 * r - b[i]), 30000))
                    for r in range(b[i] + 1)) for i in I]
    size = prod(map(len, groups))
    S = linear(W, add(b, ONES))
    Z = scale(linear(W, h), F(1, 2))
    T0 = add(linear(W, ONES), Z, -6)
    bar = affine(W, Z)
    V = tuple(sum(norm(add(v, W[i], -1)) for v in group) / len(group)
              for i, group in enumerate(groups))
    deficits = tuple(1 - norm(W[i]) - V[i] for i in I)
    eta = scale(add(h, bar, -2), F(sign, k))
    equal(linear(W, eta), (0,) * 4, "weighted zero")
    check(sum(V) > 0 and norm(T0) > 0, "nontrivial test")
    a2, lhs = F(0), F(0)
    average_t = (0,) * 5
    pair_mean = dict.fromkeys(PAIRS, F(0))
    for columns in product(*groups):
        total = linear(columns, ONES)
        z = scale(S if q == 3 else add(total, S, -1), F(1, 2))
        t = affine(columns, z)
        check(min(t) > 0 and max(t) < F(1, 4), "test weights")
        average_t = add(average_t, t)
        a2 += norm(z)
        s = tuple(1 - norm(v) for v in columns)
        c = add(scale(add(f, t, -1), lam), add(bar, t, -1), mu)
        excess = {(i, j): norm(add(add(columns[i], columns[j]), z, -2)) - value(k)
                  for i, j in PAIRS}
        for pair in PAIRS:
            pair_mean[pair] += excess[pair]
        lhs += sum((p[i, j] - c[i] - c[j]) * excess[i, j] for i, j in PAIRS)
        lhs += dot(add(w, c, -1), s)
        J = sum(x / (1 - 4 * x) for x in t)
        weighted = sum(t[i] * t[j] * (1 / (1 - 4 * t[i]) + 1 / (1 - 4 * t[j]))
                       * excess[i, j] for i, j in PAIRS)
        equal(weighted, (1 + J) * (1 - norm(z) - dot(t, s)) - value(k) * (3 * J + 1) / 4,
              "weighted rows")
    check(average_t != scale(bar, size), "mean weights distinct")
    a2 /= size
    equal(a2, norm(Z) + (sum(V) / 4 if q == 2 else 0), "center variance")
    variance = add(add(add(w, pi, -1), nu(f), lam), nu(bar), mu)
    equal(lhs / size + dot(variance, V), beta - value(k), "comparison", k, q)
    for j in I:
        rho = eta[j]
        observed = sum(eta[i] * pair_mean[tuple(sorted((i, j)))] for i in I if i != j) / size
        residual = 2 * rho * V[j] if q == 3 else (6 * rho - 2) * V[j] - 2 * dot(eta, V)
        expected = (2 - value(k) - rho * (4 - value(k)) - 4 * (1 - 2 * rho) * dot(W[j], Z)
                    + 4 * (1 - rho) * a2 + (4 * rho - 1) * deficits[j]
                    - dot(eta, deficits) + residual)
        equal(observed, expected, "group row")
    return size


def polygon():
    # The cleared pair equations are quadratic on sum(y)=2. Vertices and edge
    # midpoints determine them there, including beyond the feasible polygon.
    M, star, c = F(11, 24), F(89, 112), F(1, 112)
    check(1 / (1 - (1 - M) ** 2) < F(27, 19), "polygon cap")
    equal(star / 5 - F(3, 20), c, "opposite threshold")
    equal(25 * (2 - star) / (22 - star), F(27, 19), "seven cost")
    equal(2 * M / 5 - F(3, 20), F(1, 30), "other polygons")
    equal((F(5, 8) - F(1, 2)) ** 2 + (F(5, 8) - F(1, 6)) / 3,
          F(97, 576), "both positive")
    check(F(97, 576) / 5 > F(1, 30), "vertex threshold")
    equal(M + 3 * M * M / 2, F(99, 128), "centroid")
    check(F(99, 128) < star and 2 * F(1, 12) ** 2 > c, "centroid slack")
    for n in range(3):
        a = F(9 - n, 2 * (10 - n))
        b = 2 * a - F(1, 2)
        equal(n * a + (5 - n) * b, 2, "active mass")
        least = n * (a * a + (a - F(1, 2)) ** 2 - c) + (5 - n) * b * b
        equal(least, (F(4, 5), F(803, 1008), star)[n], "active minimum")
    for i, j in tuple(indices(7)) + tuple((i, i) for i in range(7)):
        y = tuple(F((l == i) + (l == j)) for l in range(7))
        z = add((1,) * 7, y, -1)
        u = norm(y)
        D = 22 - u
        weights = {(r, s): 5 * ((y[r] + y[s] - F(1, 2)) ** 2 + 2 * y[r] * y[s]
                                 - u / 5 + F(3, 20)) for r, s in indices(7)}
        equal(sum(weights.values()), D, "polygon mass")
        for r in range(7):
            for s in range(r, 7):
                joint = sum(p for pair, p in weights.items() if r not in pair and s not in pair)
                expected = 20 * z[r] * z[s] + (25 * z[r] * (1 - z[r]) if r == s else 0)
                equal(joint, expected, "polygon second moment")
    # The seven-column equality model has two repeated pairs.
    h2, d2, q2 = F(3, 19), F(16, 19), F(32, 57)
    equal(25 * h2 / 9 + q2, 1, "singletons")
    equal((9 * h2, h2 / 9 + d2 + q2, 49 * h2 / 9 + q2), (F(27, 19),) * 3, "mixed costs")
    endpoint = (F(1), F(7, 13)) + (F(8, 13),) * 4
    equal(sum(endpoint), 4, "six mass")
    equal(norm(endpoint), F(474, 169), "six moment")
    check(norm(endpoint) < F(112, 39) < 3, "mixing")
    zero = []
    for i, j in indices(6):
        s = endpoint[i] + endpoint[j]
        cost = F(13, 4) * (s - F(20, 13)) ** 2 + sum(
            (x - (4 - s) / 4) ** 2 for l, x in enumerate(endpoint) if l not in (i, j))
        if cost == 0:
            zero.append((i, j))
    equal(zero, [(0, 1)], "strict pair")


def main():
    scalar_bounds()
    independent_signs()
    polygon()
    residues()
    cases = [(5, 2, counts(5, 2)), (6, 2, counts(6, 2)), (6, 3, counts(6, 3)),
             (8, 3, (0, 1, 1, 1, 2)), (9, 2, (0, 1, 2, 2, 2)), (10, 3, counts(10, 3))]
    total = sum(comparison(*case) for case in cases)
    print("PASS: exact scalar bounds, polynomial signs, omission moments, and models for k=4..105")
    print(f"PASS: {len(cases)} comparison identities over {total} transversals")


if __name__ == "__main__":
    main()
