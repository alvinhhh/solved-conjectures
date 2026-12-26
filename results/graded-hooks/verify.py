"""Small exact checks for the hook clause of arXiv:2612.40405v1, Conjecture 2(2).

Run with Python 3.8+ (standard library only). These tests do not prove the theorem.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb


def check(ok, label, *case):
    if not ok:
        raise ValueError(f"{label} failed for {case}")


@lru_cache(None)
def graded(e, shape):
    """Equations (2.5), (2.7), using the corners of the current Young diagram."""
    if not shape:
        return {0: 1}
    rows = shape + (0,)
    add = [(i + 1, w + 1) for i, w in enumerate(rows) if not i or rows[i - 1] > w]
    rem = [(i + 1, w) for i, w in enumerate(shape) if w > rows[i + 1]]
    out = Counter()
    for i, j in rem:
        delta = sum(sign for nodes, sign in ((add, 1), (rem, -1))
                    for row, col in nodes if row > i and (col - row - j + i) % e == 0)
        child = shape[:i - 1] + ((j - 1,) if j > 1 else ()) + shape[i:]
        for d, count in graded(e, child).items():
            out[d + delta] += count
    return dict(out)


def triples(a, b, c):
    return product(range(a + 1), range(b + 1), range(c + 1))


def subset_rows(a, b, c):
    rows = [Counter() for _ in range(a + b + c + 1)]
    for p, m, z in triples(a, b, c):
        rows[p + m + z][p - m] += comb(a, p) * comb(b, m) * comb(c, z)
    return rows


def check_hooks(stats):
    for e in range(3, 10):
        for length in range(19):
            a, b = length // e, (length + 1) // e
            c = length - a - b
            check(a <= b <= a + 1 and b <= c, "populations", e, length)
            for n, row in enumerate(subset_rows(a, b, c)):
                r = length - n
                actual = graded(e, (r + 1,) + (1,) * n)
                expected = {d + r // e + b - a: v for d, v in row.items()}
                check(actual == expected, "graded array", e, r, n, actual, expected)
                check(sum(actual.values()) == comb(length, n), "tableau count", e, r, n)
                for d in range(min(actual), max(actual) + 1):
                    v = actual.get(d, 0)
                    check(v > 0 and v*v >= actual.get(d-1, 0)*actual.get(d+1, 0),
                          "support or log-concavity", e, r, n, d)
                stats["hooks"] += 1


def check_cross_rows(stats):
    for a, b, c in product(range(5), repeat=3):
        rows = subset_rows(a, b, c)
        for n, (f, g) in enumerate(zip(rows, rows[1:])):
            for d, h in product(range(-b, a + 1), (-1, 1)):
                check(f[d]*g[d] >= f[d-h]*g[d+h], "(1)", a, b, c, n, d, h)
                stats["cross terms"] += 1


def raising(a, c, p, m, z):
    return (a - p)*z + m*(c - z)


def check_exchanges(stats):
    for c, (A, B) in product(range(2, 11), ((0, 0), (1, 0), (0, 1))):
        a, b = c - A, c - B
        rows = subset_rows(a, b, c)
        groups = defaultdict(list)
        for p, m, z in triples(a, b, c):
            groups[p + m + z, p - m].append((p, m, z))
        for (n, d), group in groups.items():
            for p, m, z in group:
                case = (a, b, c, p, m, z)
                s, t = c - z, a - c + 2*z - n
                base = raising(a, c, p, m, z)
                if p < a and z:
                    gain = base - raising(a, c, p + 1, m, z - 1)
                    check(gain == c + t - 1, "first gain", case)
                    stats["first moves"] += 1
                if m and s:
                    gain = base - raising(a, c, p, m - 1, z + 1)
                    check(gain == -t - 1, "second gain", case)
                    stats["second moves"] += 1
                P, M, Z = b - m, a - p, c - z
                check(raising(b, c, P, M, Z) == base and P - M == d + b - a
                      and b - c + Z - P - M == -c - t, "complement", case)
                if not (m and s and t >= 0):
                    continue
                f = rows[n]
                check(f[d+1] > 0 and f[d]*m*s*(c + 2*t)
                      <= f[d+1]*(b - m + 1)*(z + 1)*(c + t - 1), "bound on (2)", case)
                stats["probability bounds"] += 1
                if d < B - 1:
                    check(f[d] <= f[d+1], "left edge", case)
                    continue
                u, k = m - 1 + B, min(c, n)
                check(0 <= u <= m and z >= m + u and b - m + 1 == c - u
                      and n == 2*z - A - t, "parameters", case)
                check(k*(c + 2*t) <= 2*(z + 1)*(c + t - 1), "minimum", case)
                # All other triples in this group have the same size and sum.
                for q, minus, w in group:
                    j = minus - m
                    rate = raising(a, c, q, minus, w)
                    check((q, w) == (p + j, z - 2*j) and (j <= u or m <= j),
                          "signed shift", case, j)
                    check(rate - base == 4*j*j - (c + 2*t)*j, "rate change", case, j)
                    if j < m:
                        lower = 2*m*s + s*(u-j) + 2*m*u - 2*u*j + 4*j*j
                        rest = (m+s-j)*(z-m-u) + t*(z-2*j) + (m-u)*(m-j)
                        check(rate - lower == rest >= 0, "remainder", case, j)
                    factor = 2 if j >= m or s >= m else 1
                    check(rate >= 2*m*s + factor*m*u, "rate bound", case, j)
                    check(rate*(c - u) >= 2*m*s*c, "(4)", case, j)
                    check(rate*(b - m + 1)*(z + 1)*(c + t - 1) >= c*k*m*s*(c + 2*t),
                          "(3)", case, j)
                    stats["shifts"] += 1
                    stats["negative shifts"] += int(j < 0)
                    stats["shifts with j >= m"] += int(j >= m)


def main():
    stats = Counter()
    check_hooks(stats)
    check_cross_rows(stats)
    check_exchanges(stats)
    check(stats["negative shifts"] and stats["shifts with j >= m"], "shift coverage", stats)
    print("PASS", ", ".join(f"{count} {name}" for name, count in stats.items()))


if __name__ == "__main__":
    main()
