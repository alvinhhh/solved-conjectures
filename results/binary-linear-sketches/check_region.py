"""Exact finite tests of the truncation region for binary linear sketches.

Run with Python 3.10 or later. These examples do not prove the general result.
"""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import prod


def rrefs(n, k):
    """One reduced row echelon matrix per k-dimensional binary row space."""
    for pivots in combinations(range(n), k):
        free = [(i, j) for i, p in enumerate(pivots)
                for j in range(p + 1, n) if j not in pivots]
        for bits in product((0, 1), repeat=len(free)):
            rows = [1 << p for p in pivots]
            for (i, j), bit in zip(free, bits):
                rows[i] |= bit << j
            yield tuple(rows)


def weights(n, p):
    """Per-word numerators by Hamming weight, with denominator p.denominator ** n."""
    u, v = p.numerator, p.denominator - p.numerator
    return [u**i * v**(n - i) for i in range(n + 1)]


def dominates(source, target):
    """Compare sums of (P - t Q)_+ for all t >= 0 (binary Blackwell criterion).

    Each hypothesis has the same denominator on both sides, so the omitted
    denominators just rescale t. Test 0 and every finite knot of either curve.
    Beyond the last knot only the constant terms with Q = 0 remain.
    """
    def call(law, u, v):
        return sum(d for x, y in law if (d := v*x - u*y) > 0)

    knots = {(x, y) for x, y in source + target if y}
    knots.add((0, 1))
    return all(call(source, u, v) >= call(target, u, v) for u, v in knots)


def predicted(n, k, a, b):
    a, b = sorted((a, b))
    if k in (0, n) or a == b or a <= F(1, 2) <= b:
        return True
    if a > F(1, 2):
        a, b = 1 - b, 1 - a
    s, t = a / (1 - a), b / (1 - b)
    return b * t**k >= b - a + a * s**k


def cases(k):
    grid = [F(0), F(1, 7), F(1, 4), F(1, 3), F(2, 5), F(1, 2),
            F(3, 5), F(2, 3), F(3, 4), F(6, 7), F(1)]
    yield from combinations_with_replacement(grid, 2)
    # Strict brackets at a = 1/4. The grid also hits equality at k = 1, 2.
    if 1 <= k <= 6:
        center = (333333, 400000, 432675, 450524, 461279, 468307)[k - 1]
        a = F(1, 4)
        for b in (F(center - 1, 10**6), F(center + 1, 10**6)):
            yield a, b
            yield b, a
            yield 1 - b, 1 - a


def profile(n, rows):
    """Fiber weight lists determine both laws up to a common output relabeling."""
    fibers = [[] for _ in range(1 << len(rows))]
    outputs = [0]
    for j in range(n):
        column = sum(((row >> j) & 1) << i for i, row in enumerate(rows))
        outputs += [y ^ column for y in outputs]
    for x, y in enumerate(outputs):
        fibers[y].append(x.bit_count())
    return tuple(sorted(tuple(sorted(fiber)) for fiber in fibers))


def check(n, k):
    spaces = set(rrefs(n, k))
    expected = prod(2**n - 2**i for i in range(k)) // prod(2**k - 2**i for i in range(k))
    if len(spaces) != expected:
        raise ArithmeticError(("row space count", n, k, len(spaces), expected))

    pairs = list(cases(k))
    params = {p for pair in pairs for p in pair}
    raw = {}
    for p in params:
        w = weights(k, p)
        raw[p] = [w[x.bit_count()] * p.denominator**(n - k) for x in range(1 << k)]

    profiles = {profile(n, rows) for rows in spaces}
    witness = None
    if 0 < k < n:
        # Identity with one all-ones column and all other columns zero.
        rows = tuple((1 << i) | (1 << k) for i in range(k))
        if rows not in spaces:
            raise ArithmeticError(("missing witness", n, k))
        witness = profile(n, rows)
    excluded = {(a, b) for a, b in pairs if not predicted(n, k, a, b)}
    failed = set()
    for fibers in profiles:
        out = {}
        for p in params:
            w = weights(n, p)
            out[p] = [sum(w[i] for i in fiber) for fiber in fibers]
            if sum(out[p]) != p.denominator**n or sum(raw[p]) != p.denominator**n:
                raise ArithmeticError(("normalization", n, k, p))
        failures = {(a, b) for a, b in pairs
                    if not dominates(list(zip(raw[a], raw[b])), list(zip(out[a], out[b])))}
        if fibers == witness and failures != excluded:
            raise ArithmeticError(("witness mismatch", n, k, failures ^ excluded))
        failed.update(failures)
    if failed != excluded:
        raise ArithmeticError(("region mismatch", n, k, failed ^ excluded))
    return len(spaces), len(profiles), len(pairs), len(excluded)


if __name__ == "__main__":
    results = [check(n, k) for n in range(1, 8) for k in range(n + 1)]
    print(f"Checked {sum(m for m, _, _, _ in results)} row spaces for 0 <= k <= n, 1 <= n <= 7.")
    print(f"{sum(r*c for _, r, c, _ in results)} distinct profile and parameter checks. "
          f"Confirmed {sum(c-f for _, _, c, f in results)} universal cases and "
          f"{sum(f for _, _, _, f in results)} exclusions.")
