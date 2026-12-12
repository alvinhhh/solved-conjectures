#!/usr/bin/env python3
"""Rational tests of normalized concave images, including endpoint jumps."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
import sys


def require(ok, problem):
    if not ok:
        raise ArithmeticError(problem)


def check(p, f, damage):
    y = [f(x) for x in p]
    total = sum(y)
    if not total:
        return 0
    n = len(p)
    q = [b / total for b in y]

    # Check the defining partial sums without using the proposed matrix.
    down, image = sorted(p, reverse=True), sorted(q, reverse=True)
    require(sum(image) == sum(down) == 1 and min(image) >= 0, "normalization")
    for k in range(1, n):
        require(sum(image[:k]) <= sum(down[:k]), "partial sum")

    d = [[F(0)] * n for _ in p]
    for i, x in enumerate(p):
        for j in range(i):
            z = p[j]
            if x != z:
                d[i][j] = d[j][i] = (z*y[i] - x*y[j]) / (z-x) / total
    for i, row in enumerate(d):
        row[i] = 1 - sum(row)
    if damage:
        d[0][0] += F(1, 127)
    for i, row in enumerate(d):
        require(min(row) >= 0 and sum(row) == 1, "stochastic row")
        require(row == [col[i] for col in d], "symmetry")
        require(sum(a*b for a, b in zip(row, p)) == q[i], "matrix identity")
    return 1


def profiles():
    yield lambda x: F(1)
    yield lambda x: x
    yield lambda x: 1-x
    yield lambda x: x*(1-x)
    yield lambda x: F(0 < x < 1)
    for z in (F(1, 11), F(1, 3), F(1, 2), F(8, 9)):
        yield lambda x, z=z: min(x/z, (1-x)/(1-z))
        yield lambda x, z=z: (x+2+min(x/z, (1-x)/(1-z))) if 0 < x < 1 else F(0)


def main():
    if sys.argv[1:] not in ([], ["--inject-error"]):
        raise SystemExit("usage: verify.py [--inject-error]")
    tests = list(profiles())
    count = 0
    for n in range(1, 7):
        for parts in combinations_with_replacement(range(11), n):
            if sum(parts) != 10:
                continue
            p = [F(x, 10) for x in parts]
            for f in tests:
                count += check(p, f, bool(sys.argv[1:]))
    require(count > 0, "empty test suite")
    print(f"{count} positive-sum cases passed, including sorted partial sums and matrix identities.")


if __name__ == "__main__":
    main()
