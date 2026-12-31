"""Exact finite illustrations of a Poisson shift and a discontinuous hazard factor."""

from fractions import Fraction as F
from math import factorial, prod


def check(actual, expected):
    if actual != expected:
        raise ArithmeticError(f"{actual!r} != {expected!r}")


def poisson_shift():
    # Compare coefficients through j = 10 after removing the common exponential.
    rates = [F(j * j + 2, j + 1) for j in range(11)]
    for m in range(6):
        left = []
        for j, rate in enumerate(rates):
            coefficient = F(prod(j - i for i in range(m)), factorial(j))
            check(coefficient, F(1, factorial(j - m)) if j >= m else F(0))
            left.append(rate * coefficient)
        # x^m sum_k g_{k+m} x^k / k!
        right = [F(0)] * m + [
            rates[k + m] / factorial(k) for k in range(len(rates) - m)
        ]
        check(left, right)


def time_integral(h, root_h, t):
    # r = 1/2. The discontinuous factor a is 1/16 on (1, 4] and 1 elsewhere.
    cuts = [F(0)] + [z / h for z in (1, 4) if z / h < t] + [t]
    total = F(0)
    for start, end in zip(cuts, cuts[1:]):
        level = h * (start + end) / 2
        a = F(1, 16) if 1 < level <= 4 else F(1)
        root_a = F(1, 4) if a < 1 else F(1)
        check(root_a**2, a)
        total += (end - start) * root_h * root_a
    return total


def level_integral(h, root_h, t):
    z = h * t
    overlap = max(F(0), min(z, F(4)) - 1)
    return (z - F(3, 4) * overlap) / root_h


def hazard_prefixes():
    for t in (F(0), F(1, 8), F(1, 4), F(1, 2), F(1), F(2), F(4), F(5)):
        before, after = [], []
        for h, root_h in ((F(4), F(2)), (F(1), F(1))):
            check(root_h**2, h)
            before.append(t * root_h)
            after.append(time_integral(h, root_h, t))
            check(after[-1], level_integral(h, root_h, t))
        if t == 1:
            check(before, [F(2), F(1)])
            check(after, [F(7, 8), F(1)])
        print(f"t={t}  before=({before[0]}, {before[1]})  after=({after[0]}, {after[1]})")


if __name__ == "__main__":
    poisson_shift()
    hazard_prefixes()
