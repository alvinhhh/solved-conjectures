"""Exact finite checks for the three-valued stopping examples, using Python 3.10+."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod


def check(statement, message):
    if not statement:
        raise ValueError(message)


def optimum(n, p, q, large, extra):
    """Full labelled history tree for tiny examples. Include every stop decision."""
    probabilities = (1 - p - q, p, q)
    values = (0, 1, large)
    leaves = []
    prophet = F(0)
    for sample in product(range(3), repeat=n):
        weight = prod(probabilities[x] for x in sample)
        if not weight:
            continue
        data = sample + ((1,) if extra else ())
        path = tuple((j, values[t]) for t in (1, 2, 0)
                     for j, v in enumerate(data) if v == t)
        leaves.append((path, weight))
        prophet += weight * max(values[v] for v in data)

    def value(k, paths):
        if k == n + int(extra):
            return F(0)
        observations = defaultdict(list)
        for path, weight in paths:
            observations[path[k]].append((path, weight))
        return sum(max(x * sum(w for _, w in group), value(k + 1, group))
                   for (_, x), group in observations.items())

    return value(0, leaves), prophet


def sample_check():
    """Conditioning on the whole set of ones gives a sharp upper bound here."""
    for n, extra, p in product((2, 3, 5), (False, True), (F(0), F(1, 4))):
        q = F(1, 10 * n)
        large = (1 - p) / (n * q)
        win, prophet = optimum(n, p, q, large, extra)
        high = 1 - (1 - q)**n
        miss = 0 if extra else (1 - p - q)**n
        check(prophet == 1 + (large - 1) * high - miss, "prophet value")
        # In the presence of ones, taking the first one earns the upper bound.
        # With no ones, take the first large value, if any.
        exact = 1 if extra else 1 - (1 - p)**n + large * ((1 - p)**n - miss)
        check(win == exact <= 1, "labelled optimum")
    # With a larger prize the one-unit upper bound can fail.
    check(optimum(3, F(0), F(1, 30), 20, True)[0] > 1, "calibration control")


def family(r):
    n, s = r**4, r**3
    p, q, large = F(1, r**2), F(1, r**6), r**2 - 1
    check(large * n * q == 1 - p, "calibration")
    high = 1 - (1 - q)**n
    miss = (1 - p - q)**n
    target = 1 - F(1, r)
    # Ignore the deterministic extra item, when present. In both versions
    # the following are the exact tail probabilities for our fixed-order rule.
    early = 1 - (1 - q)**(n - s)
    late = 1 - (1 - p - q)**s
    top = early + (1 - early) * late * q / (p + q)
    positive = early + (1 - early) * late
    check(top >= target * high and positive >= target, "tail comparison")
    check(1 + (large - 1) * high - miss >= 2 - 3 * p, "maximum lower bound")
    for t in (F(0), p / 3, p / 2, p):
        check(large * n * q / (1 - t) <= 1, "conditional payoff")
        check(1 + (large - 1) * high >= 2 - 3 * p, "maximum with baseline")
    return 1 / (2 - 3 * p) - F(1, 2)


def main():
    sample_check()
    print("12 labelled optimal stopping trees and 1 calibration control passed")
    for r in (2, 3, 4, 5, 6):
        bound = family(r)
        check(bound == F(3, 4 * r**2 - 6), "ratio bound")
        print(f"r={r}  ordinary items={r**4}  adversarial gain at most {bound}")


if __name__ == "__main__":
    main()
