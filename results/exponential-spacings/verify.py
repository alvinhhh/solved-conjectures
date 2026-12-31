#!/usr/bin/env python3
"""Exact illustrative checks for PROOF.md; finite examples are not a proof.

Labels are positions in each rate tuple, so equal-rate clocks stay distinct.
Given a race order, gaps are independent exponentials with the successive
remaining total rates. At threshold log(b), their tails are exactly b**(-rate).
An independent inclusion-exclusion calculation checks order-statistic moments
directly from the original independent lifetimes, without using race orders.
"""

from fractions import Fraction as F
from itertools import combinations, permutations, product


BASES = (2, 3)  # Every (x, y) in {log(2), log(3)} squared is checked.
SAMPLES = (
    (1, 2),
    (1, 1, 1),
    (1, 1, 2),
    (3, 1, 2),
    (2, 2, 2, 2),
    (1, 2, 1, 3),
    (1, 2, 3, 4, 5),
    (2, 1, 2, 3, 1),
)


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def lifetime_moments(rates, rank):
    """Integrate P(X_(rank)>t) and 2t P(X_(rank)>t) exactly.

    Sum over the set A of surviving labels, |A| >= n-rank+1. Expand
    product(1-exp(-lambda*t)) over the failed labels by inclusion-exclusion.
    Each resulting exponential of rate v contributes 1/v and 2/v**2.
    """
    n = len(rates)
    full = (1 << n) - 1
    coefficients = {}
    for alive in range(1, full + 1):
        if alive.bit_count() < n - rank + 1:
            continue
        failed = full ^ alive
        subset = failed
        while True:
            mask = alive | subset
            sign = (-1) ** subset.bit_count()
            coefficients[mask] = coefficients.get(mask, 0) + sign
            if subset == 0:
                break
            subset = (subset - 1) & failed
    first = second = F(0)
    for mask, coefficient in coefficients.items():
        v = sum(rate for label, rate in enumerate(rates) if mask >> label & 1)
        first += F(coefficient, v)
        second += F(2 * coefficient, v * v)
    return first, second


def verify(rates):
    n = len(rates)
    check(all(type(rate) is int and rate > 0 for rate in rates), rates)
    pairs = list(combinations(range(n), 2))
    means = [F(0) for _ in rates]
    seconds = [F(0) for _ in rates]
    cross = {pair: F(0) for pair in pairs}
    tails = {b: [F(0) for _ in rates] for b in BASES}
    joint = {(i, j, b, c): F(0) for i, j in pairs
             for b, c in product(BASES, repeat=2)}
    mass = F(0)
    orders = 0
    for order in permutations(range(n)):
        remaining = sum(rates)
        weight = F(1)
        totals = []
        for label in order:
            totals.append(remaining)
            weight *= F(rates[label], remaining)
            remaining -= rates[label]
        mass += weight
        orders += 1
        conditional_means = [F(1, v) for v in totals]
        conditional_tails = {b: [F(1, b**v) for v in totals] for b in BASES}
        for i, v in enumerate(totals):
            means[i] += weight * conditional_means[i]
            seconds[i] += weight * F(2, v * v)
            for b in BASES:
                tails[b][i] += weight * conditional_tails[b][i]
        for i, j in pairs:
            cross[i, j] += weight * conditional_means[i] * conditional_means[j]
            for b, c in product(BASES, repeat=2):
                joint[i, j, b, c] += (
                    weight * conditional_tails[b][i] * conditional_tails[c][j]
                )
    check(mass == 1, (rates, "race probability mass", mass))
    for rank in range(1, n + 1):
        direct_first, direct_second = lifetime_moments(rates, rank)
        race_first = sum(means[:rank], F(0))
        race_second = sum(seconds[:rank], F(0)) + 2 * sum(
            (cross[i, j] for i, j in pairs if j < rank), F(0)
        )
        check((race_first, race_second) == (direct_first, direct_second),
              (rates, rank, "independent order-statistic moments"))
    all_equal = len(set(rates)) == 1
    for i, j in pairs:
        equality = i == 0 or all_equal
        covariance = cross[i, j] - means[i] * means[j]
        check(covariance >= 0 and (covariance == 0) == equality,
              (rates, i + 1, j + 1, "covariance", covariance))
        for b, c in product(BASES, repeat=2):
            excess = joint[i, j, b, c] - tails[b][i] * tails[c][j]
            check(excess >= 0 and (excess == 0) == equality,
                  (rates, i + 1, j + 1, b, c, "joint tail excess", excess))
    return orders, len(pairs), 2 * n


def main():
    orders = pairs = moments = 0
    for rates in SAMPLES:
        count, pair_count, moment_count = verify(rates)
        orders += count
        pairs += pair_count
        moments += moment_count
    print(f"PASS: {len(SAMPLES)} samples; {orders} labelled race orders; "
          f"{pairs} covariance checks; {4 * pairs} joint-tail checks.")
    print(f"Exact sign and equality criteria passed; {moments} independent "
          "order-statistic moment checks passed.")
    print("Thresholds: x,y in {log(2), log(3)}.")


if __name__ == "__main__":
    main()
