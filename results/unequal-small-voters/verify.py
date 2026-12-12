#!/usr/bin/env python3
"""Exact finite checks for the unequal small voter power bound."""

from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial


def order_counts(weights):
    """Entry [i][q-1] counts labelled orders where i pivots at quota q."""
    counts = [[0] * sum(weights) for _ in weights]
    for order in permutations(range(len(weights))):
        prefix = 0
        for i in order:
            for q in range(prefix, prefix + weights[i]):
                counts[i][q] += 1
            prefix += weights[i]
    return counts


def subset_counts(weights):
    """Count orders by the two independent permutations around each voter."""
    n = len(weights)
    counts = [[0] * sum(weights) for _ in weights]
    for i, weight in enumerate(weights):
        others = [j for j in range(n) if j != i]
        for k in range(n):
            multiplicity = factorial(k) * factorial(n - k - 1)
            for before in combinations(others, k):
                prefix = sum(weights[j] for j in before)
                for q in range(prefix, prefix + weight):
                    counts[i][q] += multiplicity
    return counts


def check_game(weights):
    """Try every quota and every split of the sorted labels, including ties."""
    n, total = len(weights), sum(weights)
    orders = factorial(n)
    counts = order_counts(weights)
    assert counts == subset_counts(weights), weights
    checks = 0
    for quota, row in enumerate(zip(*counts), 1):
        assert sum(row) == orders, (weights, quota)
        for cut in range(n + 1):
            small = sum(weights[:cut])
            big, r = total - small, n - cut
            pivots = sum(row[cut:])
            low = weights[cut - 1] if cut else 1
            high = weights[cut] if r else low
            for d in range(low, high + 1):
                assigned = small + r * d
                case = weights, quota, cut, d
                for i in range(cut, n):
                    assert assigned * row[i] <= orders * (weights[i] + d - 1), (case, i)
                assert assigned * pivots <= orders * (big + r * (d - 1)), case
                assert min(assigned, big + r*d) * total <= 2 * big * assigned, case
                assert total * pivots <= 2 * orders * big, case
                checks += 1
    return checks


def state(n, b, d, k, gap):
    """The gap is quota minus prefix weight at slot k."""
    if gap > b:
        return 0, 0
    if gap > 0:
        return 1, (n + 1) * (b - gap) + k * d
    return 0, (n + 1) * (b - 1 + d)


def check_edges():
    checks = 0
    for n, b, d in product(range(7), range(1, 8), range(1, 5)):
        for gap in range(-2, b + 10):
            hit, top = state(n, b, d, n, gap)
            assert 0 <= top <= (n + 1) * (b - 1 + d) - d * hit, (n, b, d, gap)
            for k in range(n):
                hit, start = state(n, b, d, k, gap)
                for w in range(8):
                    end_hit, end = state(n, b, d, k + 1, gap - w)
                    for v in range(min(w, d) + 1):
                        cost = (d + (n - k) * v) * hit + (k + 1) * v * end_hit
                        assert 0 <= start <= end - cost, (n, b, d, k, gap, w, v)
                        checks += 1
    return checks


def check_sharpness():
    checks = 0
    for s in (1, 2, 3, 5, 11):
        for k in range(2, 13):
            quota = k * s
            weights = (quota,) + (s,) * (k - 1)
            pivots = subset_counts(weights)[0][quota - 1]
            assert pivots == factorial(k), (s, k)
            # Cross-multiply power / weight share = 2 - 1/k.
            assert pivots * sum(weights) * k == (2 * k - 1) * quota * factorial(k), (s, k)
            checks += 1
    return checks


def main():
    if not __debug__:
        raise SystemExit("Checks require assertions. Run Python without -O or -OO.")
    games = [
        w for n in range(1, 7) for w in combinations_with_replacement(range(1, 7), n)
    ]
    # Extra [s, 2s) games with unequal small weights and nonmultiple big weights.
    games.extend(
        (s, s + 1, 2*s - 1, 2*s, 2*s + 1, 3*s + 1) for s in (2, 3, 5, 11, 31)
    )
    cases = sum(check_game(w) for w in games)
    orders = sum(factorial(len(w)) for w in games)
    edges = check_edges()
    sharp = check_sharpness()
    print(f"Passed {len(games)} games, {orders} labelled orders, "
          f"{cases} quota/split/threshold cases")
    print(f"Passed {edges} potential edges and {sharp} sharpness cases")


if __name__ == "__main__":
    main()
