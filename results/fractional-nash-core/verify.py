"""Small rational checks for the fractional Nash core utility theorem.

A positive-utility allocation is optimal on the entire comparison simplex
if all price columns sum to at most n/k. Apply log(t) <= t - 1 to the
ratio of each voter's comparison utility to the incumbent utility.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product


def certificate(ballots, weights, allocation, budget):
    if not all(0 < w <= 1 and 0 <= x <= 1 and (w == 1 or x == 1)
               for w, x in zip(weights, allocation, strict=True)):
        return None
    if sum(allocation) > budget:
        return None
    utilities = [sum(weights[j] * allocation[j] for j in row) for row in ballots]
    if min(utilities) <= 0:
        return None
    prices = [[(w if j in row else 0) / u for j, w in enumerate(weights)]
              for row, u in zip(ballots, utilities, strict=True)]
    if any(sum(column) > Q(len(ballots)) / budget for column in zip(*prices)):
        return None
    return prices


def main():
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are active.")
    m = 3
    ballots = [tuple(j for j in range(m) if mask & (1 << j))
               for mask in range(1, 1 << m)]
    levels = [Q(0), Q(1, 2), Q(1)]
    discounts = [Q(1, 3), Q(1, 2), Q(2, 3), Q(1)]
    tested = accepted = fractional = pairs = 0
    for n in range(1, 4):
        for profile in combinations_with_replacement(ballots, n):
            seen = {}
            for x in product(levels, repeat=m):
                k = sum(x)
                if not k:
                    continue
                for w in product(*(discounts if t == 1 else [Q(1)] for t in x)):
                    tested += 1
                    prices = certificate(profile, w, x, k)
                    if prices is None:
                        continue
                    accepted += 1
                    fractional += int(k.denominator != 1)
                    for y, r, previous in seen.setdefault(k, []):
                        pairs += 1
                        for row in profile:
                            assert sum(x[j] - y[j] for j in row) == 0
                        for j in range(m):
                            if x[j] != y[j]:
                                assert w[j] == r[j] == 1
                            if x[j] or y[j]:
                                assert all(prices[i][j] == previous[i][j] for i in range(n))
                    seen[k].append((x, w, prices))
    assert (tested, accepted, fractional, pairs) == (25585, 916, 275, 3711)
    print(f"{tested} tested, {accepted} certified, {fractional} at noninteger budgets.")
    print(f"Utilities agree in all {pairs} comparisons.")


if __name__ == "__main__":
    main()
