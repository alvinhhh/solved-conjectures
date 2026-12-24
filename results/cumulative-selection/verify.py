"""Exact checks for decreasing rewards, greedy orders and prefix capacities."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def horizons(rows, order):
    total, values = 0, []
    for t in range(len(order)):
        total += sum(rows[x][t] for x in order[:t+1])
        values.append(total)
    return values


def choices(rows, order=()):
    if len(order) == len(rows):
        yield order
        return
    i = len(order)
    scores = {x: sum(row[i:3*i+2]) for x, row in enumerate(rows) if x not in order}
    top = max(scores.values())
    for x, score in scores.items():
        if score == top:
            yield from choices(rows, order + (x,))


def instances():
    # Permuting labels preserves the set of competitive ratios. Retain ties
    # among identical rows so even label-dependent tie breaking is checked.
    cases = orders = comparisons = 0
    worst = F(1)
    for n in range(1, 5):
        types = list(combinations_with_replacement([2, 1, 0], n))
        for rows in combinations_with_replacement(types, n):
            cases += 1
            opt = list(map(max, zip(*(horizons(rows, p) for p in permutations(range(n))))))
            for p in choices(rows):
                orders += 1
                for a, b in zip(opt, horizons(rows, p)):
                    check(3*a <= 10*b, (rows, p, a, b))
                    comparisons += 1
                    if b:
                        worst = max(worst, F(a, b))
    check(worst == 2, worst)
    print("Row multisets, greedy orders, horizons, worst ratio:", cases, orders, comparisons, worst)


def bound(x, r):
    k = 3*x+9+r
    return F(69*x*x + (372, 439, 506)[r]*x + (501, 696, 927)[r], 7*k*k)


def harmonic():
    polynomials = [(216, 3132, 17172, 42228, 39312),
                   (270, 3996, 22026, 53576, 48512),
                   (270, 4644, 29802, 84568, 89536)]
    for r, coeff in enumerate(polynomials):
        check(sum(F(1, i) for i in range(4, 9+r)) >= bound(0, r), r)
        # The cleared difference has degree at most seven. Eight distinct
        # evaluations distinguish polynomials of that degree over Q.
        for x in range(8):
            k, m = 3*x+9+r, x+3
            need = 23*k*(k-1-m) - 8*k*(k-1) + 3*m*(m+1)
            check(7*k*k*bound(x, r) == need + 6*(r == 0), (x, r, need))
            diff = bound(x, r) + sum(F(1, k+i) for i in range(3))
            diff -= F(1, x+4) + bound(x+1, r)
            clear = 7*k*k*(k+3)**2*(k+1)*(k+2)*(x+4)
            expected = 0
            for a in coeff:
                check(a > 0, a)
                expected = expected*x + a
            check(clear*diff == expected, (x, r, diff))
    print("Harmonic bases and cleared polynomial identities:", 3, 3)


def capacities():
    small, count = [], 0
    for k in range(2, 201):
        weights, capacity, peak = 0, 0, 0
        for i in range(1, k):
            d = min(2*i, k-i)
            weights += d*(1 + (i % 3 == 0)) if k <= 8 else F(3*d, 2)
            capacity += F(d*d, 2*i)
            peak = max(peak, weights/capacity)
            check(3*weights <= 7*capacity, (k, i))
            count += 1
        if k <= 8:
            small.append(peak)
    check(small == [2, F(4, 3), F(36, 19), F(240, 121), F(50, 27),
                    F(280, 137), F(1960, 943)], small)
    print("Capacity prefixes through K=200:", count)


if __name__ == "__main__":
    instances()
    capacities()
    harmonic()
