"""Exact finite checks for P(n) and C(n) of folded partitions.

Run with python3 -IB verify.py or python3 -IBO verify.py (Python 3.9+).
Only the standard library is needed. All results go to standard output.

Definitions 2.3, 3.1-3.3 and Table 1 of https://arxiv.org/pdf/2612.31666v1
specify the geometry, the two tests and the reference counts. Each original
partition counts once, even when several yield the same array of heights.

Three computations are compared separately at each size and Durfee size.
The geometric computation reflects individual cells and knows no gap data.
The rational computation uses gap residues and formal geometric series.
The finite sum uses explicit residue words, remainder tuples and binomials.
These checks concern finite coefficients, not asymptotic estimates.
"""

from collections import Counter
from itertools import product
from math import comb, isqrt, lcm


LIMIT = 34

# Table 1, p. 12. Each row gives n, p(n), P(n), C(n).
TABLE = (
    (1, 1, 1, 1), (2, 2, 2, 2), (3, 3, 3, 3), (4, 5, 5, 5),
    (5, 7, 5, 5), (6, 11, 8, 8), (7, 15, 11, 9), (8, 22, 19, 13),
    (9, 30, 22, 14), (10, 42, 31, 21), (11, 56, 33, 21), (12, 77, 50, 32),
    (13, 101, 57, 33), (14, 135, 85, 47), (15, 176, 102, 50), (16, 231, 141, 66),
    (17, 297, 164, 70), (18, 385, 234, 100), (19, 490, 266, 100),
    (20, 627, 350, 131), (21, 792, 401, 147), (22, 1002, 496, 184),
    (23, 1255, 569, 194), (24, 1575, 738, 257),
)


def check(actual, expected, label):
    if actual != expected:
        raise ValueError(f"{label}: got {actual!r}, expected {expected!r}")


# Geometry. Coordinates here start at zero.
def partitions(n, cap):
    """Choose successive row lengths in weakly decreasing order."""
    if n == 0:
        yield ()
        return
    for first in range(min(n, cap), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def reflect(cell, d):
    """Fold [cell, cell+1] about each intervening crease, outermost first."""
    while cell >= d:
        crease = (cell // d) * d
        cell = 2 * crease - cell - 1
    return cell


def fold(shape):
    d = sum(width >= i for i, width in enumerate(shape, 1))
    x = [[0] * d for _ in range(d)]  # vertical layers
    y = [[0] * d for _ in range(d)]  # horizontal layers
    for i, width in enumerate(shape):
        for j in range(width):
            if i >= d:
                x[reflect(i, d)][j] += 1
            elif j >= d:
                y[i][reflect(j, d)] += 1
    h = [[1 + x[i][j] + y[i][j] for j in range(d)] for i in range(d)]
    return x, y, h


def decreasing(lines):
    return all(a >= b for line in lines for a, b in zip(line, line[1:]))


def classify(x, y, h):
    plane = decreasing(h) and decreasing(zip(*h))
    strips = decreasing(y) and decreasing(zip(*x))
    return plane, strips


def direct(limit):
    """For each d, record unrestricted counts, P_d and C_d by size."""
    counts = [tuple([0] * (limit + 1) for _ in range(3))
              for _ in range(isqrt(limit) + 1)]
    for n in range(limit + 1):
        for shape in partitions(n, n):
            x, y, h = fold(shape)
            plane, strips = classify(x, y, h)
            if sum(map(sum, h)) != n or (strips and not plane):
                raise ValueError(f"Invalid fold for {shape}: {(x, y, h)}")
            total, p, c = counts[len(h)]
            total[n] += 1
            p[n] += plane
            c[n] += strips
    return counts


# Rational functions. Indices i, j in the formulas start at one.
def visits(d, i, length):
    """Position i is reached on steps d+1-i and d+i of each period."""
    turns, tail = divmod(length, 2 * d)
    return 2 * turns + (tail >= d + 1 - i) + (tail >= d + i)


def charge(a, b):
    """Return sum_j j e_j(r,s) for the two lists of suffix sums."""
    d = len(a)
    cost = 0
    for j in range(1, d):
        if any(u % (2 * d) == d - j
               and visits(d, i, b[j - 1]) == visits(d, i, b[j])
               for i, u in enumerate(a, 1)):
            cost += j  # one period covers every witness at this boundary
    return cost


def expand(numerator, steps, limit):
    """Divide by each (1-q^step) in turn, discarding degrees above limit."""
    coefficients = [numerator.get(n, 0) for n in range(limit + 1)]
    for step in steps:
        for n in range(step, limit + 1):
            coefficients[n] += coefficients[n - step]
    return coefficients


def descending(a):
    """G(r), evaluated on the list a of suffix sums."""
    d = len(a)
    return all(u % (2 * d) == 0 or u % (2 * d) >= d for u in a)


def rational(d, limit, *, boundary=charge, admissible=descending):
    """Expand the gap formulas. The two keyword arguments permit fault tests."""
    m = 2 * d
    # Keep complete numerators for d <= 3 to check their total multiplicity.
    # For larger d every omitted word already exceeds the degree budget.
    budget = limit - d * d
    words = []
    side = Counter()
    for r in product(range(m), repeat=d):
        w = sum(j * gap for j, gap in enumerate(r, 1))
        if d > 3 and w > budget:
            continue
        a = tuple(sum(r[i:]) for i in range(d))
        words.append((w, a))
        if admissible(a):
            side[w] += 1

    p_num = Counter()
    for (w, a), (v, b) in product(words, repeat=2):
        if d > 3 and w + v > budget:
            continue
        degree = d * d + w + v + m * (boundary(a, b) + boundary(b, a))
        p_num[degree] += 1
    c_num = Counter()
    for (w, k), (v, t) in product(side.items(), repeat=2):
        c_num[d * d + w + v] += k * t
    if d <= 3:
        check(sum(p_num.values()), m ** (2 * d), f"P numerator d={d}")
        check(sum(c_num.values()), (d + 1) ** (2 * d), f"C numerator d={d}")
    steps = [m * j for j in range(1, d + 1)] * 2
    return expand(p_num, steps, limit), expand(c_num, steps, limit)


def multiplicity_c(d, limit):
    """Alternative C formula, grouping strip lengths by admissible residue."""
    m = 2 * d
    residues = (0, *range(d, m))
    budget = limit - d * d
    side = [0] * (budget + 1)
    for t in product(range(d + 1), repeat=len(residues)):
        if sum(t) != d:
            continue
        start = sum(h * count for h, count in zip(residues, t))
        steps = (m * j for count in t for j in range(1, count + 1))
        for n, value in enumerate(expand({start: 1}, steps, budget)):
            side[n] += value
    square = [sum(side[k] * side[n - k] for k in range(n + 1))
              for n in range(budget + 1)]
    return [0] * (d * d) + square


# Finite sums. No generating-function expansion or visits() calculation here.
def binomial(d, surplus, period):
    """B_d(surplus/period), including the zero extension."""
    x, remainder = divmod(surplus, period)
    if x < 0 or remainder:
        return 0
    return comb(x + 2 * d - 1, 2 * d - 1)


def literal(d, limit):
    """Sum over r, s and all 2d coordinates of T, retaining multiplicities.

    For d <= 2 the full Cartesian products are evaluated at every n >= d^2.
    For d >= 3 skip only terms forced to vanish by nonnegative weights.
    """
    m = 2 * d
    period = m * lcm(*range(1, d + 1))
    budget = limit - d * d
    # No suffix sum exceeds d(m-1). Equal visit counts mean that i is
    # absent between the two cuts of this explicit sequence of positions.
    path = (tuple(range(d, 0, -1)) + tuple(range(1, d + 1))) * d

    def forced(a, b):
        return sum(j for j in range(1, d)
                   if any(u % m == d - j and i not in path[b[j]:b[j - 1]]
                          for i, u in enumerate(a, 1)))

    allowed = {0, *range(d, m)}
    sides = []
    for gaps in product(range(m), repeat=d):
        lengths = []
        height = 0
        for gap in reversed(gaps):
            height += gap
            lengths.append(height)
        weight = sum(lengths)
        if d <= 2 or weight <= budget:
            good = all(u % m in allowed for u in lengths)
            sides.append((weight, lengths[::-1], good))

    costs = [m * j for j in range(1, d + 1) for _ in range(2)]
    bounds = [period // cost for cost in costs]
    if d >= 3:
        bounds = [min(bound, budget // cost + 1)
                  for bound, cost in zip(bounds, costs)]
    offsets = []
    for t in product(*(range(bound) for bound in bounds)):
        v = sum(cost * entry for cost, entry in zip(costs, t))
        if d <= 2 or v <= budget:
            offsets.append(v)  # distinct tuples can have equal weights

    p = [0] * (limit + 1)
    c = [0] * (limit + 1)
    for (w, a, ga), (z, b, gb) in product(sides, repeat=2):
        if d >= 3 and w + z > budget:
            continue
        shift = m * (forced(a, b) + forced(b, a))
        for v in offsets:
            base = d * d + w + z + v
            first = d * d if d <= 2 else base
            for n in range(first, limit + 1):
                p[n] += binomial(d, n - base - shift, period)
                if ga and gb:
                    c[n] += binomial(d, n - base, period)
    return p, c


def controls():
    check([reflect(j, 3) for j in range(3, 12)],
          [2, 1, 0, 0, 1, 2, 2, 1, 0], "three successive folds")
    # Example 3.7, p. 11. The combined array passes despite a rising strip.
    check(fold((3, 2, 1, 1, 1)),
          ([[2, 0], [1, 0]], [[0, 1], [0, 0]], [[3, 2], [2, 1]]),
          "Example 3.7")
    for shape, expected in (
        ((), (True, True)),
        ((4, 2), (True, True)),
        ((3, 2), (False, False)),       # horizontal ascent
        ((2, 2, 1), (False, False)),    # vertical ascent
        ((3, 2, 1, 1, 1), (True, False)),
        ((3, 3, 1, 1, 1, 1), (True, False)),
        ((7, 7, 4, 2, 1), (False, False)),
    ):
        check(classify(*fold(shape)), expected, f"classification of {shape}")
    check(charge((1, 1), (0, 0)), 1, "two witnesses at one boundary")
    check(charge((1, 0), (3, 0)), 0, "compensation already present")
    check(charge((1, 0, 0), (0, 0, 0)), 2, "boundary index two")
    check([binomial(2, k, 8) for k in (-8, -1, 0, 7, 8, 16)],
          [0, 0, 1, 0, 4, 10], "binomial domain and multiplicities")


def negative_controls(counts):
    # At d=2, n=5 the shapes (3,2) and (2,2,1) each have one rising strip.
    # Omitting forced periods in P or reversing the allowed half-cycle in C
    # preserves numerator multiplicities but spuriously admits both shapes.
    wrong_p, wrong_c = rational(
        2, 5, boundary=lambda a, b: 0,
        admissible=lambda a: all(u % 4 <= 2 for u in a),
    )
    _, p, c = counts[2]
    check((p[5], c[5]), (0, 0), "physical exclusions at d=2, n=5")
    check((wrong_p[5], wrong_c[5]), (2, 2), "fault detection at d=2, n=5")


def main():
    controls()
    check(tuple(row[0] for row in TABLE), tuple(range(1, 25)), "Table 1 sizes")
    counts = direct(LIMIT)
    negative_controls(counts)
    check(tuple(col[0] for col in counts[0]), (1, 1, 1), "empty partition")
    for d in range(1, len(counts)):
        total, p, c = counts[d]
        series_p, series_c = rational(d, LIMIT)
        finite_p, finite_c = literal(d, LIMIT)
        other_c = multiplicity_c(d, LIMIT)
        unrestricted = expand({d * d: 1}, list(range(1, d + 1)) * 2, LIMIT)
        for n in range(LIMIT + 1):
            label = f"d={d}, n={n}"
            check(unrestricted[n], total[n], f"Durfee identity {label}")
            check(series_p[n], p[n], f"rational P {label}")
            check(series_c[n], c[n], f"rational C {label}")
            check(finite_p[n], p[n], f"binomial P {label}")
            check(finite_c[n], c[n], f"binomial C {label}")
            check(other_c[n], c[n], f"multiplicity C {label}")

    rows = [(n, *(sum(group[k][n] for group in counts) for k in range(3)))
            for n in range(LIMIT + 1)]
    for row in TABLE:
        check(rows[row[0]], row, f"Table 1 n={row[0]}")

    print("PASS  Geometric, compensation and binomial controls")
    print("PASS  Negative controls at d=2, n=5: both altered formulas give 2 instead of 0")
    print(f"PASS  {sum(row[1] for row in rows)} partitions including the empty partition")
    print(f"PASS  Durfee identity, rational and binomial P and C, multiplicity C"
          f" for n=0..{LIMIT}, d=1..{isqrt(LIMIT)}")
    print("PASS  Full numerator multiplicities for d=1..3")
    print("PASS  arXiv:2612.31666v1, Table 1, p. 12, all 24 rows")
    print()
    print(" n    p(n)    P(n)    C(n)")
    for n, total, p, c in rows:
        print(f"{n:2} {total:7} {p:7} {c:7}")


if __name__ == "__main__":
    main()
