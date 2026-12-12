"""Check the finite family used in the order-three lower bound."""

from fractions import Fraction
from itertools import combinations
from math import gcd
from random import Random


def require(condition, data):
    if not condition:
        raise ValueError(data)


def parameters(b):
    for h in range(max(2, (b + 3) // 4), b + 1):
        for u in range(1, h):
            if gcd(u, h) == 1:
                for v in range(0, 2 * ((b + 7) // 8), 2):
                    require(v < h, (b, u, h, v))
                    yield (Fraction(u, h), v)


def level(a, i):
    slope, v = a
    return 3 * i + (slope.numerator * i + v) // slope.denominator


def word(ranks, zeros):
    parts = []
    previous = 0
    for rank in ranks:
        require(previous <= rank <= zeros, (rank, previous, zeros))
        parts.append("0" * (rank - previous) + "1")
        previous = rank
    return "".join(parts) + "0" * (zeros - previous)


def deck(w):
    """Counts indexed by the binary tree with root 1 and children 2i, 2i+1."""
    counts = [0, 1] + [0] * 14
    for c in w:
        bit = int(c)
        for i in range(7, 0, -1):
            counts[2 * i + bit] += counts[i]
    return counts


def first_hit(a, lower, residue):
    slope, v = a
    h = slope.denominator
    return lower + ((residue - v) * pow(slope.numerator, -1, h) - lower) % h


def exchange(a, b, m):
    """Select four positions using congruences, without searching the words."""
    slope, v = a
    other, t = b
    h, k = slope.denominator, other.denominator
    i = first_hit(a, -m, h - 1)
    if slope == other:
        require(v >= t + 2, (a, b))
        j = first_hit(a, 1 - h, 0)
        e = h + pow(slope.numerator, -1, h)
    else:
        j = first_hit(b, 1, 0)
        end = first_hit((other, 0), h + 1, k - 1)
        e = next(d for d in range(1, end + 1)
                 if (d * slope.numerator + h - 1) // h - d * other.numerator // k == 2)
    require(-m <= i < i + e < j < j + e <= m, (a, b, i, j, e))
    return i + m, i + m + e, j + m, j + m + e


def check_length(n):
    b = (n - 3) // 80
    m, u = 8 * b, 32 * b + 1
    zeros, cut = n - (2 * m + 1), 40 * b + 2
    grid = sorted(parameters(b))
    require(n >= 323 and n <= 160 * b and b**3 <= 128 * len(grid), n)
    records = {}
    for a in grid:
        ranks = [u + level(a, i) for i in range(-m, m + 1)]
        require(ranks[0] >= 1 and ranks[-1] < zeros and ranks[m] == u, a)
        require(all(3 <= y - x <= 4 for x, y in zip(ranks, ranks[1:])), a)
        w = word(ranks, zeros)
        require(len(w) == n and w[cut - 1] == "1" and w[:cut].count("0") == u, a)
        records[a] = (ranks, w[:cut], w[cut:])
    for side in (1, 2):
        require(len({row[side] for row in records.values()}) == len(grid), (n, side))
    if b <= 10:
        pairs = combinations(grid, 2)
    else:
        rng = Random(n)
        pairs = [sorted(rng.sample(grid, 2)) for _ in range(40)]
        pairs += [(a, c) for a, c in zip(grid, grid[1:]) if a[0] == c[0]][:20]
    same = different = 0
    for low, high in pairs:
        x, left, _ = records[high]
        y, _, right = records[low]
        p = x[:m + 1] + y[m + 1:]
        i, ie, j, je = exchange(high, low, m)
        require(p[ie] + p[j] == p[i] + p[je] + 2, (high, low))
        p[i] += 1
        p[ie] -= 1
        p[j] -= 1
        p[je] += 1
        v = word(p, zeros)
        w = left + right
        require(len(w) == n and v < w and deck(v) == deck(w), (high, low))
        if high[0] == low[0]:
            same += 1
        else:
            different += 1
    require(different > 0 and (b < 9 or same > 0), (b, same, different))
    if b <= 10:
        require(2 * (same + different) == len(grid) * (len(grid) - 1), n)
    print(f"n={n} B={b} parameters={len(grid)} different={different} equal={same}")


if __name__ == "__main__":
    for size in (323, 402, 642, 722, 723, 802, 803, 1363, 2642):
        check_length(size)
