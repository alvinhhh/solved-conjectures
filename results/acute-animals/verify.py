"""Reproduce the counts and compare them with independent lattice and walk models."""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from math import comb, prod
from pathlib import Path


def check(got, expected, where):
    if got != expected:
        raise ValueError(f"{where}: got {got}, expected {expected}")


def factor(d, p, c):
    return comb(p + c - d, c) if p >= d else 0


def sources(d, row):
    """Counts in order of the source row, bottom first."""
    return tuple(prod(factor(d, a, b) if j >= k else factor(d, b, a)
                      for j, (a, b) in enumerate(zip(row, row[1:])))
                 for k in range(len(row)))


def compositions(n):
    if n == 0:
        yield ()
    for a in range(1, n + 1):
        for tail in compositions(n - a):
            yield (a,) + tail


def grow(current, d):
    """Try every single-site attachment. Deduplicate all growth histories."""
    following = set()
    for shape in current:
        candidates = {(x + dx, y + dy) for x, y in shape
                      for dx, dy in ((1, -1), (1, 1), (2, 0))}
        for a, b in candidates - shape:
            if b == 0 or sum(t < a and abs(z - b) == 1 for t, z in shape) >= d:
                following.add(shape | {(a, b)})
    return following


def grouped_gain(d, pairs, tail):
    """Evaluate (1) in the proof using sorted pairs from the outside in."""
    def L(a, b):
        return factor(d, a, b)

    a, b = pairs[-1]
    gain = L(b, a) - L(a, b)
    for (x, y), (p, q) in zip(pairs, pairs[1:]):
        gain *= L(p, x) * L(q, y) - L(p, y) * L(q, x)
    a, b = pairs[0]
    return gain * (L(b, tail[0]) - L(a, tail[0])) * prod(
        L(u, v) for u, v in zip(tail, tail[1:]))


def direct(d, last):
    shapes = {frozenset({(0, 0)})}
    total = groups = 0
    for n in range(1, last + 1):
        actual = Counter()
        for shape in shapes:
            counts = Counter(y for _, y in shape)
            row = tuple(counts[i] for i in range(min(counts), max(counts) + 1))
            actual[row, -min(counts)] += 1
        gains = Counter()
        subtotal = 0
        for row in compositions(n):
            values = sources(d, row)
            weights = [comb(p, d) for p in row]
            whole, pairs = sum(values), sum(weights)
            for k, v in enumerate(values):
                check(actual[row, k], v, ("sites", d, row, k))
                check(v * pairs, whole * weights[k], ("source", d, row, k))
            for k in range((len(row) - 1) // 2):
                pairs = tuple(tuple(sorted((row[i], row[2*k + 1 - i]))) for i in range(k + 1))
                tail = row[2*k + 2:]
                gains[pairs, tail] += actual[row, k + 1] - actual[row, k]
            subtotal += whole
        for (pairs, tail), gain in gains.items():
            check(gain, grouped_gain(d, pairs, tail), ("paired class", d, pairs, tail))
            check(gain >= 0, True, ("sign", d, pairs, tail))
        groups += len(gains)
        check(len(shapes), subtotal, ("total", d, n))
        total += subtotal
        if n < last:
            shapes = grow(shapes, d)
    print(f"Direct growth at quota {d}, sizes 1 to {last}: {total:,} site sets, {groups:,} groups")


@cache
def side(d, parent, height, area):
    """One side of a given height. The parent's sites are excluded from area."""
    if height == 0:
        return int(area == 0)
    if parent < d or area < (height - 1) * d + 1:
        return 0
    if height == 1:
        return factor(d, parent, area)
    return sum(factor(d, parent, c) * side(d, c, height - 1, area - c)
               for c in range(d, area - (height - 2) * d))


def fixed(n, d, low, high, p):
    return sum(side(d, p, low, j) * side(d, p, high, n - p - j)
               for j in range(low, n - p - high + 1))


def census(last):
    result = Counter()
    for n in range(1, last + 1):
        for w in range(n):
            for low in range(w + 1):
                for p in range(1, n - w + 1):
                    count = fixed(n, 2, low, w - low, p)
                    if count:
                        result[n, low, w - low, p] = count
    return result


def walks(last):
    """Accumulate vertex walks, without reconstructing any site set.

    The prefix UDU has visited 0 and 1 twice each. A first visit to a new
    extreme forces the next step inward. Count positive crossings of edge 0.
    """
    current = {(0, 1, 1, False, 2): 1}
    counts = Counter({(1, 0, 0, 1): 1})
    for length in range(4, 2 * last + 1):
        following = Counter()
        for (lo, hi, x, fresh, p), count in current.items():
            for y in (x - 1, x + 1):
                new = y < lo or y > hi
                if (fresh and new) or abs(y) > 2 * last - length:
                    continue
                key = min(lo, y), max(hi, y), y, new, p + (x == 0 and y == 1)
                following[key] += count
                if y == 0:
                    counts[length // 2, -lo, hi - 1, p] += count
        current = following
    return counts


def compare(label, actual, expected):
    if actual != expected:
        for key in sorted(actual.keys() | expected.keys()):
            check(actual.get(key), expected.get(key), (label, key))
    print(f"{label}: {len(expected):,} categories, {sum(expected.values()):,} shapes")


def read_columns(path):
    data = {}
    for line in path.read_text(encoding="ascii").splitlines():
        n, low, high, p, v = map(int, line.split())
        key = n, low, high, p
        if key in data or v <= 0:
            raise ValueError(f"Invalid census row: {line}")
        data[key] = v
    return data


def thresholds():
    comparisons = 0
    for d in range(1, 6):
        for w in range(2, 11):
            for k in range(w // 2):
                cut = d * (w - 1) + 2 + k + (d == 1)
                for n in range(1, cut + 5):
                    def at(j):
                        return sum(fixed(n, d, j, w - j, p) for p in range(1, n - w + 1))
                    difference = at(k + 1) - at(k)
                    check(difference > 0, n >= cut, ("strict", d, w, k, n))
                    check(difference == 0, n < cut, ("equal", d, w, k, n))
                    if n == cut:
                        check(difference, 1 if k == 0 or d == 1 else d * (d - 1),
                              ("first increase", d, w, k))
                    comparisons += 1
    print(f"Source comparisons for quotas 1 to 5: {comparisons:,}")


def count(n):
    """Sum over all heights without listing compositions."""
    @cache
    def wing(p, m):
        if m == 0:
            return 1
        if p < 2:
            return 0
        return sum(factor(2, p, c) * wing(c, m - c) for c in range(1, m + 1))

    return sum(wing(p, j) * wing(p, n - p - j)
               for p in range(1, n + 1) for j in range(n - p + 1))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("columns", type=Path, nargs="?", help="output of columns.cpp")
    args = parser.parse_args()
    check(sources(2, (1, 3, 4, 2, 1)), (0, 60, 120, 20, 0), "five rows")
    for d, last in ((1, 9), (2, 11), (3, 11), (4, 11)):
        direct(d, last)
    rows = census(22)
    compare("Progressive bridges vs. row orders", walks(22), rows)
    if args.columns:
        compare("Column sets vs. row orders", read_columns(args.columns), rows)
    values = Counter()
    for (n, low, high, p), v in rows.items():
        values[n] += v
    for n in range(1, 23):
        check(count(n), values[n], ("unrestricted", n))
    for n, expected in ((12, [0, 1, 1, 1, 1, 1, 0]),
                        (13, [1, 19, 21, 21, 21, 19, 1]),
                        (14, [18, 205, 244, 246, 244, 205, 18])):
        table = [sum(rows[n, k, 6 - k, p] for p in range(1, n + 1)) for k in range(7)]
        check(table, expected, ("seven rows", n))
    check(values[22], 22_031_256_447, "size 22")
    check(sum(values.values()), 30_625_709_227, "through size 22")
    print("Counts at sizes 1 to 22:", *(values[n] for n in range(1, 23)))
    thresholds()
    large = count(100)
    check(large, 13866512298027973025659691687071161635348918606937901476, "size 100")
    print("Count at size 100:", large)


if __name__ == "__main__":
    main()
