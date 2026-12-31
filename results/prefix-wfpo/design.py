"""Exact finite checks for the lower bound, with a sharp-profile witness.

The exhaustive loops concern only the small local design. The proof handles
arbitrary groups, committees and weights without enumerating elections.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb

POINTS = frozenset(range(37))
BASE = (1, 7, 9, 10, 12, 16, 26, 33, 34)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def translate(seed):
    return tuple(frozenset((a + h) % 37 for a in seed) for h in range(37))


def incidence(seed):
    require(len(seed) == len(set(seed)) == 9 and set(seed) <= POINTS, "seed")
    require(Counter((x - y) % 37 for x in seed for y in seed if x != y)
            == Counter({x: 2 for x in range(1, 37)}), "differences")
    rows = translate(seed)
    require(len(set(rows)) == 37, "rows")
    for i in POINTS:
        require(sum(i in row for row in rows) == 9, "degree")
    for i, j in combinations(POINTS, 2):
        require(sum({i, j} <= row for row in rows) == 2, "pair degree")
    for a, b in combinations(rows, 2):
        require(len(a & b) == 2, "pair intersection")
    for a, b, c in combinations_with_replacement(rows, 3):
        require(27 - len(a | b | c) >= 5, "triple repeat")
        if a != b:
            require(len(c & (a | b)) >= 3, "third row")
    return rows


def check_slopes():
    for j, repeats in [(0, 0), (1, 0), (2, 2), (3, 5)]:
        remaining = 37 - 9*j + 2*(j >= 2)
        require(remaining + 7*(repeats - j) >= 21, "local affine bound")
    require(-9 + 7*(3 - 1) > 0, "slope for larger j")
    require(2*Q(2, 7) <= 1, "cost of two repeated incidences")
    # The global comparison is bilinear in t and g. Check the two endpoints
    # of the t interval and both intercept and slope at g = 21.
    for t in [Q(1, 9), Q(1, 8)]:
        require((Q(21*21, 8) - 14)*(1 - 8*t) >= 0, "intercept")
        require(Q(21, 8)*(1 - 8*t) + 21*(t - Q(1, 9)) == Q(21, 72), "slope")


def witness(rows, gain, offset):
    # Use eight groups, hence 37 seats. In each group choose the same two
    # distinct rows. The 168 voters left over can be partitioned into eights.
    require(0 < offset < 37, "two distinct rows")
    repeat = rows[0] & rows[offset]
    single = POINTS - rows[0] - rows[offset]
    require(len(repeat) == 2 and len(single) == 21, "union")
    unused = [(g, v) for g in range(8) for v in sorted(single)]
    globals_ = [unused[i:i+8] for i in range(0, len(unused), 8)]
    require(2*8 + len(globals_) == 37 and all(len(d) == 8 for d in globals_), "committee")
    # Challenger uses only local rows. The coefficients invert the
    # point-by-row incidence matrix using the pair counts of the design.
    x = [(1 + gain)/9 + (len(row & repeat) - Q(4, 9))/7 for row in rows]
    require(all(0 <= p <= 1 for p in x), "cap")
    require(8*sum(x) == 37, "total")
    for v in POINTS:
        received = sum(p for row, p in zip(rows, x) if v in row)
        require(received == 1 + (v in repeat) + gain, "improvement")


def main():
    rows = incidence(BASE)
    check_slopes()
    gain = Q(21, 296)
    for offset in range(1, 37):
        witness(rows, gain, offset)
    for bad in [lambda: incidence(BASE[:-1] + (0,)), lambda: incidence(BASE[:-1]),
                lambda: witness(rows, gain, 0), lambda: witness(rows, gain + Q(1, 296), 1),
                lambda: witness(rows, gain - Q(1, 296), 1)]:
        try:
            bad()
        except ValueError:
            continue
        raise RuntimeError("negative control accepted")
    print("PASS, 37 rows,", comb(39, 3), "triples with repetition, 36 sharp examples, 5 controls")


if __name__ == "__main__":
    main()
