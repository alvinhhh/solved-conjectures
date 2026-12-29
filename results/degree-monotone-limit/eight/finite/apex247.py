"""Exact local inequalities and the affine degree count for APEX."""
from itertools import combinations_with_replacement, product


def check(name, actual, expected):
    if actual != expected:
        raise ArithmeticError(f"{name}: got {actual}, expected {expected}")


cap = 12 * 247
six = 3075 * 2 - 615 * 6
left = cap - six
check("six, remainder", (six, left), (2460, 504))
check("direct at six or seven", tuple(1768 * k - 10452 + 692 for k in (6, 7)), (848, 2616))
check("seven without charge", 3075 * 3 - 615 * 7, 4920)
check("excluded totals", min(4 * 848, 2 * 2616, six + 615, six + 1848 - 920) > cap, True)
five = min(692 * r + 1848 * j - 3460 for r in range(2, 6) for j in range(2, r + 1))
check("five with one or more equals", (3075 + 1233 - 4 * 615, five), (1848, 1620))
check("adjacent fives", 2 * five > cap, True)

# Start from the unexpanded costs, including the full charge to each short peak.
def budget(b, l, t):
    return 3081 * b + 1233 * (l + t)


def long(b, l, t):
    return budget(b, l, t) - 3223 * (4 - b - l - t) - 4248 * l - 1188 * t


def early(b, t, m):
    return budget(b, 0, t) - 1307 * (4 - b - t) - 2132 * m - 1188 * (t - m)


cases = [(b, l, t) for b, l, t in product(range(1, 5), range(4), range(4)) if b + l + t <= 4]
check("two successors, short suffix",
      min(budget(b, l, 0) - 2154 * l - 431 * (4 - b - l)
          for b, l, t in cases if b >= 2 and t == 0), 4320)
check("two successors, early prefix, allowing t=0",
      min(early(b, t, m) for b, l, t in cases if b >= 2 and l == 0 for m in range(t + 1)), 3548)
check("long prefix, multiple successors or t>=3",
      min(long(b, l, t) for b, l, t in cases if t and (b >= 2 or t >= 3)), 2984)
check("early prefix, one free neighbor",
      min(early(b, t, t - 1) + 1188 for b, l, t in cases if not l and t), 1700)
check("long prefix, t=2, free neighbor", min(long(1, l, 2) + 1188 for l in (0, 1)), 1136)
check("adjacent nonpeak", min(1700, 1136, 2984 - 572) + 1872 > cap, True)
check("early prefix, m<t", min(early(1, t, t - 1) for t in range(1, 4)), 512)

# A pair side is (number of end peaks, number supplying, direct four-input).
def side(h, s, direct):
    return budget(1, h, 1) - 4248 * h + 1144 * s - 1827 * (2 - h - direct)


sides = [(0, 0, 1), (1, 0, 1), (1, 1, 0), (2, 1, 0), (2, 2, 0)]
survivors = []
for a, b in combinations_with_replacement(sides, 2):
    if not (a[2] or b[2]) and a[1] == b[1] == 1:
        continue  # Two unique suppliers would violate peak avoidance.
    if side(*a) + side(*b) <= left:
        survivors.append((a, b))
check("pair configurations", survivors, [((2, 1, 0), (2, 2, 0))])

# Both expressions are affine in R, J and y. Compare the constant and every coefficient.
check("terminal correction times five", 12 * (5 * 1129 - 770 * 6), 5 * six)
for R, J, y in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)):
    Y, Z = 9 + y, 3 * J - y + 27
    twice_n2, n3, n4 = 4 * R + 2 * Z + Y, 4 * R + Z + Y, R + J + 18
    total = 6 * (-307 * twice_n2 + 2 * (52 * n3 + 411 * n4 + 1129))
    d = Y - 2 * (3 * J - y)
    check("degree identity", total, six + 60 * (R - J) - 252 * y + 698 * d)
check("positive even d", 2 * (698 - 252) > left, True)
check("direct parity alternative", (left // 431, 2 * (3 * 2 - 1) > 9), (1, True))

check("four high neighbors", 4 * 1233 - 3 * 594, 3150)
residual = [3 * 1233 - 1827 - 594 * i for i in range(3)]
check("three high neighbors", residual, [1872, 1278, 684])
# These are arithmetic candidates only. Pair each charge with one at a different vertex.
patterns = [p for k in range(1, cap // min(residual) + 1)
            for p in combinations_with_replacement(range(3), k)
            if sum(p) % 2 == 0 and 2 * max(p) <= sum(p)
            and sum(residual[i] for i in p) <= cap]
check("payments before diamond exclusion", patterns,
      [(0,), (1, 1), (2, 2), (2, 2, 2), (2, 2, 2, 2)])
check("payments after diamond exclusion", [p for p in patterns if max(p) < 2], [(0,), (1, 1)])
print("PASS: local residuals, pair cases, degree identity, parity and payment patterns")
