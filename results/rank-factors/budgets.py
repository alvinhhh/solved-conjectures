"""Exact finite arithmetic for the two rank bounds. Run with python3 -IB budgets.py."""
from fractions import Fraction as F
from math import floor, ceil


def check(condition, message):
    if not condition:
        raise ValueError(message)


d = F(19, 12)
exceptions = {5: 1, 8: 3, 10: 3, 13: 5, 15: 5, 17: 7}
small = [t for t in range(1, 32) if 2 * floor(t / d) > t]
check(small == [5, *range(7, 32)], 'failed small == [5, *range(7, 32)]')
for t in small:
    s = t / d
    S = floor(s)
    R = S if t in exceptions else 7 * t // 12
    gap = R + S - t
    check(1 <= R <= S < t and 3 * S <= 2 * t and 2 * S - R <= t, 'failed 1 <= R <= S < t and 3 * S <= 2 * t and 2 * S - R <= t')
    check(gap >= max(1, 2 * (ceil(s) - R) - 1), 'failed gap >= max(1, 2 * (ceil(s) - R) - 1)')
    check(S - R == (0 if t <= 15 or t == 17 else 2 if t in (27, 29) else 1), 'failed S - R == (0 if t <= 15 or t == 17 else 2 if t in (27, 29) else 1)')
    if t in exceptions:
        check(2 * floor(2 * s - t) - 1 == exceptions[t] <= t - R, 'failed 2 * floor(2 * s - t) - 1 == exceptions[t] <= t - R')
    else:
        check(2 * s - t <= (t - R) / d, 'failed 2 * s - t <= (t - R) / d')
# For t >= 32 the lower bound for 3R - t - s - 1 increases.
slope = F(7, 4) - 1 - 1 / d
check(slope > 0 and 32 * slope - F(11, 4) - 1 >= 0, 'failed slope > 0 and 32 * slope - F(11, 4) - 1 >= 0')
check(0 < d - 1 < 1 / d < F(2, 3), 'failed 0 < d - 1 < 1 / d < F(2, 3)')
print("JR passed: 26 finite budgets, six exceptions, large-budget slope")

def cubic(x):
    return x * (x - 1) ** 2 - 1

lo, hi = F(17548776662, 10**10), F(17548776663, 10**10)
check(F(7, 4) < lo < hi < 2 and cubic(lo) < 0 < cubic(hi), 'failed F(7, 4) < lo < hi < 2 and cubic(lo) < 0 < cubic(hi)')
check(1 / lo + 1 / (1 + lo) < 1, 'failed 1 / lo + 1 / (1 + lo) < 1')
print("PJR+ passed: 2.7548776662 < 1+d < 2.7548776663, terminal sizes fit")
