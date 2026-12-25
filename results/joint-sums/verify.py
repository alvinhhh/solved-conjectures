"""Verify one lower-orthant failure with rational arithmetic only."""

from fractions import Fraction as Q


def check(test, label):
    if not test:
        raise ArithmeticError(label)


def cdf(x):
    check(x >= 0, "negative argument")
    return (x / (x + Q(1, 10000)) + x / (x + 1)) / 2


def enclose(a, n):
    # On each strip of X, the admissible upper bound for Y decreases.
    h = Q(1, 100) / (a * n)
    lower = upper = Q(0)
    for i in range(n):
        left, right = i * h, (i + 1) * h
        mass = cdf(right) - cdf(left)
        lower += mass * cdf((1 - a * right) / (1 - a))
        upper += mass * cdf((1 - a * left) / (1 - a))
    check(0 <= lower <= upper <= 1, "invalid probability interval")
    return lower, upper


def main():
    a, b = Q(1, 4), Q(1, 3)
    check(0 < a < b < 1 - b < 1 - a, "weight order")
    _, upper = enclose(a, 1)
    lower, _ = enclose(b, 1)
    check(upper == Q(169734629, 417071278), "upper rectangle")
    check(lower == Q(374995438191, 915325999364), "lower rectangle")
    gap = lower - upper
    check(gap == Q(518653867193801071, 190878092170685333596), "gap")
    check(gap > Q(27, 10000), "claimed bound")
    print("Certified lower bound", gap)
    lo_a, hi_a = enclose(a, 256)
    lo_b, hi_b = enclose(b, 256)
    check(hi_a < upper and lower < lo_b, "refinement")
    scale = 10**6
    lo, hi = (lo_b - hi_a) * scale, (hi_b - lo_a) * scale
    print("Gap in millionths, rounded outwards", lo // 1, -((-hi) // 1))


if __name__ == "__main__":
    main()
