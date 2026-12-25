"""Rational comparison using two bounds for the two-jump probabilities."""
from fractions import Fraction as F


def check(value, description):
    if not value:
        raise ArithmeticError(description)


def rectangles(s, n=16384, precision=10**12):
    """Enclose ∫₀¹ min(1,1/(s-1/u)) du, taking value 1 before the break."""
    def height(i):
        if (s - 1) * i <= n:
            return precision
        return i * precision // (s * i - n)

    # The true heights are nonincreasing. Round down at right endpoints
    # and up at left endpoints. The right limit is used at u = 0.
    right = sum(height(i) for i in range(1, n + 1))
    left = right + height(0) - height(n) + n
    return F(right, n * precision), F(left, n * precision)


def main():
    q = F(1, 10_000)
    p = 1 - q
    g = [p * q**k for k in range(3)]
    g2 = [sum(g[i] * g[k - i] for i in range(k + 1)) for k in range(3)]
    residual = 1 - sum(g2)
    check(g2 == [p**2, 2*p**2*q, 3*p**2*q**2], "two counts")
    check(residual == 4*q**3 - 3*q**4, "remaining mass")

    y = F(15**4, 31**3)
    check(1 - 1/y > F(41, 100), "logarithm lower bound")
    gap_log = p*q**2 * F(41, 51200) - residual
    check(gap_log > F(4, 10**12), "analytic gap")

    # Independent of the antiderivative and any logarithm evaluations.
    t16, _ = rectangles(16)
    _, t32 = rectangles(32)
    lower = g[1]/16 + g[2]*t16
    upper = g2[1]/32 + g2[2]*t32 + residual
    gap_grid = lower - upper
    check(gap_grid > F(4, 10**12), "rectangle gap")

    perturbation = F(1, 10**9)
    check(3*perturbation*q/p < min(gap_log, gap_grid), "support perturbation")
    print("Lower bound from the logarithm inequality", gap_log)
    print("Lower bound from 16384 rectangles per integral", gap_grid)
    print("Upper bound on the change after perturbation", 3*perturbation*q/p)


if __name__ == "__main__":
    main()
