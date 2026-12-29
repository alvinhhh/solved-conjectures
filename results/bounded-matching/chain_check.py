"""Verify a rational bracket for the two-choice fractional matching constant."""

from fractions import Fraction as Q


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def verify(seed, steps, left, right):
    """Inputs are rational strings, except steps. Raise on any failed inequality."""
    d, left, right = map(Q, (seed, left, right))
    require(Q(1, 2) < left < right < Q(3, 4), "endpoints out of order or range")
    require(right - left <= Q(1, 10**10), "interval too wide")
    a, b = 1 / (2 * (1 - left)), 1 / (2 * (1 - right))
    require(0 < d < a - 1, "seed outside domain")

    # Invariant on [1,2]: lo <= f(x), and f(t) <= hi + m*(t-x).
    x, lo, hi, m = 1 + d, d / (1 + d), d, Q(1)
    for _ in range(steps):
        require(0 < lo <= hi <= Q(1, 2) and m > 0, "invalid contact")
        y = x + hi / m  # x maximizes (y-t)*(hi+m*(t-x)).
        require(x < y < a, "contact outside domain")
        p = y - hi * (y - x)
        r = 1 - hi
        e = p - (y - 1) * r
        require(p > 0 and e > 0, "invalid denominator or slope")
        # Check the affine remainder at its minimum, t=2.
        require(4 * r * e >= m * ((y - 1) * p + e * (2 - y)), "support fails")
        lo = (y - 1) / (y - lo * (y - x))
        x, hi, m = y, (y - 1) / p, e / p**2

    # B + L(B) = 2. Bound L(a) by a parabola and L(b) by one witness.
    require(0 < lo <= hi <= Q(1, 2) and m > 0, "invalid last contact")
    require(a + (hi + m * (a - x))**2 / (4 * m) < 2, "left endpoint fails")
    require(b + lo * (b - x) > 2, "right endpoint fails")


if __name__ == "__main__":
    left = "0.7317218307029173656721"
    right = "0.7317218307029173656722"
    verify("0.00502622710392026", 6, left, right)
    print(f"{left} < lambda < {right}")
