"""Check finite quantile and density examples using only rational arithmetic."""
from fractions import Fraction as F
from itertools import accumulate


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def below(x, y):
    """Whether two sorted equal-weight lists are ordered by convex order."""
    require(len(x) == len(y), "different list lengths")
    require(x == sorted(x) and y == sorted(y), "unsorted list")
    return sum(x) == sum(y) and all(u >= v for u, v in zip(accumulate(x), accumulate(y)))


def finite(n, b, t):
    # t = 2^(1/(r-1)). Testing rational t permits either side of r=2.
    m = F(b + 1, 3)
    c = (1 if b == 0 else t) / (1 + t)
    require(0 < c < m, "wrong centre")
    require(c / (1 - c) == (1 / t if b == 0 else t), "wrong ratio")
    x = [-m]*3 + [F(0)]*(3*n-6) + [m]*3
    y = [-1, -b, 0] + [0]*(3*n-6) + [0, b, 1]
    z = [-c]*3 + [F(0)]*(3*n-6) + [c]*3
    require(below(x, y) and not below(y, x), "input comparison")
    require(below(z, x) and not below(x, z), "output comparison")
    require(sum(map(abs, x)) - sum(map(abs, z)) == 6*(m-c), "absolute test")


def centred_integral(a, b, m, power):
    # Integral of sign(m-x) |m-x|^(power-1) on an interval.
    return (abs(a-m)**power - abs(b-m)**power) / power


def two_intervals(t, gap):
    """Rational stand-ins for the fractional position of the gap."""
    end = 1 + gap
    m = F(1, 2) + (1-t)*gap
    right = end-m

    def dens(x):
        return int(0 <= x <= t or t+gap <= x <= end)

    knots = sorted({F(0), m, right, abs(t-m), abs(t+gap-m)})
    for a, b in zip(knots, knots[1:]):
        s = (a+b)/2
        h = dens(m-s) - dens(m+s)
        require(h*(s-min(m,right))*(1-2*t) >= 0, "distance ordering")
    for power in (2, 3, 4, 6, 9):
        value = centred_integral(0, t, m, power) + centred_integral(t+gap, end, m, power)
        if power == 2:
            require(value == 0, "mean")
        else:
            require(value*(1-2*t) > 0, "derivative sign")


def main():
    nc = 0
    for n in range(2, 21):
        for j in (1, 7, 99, 1000):
            finite(n, 0, 2 + F(1, j))
            finite(n, 1, 2 - F(1, j+1))
            nc += 2
    for x in (F(3, 2), F(1999, 1000), F(2), F(2001, 1000), F(4)):
        # D has left distances 4 and 1 and right distance 2.
        require(4 + x*x - 4*x == (x-2)**2, "simultaneous identity")
        require((4 + x*x - 4*x > 0) == (x != 2), "simultaneous sign")
    ni = 0
    for t in (F(1, 31), F(1, 3), F(499, 1000), F(501, 1000), F(2, 3), F(30, 31)):
        for gap in (1, 2, 3, 15, 100):
            two_intervals(t, gap)
            ni += 1
    print(nc, "strict finite reversals and", ni, "two-interval cases passed")


if __name__ == "__main__":
    main()
