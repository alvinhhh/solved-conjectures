"""Bound the density log-derivative gap for 1,166,905 exponential lifetimes."""
from fractions import Fraction as Q


def exponential(x, n=160):
    """Sum through degree n, then majorize the remaining terms geometrically."""
    if x < 0 or x >= n + 2:
        raise ValueError("argument outside series enclosure")
    term = total = Q(1)
    for k in range(1, n + 1):
        term *= x / k
        total += term
    return total, total + term * x / (n + 1) / (1 - x / (n + 2))


def scores(shift):
    t = Q(1, 10**8)
    a = A = b = B = Q(0)
    for rate, count in ((1 + shift, 1), (1768650000 + shift, 1166904)):
        l, u = exponential(rate * t)
        if not 1 < l <= u:
            raise ArithmeticError("exponential lower bound must exceed one")
        a += count * rate / (u - 1)
        A += count * rate / (l - 1)
        b += count * rate**2 * l / (u - 1)**2
        B += count * rate**2 * u / (l - 1)**2
    if not (0 < a <= A and 0 < b <= B):
        raise ArithmeticError("invalid bounds on reverse hazard or its derivative")
    return a - B/a, A - b/A


if __name__ == "__main__":
    l, u = scores(0)
    L, U = scores(1)
    low, high = (l - U)*10**18, (u - L)*10**18
    if not -8493115820 < low <= high < -8493115819:
        raise ArithmeticError("uncertified density score gap")
    print("n = 1166905, t = 1/10^8, -8493115820 < 10^18 gap < -8493115819")
