"""Exact scalar bounds for the mean when three coupons are omitted."""
from fractions import Fraction as Q


def mean(x):
    y = (1-x)/4
    return 1 + x/(1-x) + (1-x)*(1/(1-y) + 3/(1-3*y) - 3/(1-2*y))


def slope(x):
    y = (1-x)/4
    return 1/(1-x)**2 - 1/(1-y)**2 - 3/(1-3*y)**2 + 3/(1-2*y)**2


def check():
    left, right = Q(48752131237, 10**11), Q(48752131238, 10**11)
    if not slope(left) < 0 < slope(right):
        raise ArithmeticError("stationary point")
    # A tangent at the left endpoint gives a lower bound throughout the bracket.
    if not (Q(296926816, 10**8) < mean(left) + slope(left)*(right-left)
            < mean(left) < Q(296926817, 10**8)):
        raise ArithmeticError("attained mean")
    u, c = Q(197, 100), Q(1259, 500)
    if not (mean(Q(0)) == Q(25, 3) and mean(Q(49, 100)) < u+1):
        raise ArithmeticError("comparison")
    if not (1+u**2 < 2*Q(7, 4)**2 and c**3 < 16
            and (1+c)**3 > (4-2/u)**2 * (1+u**2)):
        raise ArithmeticError("neighbor bound")
    print("Parameter, mean, and neighbor bound verified")


if __name__ == "__main__":
    check()
