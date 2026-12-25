"""Independent rational check of Yang (2.8) and the two fixed-pair bounds.

The analytic proof supplies uniqueness of each root. No numerical special
functions, algebra packages, or floating-point comparisons are used.
"""
from fractions import Fraction as Q
from math import isqrt


def check(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


def sqrt_bounds(x):
    scale = 10**24
    k = isqrt(x.numerator * scale**2 // x.denominator)
    low, high = Q(k, scale), Q(k + 1, scale)
    check(0 <= low and low**2 <= x < high**2)
    return low, high


def asinh_bounds(u):
    # asinh(u) = 2 atanh(u/(sqrt(1+u^2)+1)).
    check(0 < u <= 1)
    a, b = sqrt_bounds(1 + u*u)
    w, z = u/(b+1), u/(a+1)
    check(0 < w <= z < 1)
    n = 16

    def partial(v):
        return 2*sum(v**(2*j+1)/(2*j+1) for j in range(n))

    lower = partial(w)
    upper = partial(z) + 2*z**(2*n+1)/((2*n+1)*(1-z*z))
    scale = 10**16
    return Q(lower*scale // 1, scale), Q(upper*scale // 1 + 1, scale)


def equation(m, y):
    # Yang (2.8), with p=(m+1)/m and x=y^m.
    x = y**m
    u = (1-x)/(1+x)
    a, b = asinh_bounds(u)
    c, d = sqrt_bounds(2/(1+x*x))
    factor = u*(1+y**(m+1))/(1+y)
    return c*factor-b, d*factor-a


def bound(m, left, right, lower, upper):
    # Root bracket for y, then a direct enclosure of U_p(64,1)^(m+1).
    l, h = Q(left, 10**7), Q(right, 10**7)
    check(0 < l < h < 1)
    check(equation(m, l)[0] > 0 and equation(m, h)[1] < 0)
    xl, xh = l**m, h**m
    amin = asinh_bounds((1-xh)/(1+xh))[0]
    amax = asinh_bounds((1-xl)/(1+xl))[1]
    nmin, nmax = (1-xh)/(2*amax), (1-xl)/(2*amin)
    # Rational bracket on v = 64^p, certified after taking m-th powers.
    vl, vh = {6: (Q(128), Q(128)), 5: (Q(147033389, 10**6), Q(147033390, 10**6))}[m]
    check(vl**m <= 64**(m+1) <= vh**m)
    low = nmin**(m+1)*((1+vl)/(1+h**(m+1)))**m
    high = nmax**(m+1)*((1+vh)/(1+l**(m+1)))**m
    check(0 < Q(lower)**(m+1) < low <= high < Q(upper)**(m+1))
    print(f"{lower} < U_{m+1}/{m}(64,1) < {upper}")


if __name__ == "__main__":
    check(Q(8, 9) + Q(8, 9)**3/6 > 1 and 2*8**6 < 9**6)
    check(Q(7, 6) < Q(6, 5))
    bound(6, 6255233, 6255234, "36.7197", "36.7198")
    bound(5, 6448017, 6448018, "36.8566", "36.8567")
    check(Q("36.7198") < Q("36.8566"))
    print("All strict rational inequalities verified.")
