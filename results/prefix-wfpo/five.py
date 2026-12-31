"""The 48 rational upper bounds in section 6 of FIVE.md.

Usage: python3 -IB five.py
Only the standard library is required. The inequalities are checked in
both ordinary and optimized Python, without floating point arithmetic.
"""

from fractions import Fraction as F
from functools import lru_cache


E = F(5, 8)
c = F(2, 5)
beta = 1 - c
b = c * beta
mesh = F(1, 32)
cells = 48


def require(ok, message):
    if not ok:
        raise ValueError(message)


def integrand(y):
    z = 1 / (1 + y)
    return E * (F(1001, 1000)*max(0, z-c) + max(0, z-c-b)**2 / (4*b))


def reserve(V):
    """Integral of the two numerators against a geometric majorant."""
    U = 1 - V
    require(0 < U <= 1, "reserve domain")
    result = F(0)
    for i in range(13):
        first = 2 * (U**(2*i+2)/(2*i+2) - 2*U**(2*i+3)/(2*i+3)
                     + U**(2*i+4)/(2*i+4))
        second = V * (U**(i+1)/((i+1)*(i+2)) - U**(2*i+2)/(i+1)
                      + U**(2*i+3)/(i+2))
        require(first >= 0 and second >= 0, "negative moment")
        moment = beta**(i+2) * (first+second)
        result += moment if i < 12 else moment / c
    return result


def exponential_test(v, r):
    # Horner evaluation of the polynomial of degree seven.
    value = F(1)
    for k in range(7, 0, -1):
        value = 1 + value * v / k
    return (1-v)*value >= 1-r


@lru_cache(maxsize=None)
def lower_m(r):
    """Locate adjacent grid points bracketing the polynomial cutoff."""
    require(0 <= r <= 1, "mass domain")
    lo, hi = 0, 1001
    while hi-lo > 1:
        mid = (lo+hi)//2
        if exponential_test(F(mid, 1000), r):
            lo = mid
        else:
            hi = mid
    v = F(lo, 1000)
    require(exponential_test(v, r), "lower grid point")
    require(hi == 1001 or not exponential_test(F(hi, 1000), r), "next grid point")
    return max(F(0), v-r)


def saving(j):
    """Chords and Jensen on [0,j/32]."""
    heights = [c * min(lower_m(E*(j-i)*mesh), lower_m(1-E*i*mesh))
               for i in range(j+1)]
    require(heights[0] == heights[-1] == 0, "endpoint values")
    total = F(0)
    for i, (left, right) in enumerate(zip(heights, heights[1:])):
        if left+right == 0:
            continue
        area = mesh * (left+right) / 2
        mean = mesh * (i + (left+2*right)/(3*(left+right)))
        require(i*mesh <= mean <= (i+1)*mesh, "centroid")
        total += area / (1 + mean)**2
    return total


def bounds():
    require(cells*mesh == 1/c-1, "mesh does not cover the cutoff")
    require(beta*E <= c and (1+c/E)*beta == F(123, 125), "parameter bounds")
    P = F(0)
    result = []
    for j in range(cells):
        P += mesh * (integrand(j*mesh) + integrand((j+1)*mesh)) / 2
        R = reserve(E*j*mesh)
        I = saving(j)
        require(all(isinstance(v, F) for v in (P, R, I)), "nonrational bound")
        result.append(c + R + P - I)
    return result


def verify(values, bound):
    require(len(values) == 48, "missing interval")
    require(all(isinstance(v, F) and 0 < v < bound for v in values), "interval fails")
    worst = max(values)
    require(values.index(worst) == 29 and values.count(worst) == 1, "worst interval")
    require(F(6224, 10000) < worst < F(6225, 10000), "reported enclosure")


def run():
    values = bounds()
    bound = F(623, 1000)
    verify(values, bound)
    require(bound + F(3, 20000) < E, "approximate-score budget")
    for broken, threshold, why in [
            (values[:-1], bound, "missing interval"),
            (values, F(6224, 10000), "interval fails"),
            (values[:29] + [bound] + values[30:], bound, "interval fails"),
            (list(reversed(values)), bound, "worst interval")]:
        try:
            verify(broken, threshold)
        except ValueError as error:
            require(str(error) == why, "wrong rejection")
        else:
            raise ValueError("negative control accepted")
    print("PASS 48 intervals, 1128 chord intervals, 4 negative controls")
    print("unique maximum at j=29, strictly between 6224/10000 and 6225/10000")
    print("floor of 10^12 times maximum", (10**12 * max(values)) // 1)


if __name__ == "__main__":
    run()
