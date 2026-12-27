"""Check adjacent Pearson correlations by exact beta moments. Python 3.9+."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial
import json


def require(ok, case):
    if not ok:
        raise ArithmeticError(case)


@lru_cache(None)
def moment(i, n, r):
    return F(factorial(i - 1 + r) * factorial(n),
             factorial(i - 1) * factorial(n + r))


def antisymmetric(r):
    """Coefficients of x^r-(1-x)^r."""
    return {j: int(j == r) - (-1)**j * comb(r, j) for j in range(r+1)}


def plus(p, q, c=1):
    return {i: p.get(i, 0) + c*q.get(i, 0) for i in set(p) | set(q)}


def profile(n, poly, lag=1):
    terms = sorted((r, a) for r, a in poly.items() if a and r)
    # Constant terms translate all variables equally and may be dropped.
    def mean(i):
        return sum(a*moment(i, n, r) for r, a in terms)

    def covariance(i, j):
        products = (a*b*moment(i, n, r)/moment(j, n, r)*moment(j, n, r+s)
                    for r, a in terms for s, b in terms)
        return sum(products) - mean(i)*mean(j)

    var = {i: covariance(i, i) for i in range(1, n+1)}
    require(min(var.values()) > 0, (n, lag, "variance"))
    result = []
    for i in range(1, n-lag+1):
        j = i + lag
        c = covariance(i, j)
        require(0 < c and c*c < var[i]*var[j], (n, lag, i, "covariance"))
        result.append(c*c/(var[i]*var[j]))
    return result


def peaks(x):
    return [i+1 for i in range(1, len(x)-1) if x[i-1] < x[i] > x[i+1]]


def shape(x):
    return "".join("<" if a < b else ">" if a > b else "="
                   for a, b in zip(x, x[1:]))


def check():
    cases = [
        (3, "square", {2: 1}, [F(37, 117), F(12, 37)], "<"),
        (4, "power11", {11: 1}, [F(115, 752), F(16, 65), F(1, 4)], "<<"),
        (5, "square", {2: 1}, [F(17, 45), F(33, 68), F(27, 55), F(32, 81)], "<<>"),
        (4, "symmetric cubic", {0: -22, 1: 128, 2: -252, 3: 168},
         [F(165, 533), F(43681, 152100), F(165, 533)], "><"),
        (5, "symmetric ninth", antisymmetric(9), None, ">=<"),
        (3, "bounded square", {1: 1, 2: 1}, None, "<"),
        (4, "bounded power", {1: 1, 12: 250}, None, "<<"),
    ]
    output = []
    for n, label, poly, expected, slopes in cases:
        x = profile(n, poly)
        require(shape(x) == slopes and (expected is None or x == expected), (n, label))
        if "symmetric" in label:
            require(x == x[::-1], (n, label, "reflection"))
        output.append([n, label, [str(a) for a in x]])
    x = profile(10, plus(antisymmetric(1), antisymmetric(64), 400))
    floor5 = [18531, 20609, 20222, 18993, 21283]
    require(x == x[::-1] and peaks(x) == [2, 5, 8], "three peaks")
    require(all(k < 100000*v < k+1 for k, v in zip(floor5, x)), "enclosure")
    n10_peaks = peaks(x)
    count = 0
    for n in range(2, 14):
        for lag in range(1, n):
            for a in (1, 2, 3, 4, 6, 11, 20, 50, 200):
                x = profile(n, {a: 1}, lag)
                g = {j: moment(j, n, 2*a)/moment(j, n, a)**2-1 for j in range(1, n+1)}
                require(x == [g[j+lag]/g[j] for j in range(1, n-lag+1)], (n, lag, a))
                signs = shape(x).lstrip("<").rstrip(">")
                require(signs in ("", "="), (n, lag, a, signs))
                count += 1
    return {"cases": output, "n10_first_five_lower_numerators": floor5,
            "n10_denominator": 100000, "n10_peaks": n10_peaks,
            "power_profiles": count, "status": "PASS"}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
