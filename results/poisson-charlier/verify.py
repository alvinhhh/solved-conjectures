#!/usr/bin/env python3
"""Exact checks for counterexamples to the normalized Charlier KL inequality."""

from fractions import Fraction as Q
from math import comb, factorial


def require(condition, message):
    if not condition:
        raise ValueError(message)


def falling(x, j):
    return factorial(x) // factorial(x - j) if j <= x else 0


def charlier(x, k, m):
    return sum(Q(comb(k, j)) * (-m) ** (k - j) * falling(x, j)
               for j in range(k + 1))


def log_unit_bounds(x, terms=40):
    """For 1 <= x <= 2, bound log(x) by the atanh power series."""
    require(1 <= x <= 2, "log range reduction failed")
    t = (x - 1) / (x + 1)
    lower = 2 * sum((t ** (2 * j + 1)) / (2 * j + 1)
                    for j in range(terms))
    tail = 2 * t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    return lower, lower + tail


def log_bounds(x):
    """Rational bounds for log of a positive rational; no float arithmetic."""
    require(x > 0, "nonpositive log argument")
    power = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / (Q(2) ** power)
    if y < 1:
        power -= 1
        y *= 2
    if y >= 2:
        power += 1
        y /= 2
    lo, hi = log_unit_bounds(y)
    lo2, hi2 = log_unit_bounds(Q(2))
    if power >= 0:
        return lo + power * lo2, hi + power * hi2
    return lo + power * hi2, hi + power * lo2


def decimal_interval(lo, hi, places=32):
    scale = 10 ** places
    lower = lo.numerator * scale // lo.denominator
    upper = -((-hi.numerator * scale) // hi.denominator)

    def show(n):
        sign = "-" if n < 0 else ""
        n = abs(n)
        return f"{sign}{n // scale}.{n % scale:0{places}d}"

    return f"[{show(lower)}, {show(upper)}]"


def matched_distribution(k, m):
    top = k - 1
    q = {top: 2 * m ** (k - 3) / factorial(top)}
    for j in range(k - 4, -1, -1):
        q[j] = (m ** j - sum(p * falling(x, j) for x, p in q.items())) / factorial(j)
    return dict(sorted(q.items()))


def check(name, k, m, q, matched, expected_h=None):
    require(m > 0 and k >= 1, "invalid parameters")
    require(all(isinstance(x, int) and x >= 0 and p > 0 for x, p in q.items()),
            "invalid support or probability")
    require(sum(q.values()) == 1, "probabilities do not sum to one")
    for j in range(matched + 1):
        require(sum(p * falling(x, j) for x, p in q.items()) == m ** j,
                f"factorial moment {j} does not match")

    # Independently check the factorial-basis coefficients by recurrence.
    coefficients = [Q(1)]
    previous = []
    for r in range(k):
        following = [Q(0)] * (r + 2)
        for j, value in enumerate(coefficients):
            following[j] += (j - m - r) * value
            following[j + 1] += value
        for j, value in enumerate(previous):
            following[j] -= m * r * value
        previous, coefficients = coefficients, following
    require(coefficients == [Q(comb(k, j)) * (-m) ** (k - j)
                             for j in range(k + 1)], "coefficient mismatch")
    h = sum(p * charlier(x, k, m) for x, p in q.items())
    if expected_h is not None:
        require(h == expected_h, "unexpected Charlier expectation")
    require(h < 0, "normalized Charlier expectation is not negative")
    rhs = h * h / (2 * factorial(k) * m ** k)

    # q(x)/Pois_m(x) = exp(m) q(x) x! / m^x.
    dlo = dhi = m
    for x, p in q.items():
        lo, hi = log_bounds(p * factorial(x) / m ** x)
        dlo += p * lo
        dhi += p * hi
    require(0 <= dlo <= dhi < rhs, "strict KL counterexample not certified")
    print(f"{name}: PASS")
    print(f"  k={k}; m={m}; support={list(q)}; mass=1; matched j=0..{matched}")
    print(f"  E[unnormalized C_k]={h}; normalization squared={factorial(k) * m ** k}")
    print(f"  KL in {decimal_interval(dlo, dhi)}")
    print(f"  (E[normalized C_k])^2/2 in {decimal_interval(rhs, rhs)}; KL < RHS")


def main():
    check("point mass", 3, Q(4), {0: Q(1)}, 0, Q(-64))
    check("mean and variance matched", 3, Q(96), {0: Q(1, 97), 97: Q(96, 97)},
          2, Q(-9216))
    for k in range(4, 11):
        m = Q(1, 1000)
        check(f"moment matched k={k}", k, m, matched_distribution(k, m), k - 3)
    print("All 9 exact rational checks passed.")


if __name__ == "__main__":
    main()
