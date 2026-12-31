#!/usr/bin/env python3
"""Exact finite checks; these do not establish the continuous Gaussian claims.

Only standard-library integer/rational arithmetic is used. Exponential bounds
come from the positive Taylor series with a geometric majorant for its tail.
The symbolic coefficient checks cover exactly n=3,...,50.
"""

from fractions import Fraction as Q
from math import comb, factorial


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def exp_bounds(x, degree=100):
    """Return rational lower/upper bounds for exp(x), for rational x >= 0.

    After degree m, the first omitted term is x**(m+1)/(m+1)!.
    Each later term is at most x/(m+2) times its predecessor.
    """
    x = Q(x)
    check(x >= 0 and x < degree + 2, "Taylor majorant domain")
    term = total = Q(1)
    for j in range(1, degree + 1):
        term *= x / j
        total += term
    tail = term * x / (degree + 1) / (1 - x / (degree + 2))
    return total, total + tail


def g_coefficients(n, k):
    """Represent g_k as (coefficient of exp(t), polynomial coefficients).

    The polynomial array is indexed by the power of t. Its construction is
    directly from the definition, including the empty sum when k=1.
    """
    check(1 <= k <= n - 1, "g index")
    exponential = Q(comb(n - 1, k - 1))
    polynomial = [Q(0)] * k
    polynomial[k - 1] += Q(comb(n - 1, k), factorial(k - 1))
    for j in range(k - 1):
        polynomial[j] -= exponential / factorial(j)
    return exponential, polynomial


def check_coefficients():
    for n in range(3, 51):
        ae, ap = g_coefficients(n, n - 2)
        be, bp = g_coefficients(n, n - 1)
        factor = Q(n - 2, 2)
        check(ae - factor * be == 0, f"n={n}: exponential cancels")
        actual = [Q(0)] * (n - 1)
        for j, coefficient in enumerate(ap):
            actual[j] += coefficient
        for j, coefficient in enumerate(bp):
            actual[j] -= factor * coefficient
        expected = [Q(0)] * (n - 1)
        expected[n - 3] = Q(n * (n - 1), 2 * factorial(n - 3))
        expected[n - 2] = -Q(1, 2 * factorial(n - 3))
        check(actual == expected, f"n={n}: polynomial identity")
    check(g_coefficients(3, 1) == (Q(1), [Q(2)]), "n=3 g1")
    check(g_coefficients(3, 2) == (Q(2), [Q(-2), Q(1)]), "n=3 g2")
    print("PASS: exact coefficient identity for every n=3..50 (48 cases)")


def ratio_bounds(t):
    lo, hi = exp_bounds(t)
    # Both numerator and denominator are positive. Independent interval
    # division is conservative and does not require a monotonicity claim.
    check(2 * lo + t - 2 > 0, "positive ratio denominator")
    return (lo + 2) / (2 * hi + t - 2), (hi + 2) / (2 * lo + t - 2)


def check_boundary_ratios():
    l8, u8 = ratio_bounds(8)
    l9, u9 = ratio_bounds(9)
    check(Q(4998, 10000) < l8 <= u8 < Q(4999, 10000), "ratio at 8")
    check(Q(4999, 10000) < l9 <= u9 < Q(1, 2), "ratio at 9")
    check(l9 - u8 > Q(1, 100000), "boundary gap > 10^-5")
    check(l9 - u8 > Q(7, 100000), "boundary gap > 7*10^-5")
    check(u9 - l8 < Q(8, 100000), "boundary gap < 8*10^-5")
    print("PASS: g1/g2 at 8 is in (0.4998, 0.4999)")
    print("PASS: g1/g2 at 9 is in (0.4999, 0.5)")
    print("PASS: ratio(9)-ratio(8) is in (7*10^-5, 8*10^-5)")


def check_explicit_constants():
    """Check scalar bounds in EXPLICIT.md, conditional on its analytic setup.

    This does not verify the density/edge/face integral representation,
    differentiation, tail envelope derivation, or quantile continuation.
    """
    a, eps, eta = 10**5, Q(1, 10**7), Q(1, 10**12)
    deltas = [Q(j, 10**32) for j in (1, 2)]
    rhos = [(delta - 1) / 2 for delta in deltas]
    ds = [1 - rho for rho in rhos]
    bs = [3 / (3 - delta) for delta in deltas]
    cs = [1 / (6 * a**2 * delta) for delta in deltas]
    check(min(ds) > 1, "d > 1")
    check(max(bs) - 1 < Q(1, 10**31), "b-1 < 10^-31")
    check(10**20 < min(cs) <= max(cs) < 10**22, "10^20 < c < 10^22")

    # |s-T| <= 2 eps, with T in {8,9}; |log(s/T)| is bounded
    # by |s-T|/min(s,T), from the integral of 1/u.
    smin, smax = 8 - 2 * eps, 9 + 2 * eps
    log_error = 2 * eps + (max(bs) - 1) * smax
    log_error += smax**2 / (2 * a**2 * min(ds)) + 2 * eps / smin
    check(7 < smin and smax < 10, "strip s bounds")
    check(log_error < 5 * eps, "strip log-error constant")

    # On 0 <= v <= eta the positive s^2 term can be dropped for
    # a lower bound on log(g), giving g > exp(-8).
    check(max(cs) * eta**2 + max(bs) * (9 + eps + eta) / 3 < 8,
          "central exponent > -8")

    # For u=|v| >= eps, (10^20-5)u^2-u-400 is positive:
    # its value and derivative are positive at eps, and it is convex.
    q = Q(10**20 - 5)
    check(q * eps**2 - eps - 400 > 0 and 2 * q * eps - 1 > 0,
          "conditional tail exponent <= -100-|v|")
    elo, ehi = exp_bounds(1)
    check(Q(5, 2) < elo and ehi < 3, "5/2 < e < 3")
    check(Q(5, 2)**92 > 2 * 10**22,
          "2 exp(-100) < 10^-10 * 10^-12 exp(-8)")

    _, strip_hi = exp_bounds(5 * eps)
    full_lo, _ = exp_bounds(10 * eps)
    check(strip_hi + Q(1, 10**10) < full_lo, "absorb relative integral tail")
    _, ratio_error_hi = exp_bounds(20 * eps)
    check((ratio_error_hi - 1) / 2 < 2 * Q(1, 10**6),
          "ratio perturbation < 2*10^-6 when L_T < 1/2")

    # The displayed gap comparison reduces to
    # (44e-78)E^2-(24e+80)E-84 > 0. Bound e in (5/2,3)
    # and E=e^8 > (5/2)^8; the lower quadratic is increasing there.
    emin = Q(5, 2)**8
    check(32 * emin**2 - 152 * emin - 84 > 0 and 64 * emin - 152 > 0,
          "displayed gap > 1/(13E)")
    check(13 * 3**8 < 10**5, "1/(13E) > 10^-5")
    check(3 * a**2 * (rhos[1] - rhos[0]) < eps,
          "conditional quantile drift stays below strip width")
    print("PASS: supplemental exact scalar constants from EXPLICIT.md")


def main():
    check_coefficients()
    check_boundary_ratios()
    check_explicit_constants()
    print("SCOPE: finite identities and scalar bounds only; continuous claims are not certified.")


if __name__ == "__main__":
    main()
