#!/usr/bin/env python3
"""Exact standard-library checks for the exponential maximum counterexamples.

Run: python3 -B verify.py
No numerical exponentials, logarithms, root finding, or third-party packages.
The real-root existence and inequalities are proved in PROOF.md. Exact algebra
checks are separated from finite rational test data and an integer-rate witness.
"""

from fractions import Fraction as Q
from itertools import product


def check(condition, description):
    if not condition:
        raise ArithmeticError(description)


class Poly:
    """Sparse polynomials over Q in (b, c, m), only for identity certificates."""

    def __init__(self, terms=0):
        if isinstance(terms, Poly):
            self.terms = dict(terms.terms)
        elif isinstance(terms, dict):
            self.terms = {k: Q(v) for k, v in terms.items() if v}
        else:
            self.terms = {(0, 0, 0): Q(terms)} if terms else {}

    def __add__(self, other):
        terms = dict(self.terms)
        for k, v in Poly(other).terms.items():
            terms[k] = terms.get(k, Q(0)) + v
        return Poly(terms)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        return self + -Poly(other)

    def __rsub__(self, other):
        return Poly(other) + -self

    def __mul__(self, other):
        terms = {}
        for k1, v1 in self.terms.items():
            for k2, v2 in Poly(other).terms.items():
                k = tuple(x + y for x, y in zip(k1, k2))
                terms[k] = terms.get(k, Q(0)) + v1 * v2
        return Poly(terms)

    __rmul__ = __mul__

    def is_zero(self):
        return not self.terms


def polynomial_certificates(mutate=False):
    b = Poly({(1, 0, 0): 1})
    c = Poly({(0, 1, 0): 1})
    m = Poly({(0, 0, 1): 1})
    d = Q(2, 3) + c
    # m*d*(H_mu-H_lambda), directly after clearing denominators.
    direct = m*d*d - m*(Q(16, 9) + (b+1)*c) - c*c
    direct -= m*d*(1-Q(1, 2)*b) - Q(1, 2)*d
    expanded = m*(Q(1, 3)*b-Q(1, 2)*b*c-2+c*c-Q(2, 3)*c)
    expanded += Q(1, 2)*d-c*c
    if mutate:
        expanded += 1
    check((direct-expanded).is_zero(), '(direct-expanded).is_zero()')
    # A sum of positive/nonnegative terms giving the claimed strict bound.
    remainder = expanded - Q(1, 12)*m*(b-28)
    decomposition = Q(1, 4)*m*(b+1-2*b*c)
    decomposition += m*(c-Q(1, 2))*(c-Q(1, 6))
    decomposition += Q(1, 2)*d-c*c
    check((remainder-decomposition).is_zero(), '(remainder-decomposition).is_zero()')
    # Clearing 2*m*b+1 certifies c's upper-bound slack exactly.
    c_num, c_den = m*(b+1), 2*m*b+1
    check(((b+1)*c_den-2*b*c_num-(b+1)).is_zero(), '((b+1)*c_den-2*b*c_num-(b+1)).is_zero()')
    check((2*c_num-c_den-(2*m-1)).is_zero(), '(2*c_num-c_den-(2*m-1)).is_zero()')
    print('PASS: three-variable polynomial identity certificates')


def root_family_rational_checks():
    count = 0
    # b is formal root data in these checks; rational pairs are algebra tests,
    # not claims that 2**b=m*b+1 holds at these rational sample points.
    bs = (Q(28), Q(281, 10), Q(57, 2), Q(29), Q(100), Q(1001, 3))
    ms = (9586981, 9586982, 10**8, 10**12, 10**30)
    for b, mi in product(bs, ms):
        m = Q(mi)
        c = m*(b+1)/(2*m*b+1)
        d = Q(2, 3)+c
        h_lambda = 1-b/2-Q(1, 2)/m
        h_mu = d-(Q(16, 9)+(b+1)*c+c*c/m)/d
        gap = d*(h_mu-h_lambda)
        expansion = b/3-b*c/2-2+c*c-2*c/3+(d/2-c*c)/m
        check(gap == expansion, 'gap == expansion')
        check(Q(1, 2) <= c < (b+1)/(2*b) < Q(2, 3), 'Q(1, 2) <= c < (b+1)/(2*b) < Q(2, 3)')
        check((b+1)-2*b*c == (b+1)/(2*m*b+1) > 0, '(b+1)-2*b*c == (b+1)/(2*m*b+1) > 0')
        check(c*c-2*c/3+Q(1, 12) == (c-Q(1, 2))*(c-Q(1, 6)) >= 0, 'c*c-2*c/3+Q(1, 12) == (c-Q(1, 2))*(c-Q(1, 6)) >= 0')
        check(d/2-c*c > Q(5, 36), 'd/2-c*c > Q(5, 36)')
        check(gap > (b-28)/12 >= 0, 'gap > (b-28)/12 >= 0')
        count += 1
    print(f'PASS: {count} exact rational root-family algebra/bound checks')


def threshold_checks():
    threshold = (2**28-1+27)//28
    check(threshold == 9586981, 'threshold == 9586981')
    check(2**28 <= 28*threshold+1, '2**28 <= 28*threshold+1')
    check(2**28 > 28*(threshold-1)+1, '2**28 > 28*(threshold-1)+1')
    check(2**28-(28*threshold+1) == -13, '2**28-(28*threshold+1) == -13')
    # Upper-endpoint induction: 2**5 >= 5**2+1, and the induction step
    # reduces to k*(k-2)>=0 for all integer k>=5.
    check(2**5 >= 5**2+1, '2**5 >= 5**2+1')
    for k in (5, 6, 28, threshold, 10**30):
        check(2*(k*k+1)-((k+1)**2+1) == k*(k-2) >= 0, '2*(k*k+1)-((k+1)**2+1) == k*(k-2) >= 0')
    # Independent concrete bracket for the threshold dimension's real root.
    check(2**28 < threshold*28+1, '2**28 < threshold*28+1')
    check(2**29 > threshold*29+1, '2**29 > threshold*29+1')
    print(f'PASS: threshold m={threshold}, dimension n={threshold+1}; root in (28,29)')


def density_log_slope(a, b, m):
    """f'/f for rates (a,b,...,b) at log(2), via the product CDF derivative."""
    q, z = Q(1, 2**a), Q(1, 2**b)
    A = a*q*(1-z)+(1-q)*m*b*z
    A_prime = -a*a*q*(1-z)+a*b*q*z+m*b*(a*q*z-(1-q)*b*z)
    check(A > 0, 'A > 0')
    return (m-1)*b*z/(1-z)+A_prime/A


def reversed_hazard_log_slope(a, b, m):
    """Separate computation using H=r+r'/r and h'_a=-a*h_a-h_a**2."""
    slow, fast = Q(a, 2**a-1), Q(b, 2**b-1)
    r = slow+m*fast
    r_prime = -a*slow-slow*slow-m*(b*fast+fast*fast)
    return r+r_prime/r


def independent_integer_checks():
    count = 0
    for a, b, m in product((1, 2, 3), (4, 7, 28, 29), (1, 2, 100, 9586981)):
        check(density_log_slope(a,b,m) == reversed_hazard_log_slope(a,b,m), 'density_log_slope(a,b,m) == reversed_hazard_log_slope(a,b,m)')
        count += 1
    # This distinct, completely integer-rate witness does not use a root.
    b, m = 28, 9586981
    gap = density_log_slope(2,b+1,m)-density_log_slope(1,b,m)
    expected = Q(52099749201681956799576481762466,
                 9840639136723899683793611968721429)
    check(gap == expected > 0, 'gap == expected > 0')
    print(f'PASS: {count} independent exact product-density slope checks')
    print(f'PASS: integer-rate witness m={m}, b={b}, H_mu-H_lambda={gap}')
    print('Therefore (f_lambda/f_mu)\' at log(2) is strictly negative in this witness.')


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test-failure", action="store_true",
                        help="Alter an exact identity and require this run to fail.")
    args = parser.parse_args()
    polynomial_certificates(args.self_test_failure)
    root_family_rational_checks()
    threshold_checks()
    independent_integer_checks()
    print('All exact checks passed. Universal sign and root existence use the stated proofs.')
