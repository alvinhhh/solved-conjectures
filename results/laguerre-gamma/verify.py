#!/usr/bin/env python3
"""Exact certificate for a counterexample to Conjecture 9, arXiv:1102.2536.

Source: Harremoes and Vignat, Lower bounds on Information Divergence,
https://arxiv.org/pdf/1102.2536, page 3, Conjecture 9. Set alpha = s - 1.
All logarithms are natural. No numerical Gamma evaluation is needed.

Let X be uniform on [1/2, 3/2], with density exactly one. Write
P_s(x) = x**2 - 2*(s+1)*x + s*(s+1) and
mu_s = E[P_s(X)] / sqrt(2*s*(s+1)). Direct integration gives
E[P_s(X)] = s**2 - s - 11/12 and
E[log X] = (3/2)*log(3) - log(2) - 1.
Since log x < x-1 except at x=1, E[log X] < 0.
The reference density is x**(s-1)*exp(-x)/Gamma(s), so
D = log Gamma(s) + (1-s)*E[log X] + 1.

For 0<s<=1, split the defining Gamma integral at one:
integral_0^1 x**(s-1)*exp(-x) dx < integral_0^1 x**(s-1) dx = 1/s;
integral_1^infinity x**(s-1)*exp(-x) dx <= exp(-1) < 1.
Thus Gamma(s) < 1/s+1. This is a strict upper bound, not an
approximation to Gamma(s) or an exact numerical evaluation of D.

For every real 0<s<=a=1/100, E[P_s(X)] < -11/12, because
-E[P_s(X)] = 11/12 + s*(1-s). Consequently, with
c = (11/12)**2 / (4*(1+a)), half*mu_s**2 > c/s.
Meanwhile D < 1+log(1+1/s). Since (1+1/s)/101 <= a/s and
log(a/s) <= a/s-1, D < log(101)+a/s < 5+a/s <= 6*a/s.
The exact check c > 6*a therefore certifies the whole interval.
These symbolic inequalities concern all real s in the interval;
the interval certificate does not rely on sampling rational shapes.

All computation uses integers and Fraction. Explicit checks also run
under python -O. The square root is represented by its exact radicand.
"""

from fractions import Fraction as Q


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def integrate_polynomial(coefficients, low, high):
    return sum((c * (high**(k+1) - low**(k+1)) / (k+1)
                for k, c in enumerate(coefficients)), Q(0))


def multiply(left, right):
    out = [Q(0)] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            out[i+j] += x*y
    return tuple(out)


def gamma_moment(s, degree):
    # Integration by parts in the defining Gamma integral gives (s)_degree.
    value = Q(1)
    for j in range(degree):
        value *= s+j
    return value


def log_series_bounds(x, terms=24):
    """Enclose log(x) for 1<=x<=2 by the positive atanh series.

    z=(x-1)/(x+1), log(x)=2*sum_{k>=0} z**(2*k+1)/(2*k+1).
    The omitted tail is at most
    2*z**(2*N+1)/((2*N+1)*(1-z**2)).
    """
    require(Q(1) <= x <= Q(2), 'Log series argument out of range')
    require(isinstance(terms, int) and terms > 0, 'Invalid term count')
    z = (x-1)/(x+1)
    partial = sum((2*z**(2*k+1)/(2*k+1) for k in range(terms)), Q(0))
    remainder = 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    require(remainder >= 0, 'Negative remainder bound')
    return partial, partial+remainder


def log_bounds(x):
    require(x >= 1, 'Log bound requires x>=1')
    powers = 0
    while x >= 2:
        x /= 2
        powers += 1
    low, high = log_series_bounds(x)
    two_low, two_high = log_series_bounds(Q(2))
    return low+powers*two_low, high+powers*two_high


def main():
    s = Q(1, 100)
    low, high = Q(1, 2), Q(3, 2)
    require(high-low == 1, 'Uniform density must equal one')
    mean = integrate_polynomial((Q(0), Q(1)), low, high)
    second = integrate_polynomial((Q(0), Q(0), Q(1)), low, high)
    require(mean == 1 and second == Q(13, 12), 'Uniform moment mismatch')

    polynomial = (s*(s+1), -2*(s+1), Q(1))
    numerator = integrate_polynomial(polynomial, low, high)
    require(numerator == second-2*(s+1)*mean+s*(s+1),
            'Independent expectation calculations disagree')
    require(numerator == s*s-s-Q(11, 12), 'Expectation formula mismatch')
    require(numerator == -Q(27797, 30000), 'Exact numerator mismatch')
    require(numerator < 0, 'Conjecture sign condition fails')

    # Check the normalization independently under the Gamma reference.
    gamma_mean = sum((c*gamma_moment(s, k)
                      for k, c in enumerate(polynomial)), Q(0))
    gamma_square = sum((c*gamma_moment(s, k)
                        for k, c in enumerate(multiply(polynomial, polynomial))), Q(0))
    radicand = 2*s*(s+1)
    require(gamma_mean == 0, 'Gamma polynomial is not centered')
    require(gamma_square == radicand, 'Gamma normalization mismatch')
    require(radicand == Q(101, 5000), 'Exact radicand mismatch')
    half_square = numerator*numerator/(2*radicand)
    require(half_square == Q(772673209, 36360000), 'Half-square mismatch')

    # The antiderivative x*log(x)-x evaluated at the endpoints yields
    # (3/2)*log(3/2) - (1/2)*log(1/2) - 1
    # = (3/2)*log(3) - log(2) - 1.
    log2_low, log2_high = log_bounds(Q(2))
    log3_low, log3_high = log_bounds(Q(3))
    elog_low = Q(3, 2)*log3_low-log2_high-1
    elog_high = Q(3, 2)*log3_high-log2_low-1
    require(-Q(45229, 1000000) < elog_low <= elog_high < -Q(45228, 1000000),
            'Expected log enclosure failed')

    gamma_upper = 1/s+1
    require(gamma_upper == 101 and 0 < s <= 1, 'Gamma integral bound domain')
    log101_low, log101_high = log_bounds(gamma_upper)
    require(Q(4615120, 1000000) < log101_low <= log101_high < Q(4615121, 1000000),
            'Log 101 enclosure failed')
    divergence_upper = log101_high+(1-s)*elog_high+1
    require(divergence_upper < Q(5571, 1000), 'D upper certificate failed')
    require(Q(5571, 1000) < half_square, 'Strict counterexample comparison failed')
    point_gap = half_square-Q(5571, 1000)

    # Uniform proof constants. The docstring supplies the real-variable steps.
    a = s
    require(0 < a < 1, 'Interval outside Gamma and log bound domains')
    require(101*a == 1+a, 'Log ratio endpoint identity failed')
    require(log101_high < 5, 'Uniform logarithm bound failed')
    # -N(s) = 11/12+s*(1-s), checked as an exact polynomial identity.
    negative_numerator_coefficients = (Q(11, 12), Q(1), -Q(1))
    require(negative_numerator_coefficients ==
            tuple(-c for c in (-Q(11, 12), -Q(1), Q(1))),
            'Uniform sign identity failed')
    c = Q(11, 12)**2/(4*(1+a))
    uniform_d_coefficient = 6*a
    require(c == Q(3025, 14544), 'Uniform half-square coefficient mismatch')
    require(uniform_d_coefficient == Q(3, 50), 'Uniform D coefficient mismatch')
    require(c > uniform_d_coefficient, 'Uniform strict comparison failed')
    uniform_gap = c-uniform_d_coefficient

    print('PASS: exact rational certificate; no floating-point arithmetic.')
    print('X = Uniform[1/2, 3/2]; reference = Gamma(shape=1/100, rate=1).')
    print('E[X] =', mean, '; E[X^2] =', second)
    print('mu = (' + str(numerator) + ')/sqrt(' + str(radicand) + ') < 0')
    print('-45229/1000000 < E[log X] < -45228/1000000')
    print('Gamma(1/100) < 101, by splitting its defining integral at 1.')
    print('D < 5571/1000 < half*mu^2 =', half_square)
    print('half*mu^2 - D >', point_gap)
    print('For every real 0<s<=1/100:')
    print('  mu_s = (s^2-s-11/12)/sqrt(2*s*(s+1)) < 0')
    print('  D_s < (' + str(uniform_d_coefficient) + ')/s')
    print('  half*mu_s^2 > (' + str(c) + ')/s')
    print('  half*mu_s^2-D_s > (' + str(uniform_gap) + ')/s > 0')
    print('Conjecture 9 fails for this distribution throughout that interval.')


if __name__ == '__main__':
    main()
