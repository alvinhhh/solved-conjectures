#!/usr/bin/env python3
"""Finite rational certificates for fixed-mean binomial KL convexity.

For X ~ Bin(N, m/N), direct cancellation in the finite KL sum gives

 F_m(N) = m + sum_{j=1}^N Pr[X >= N-j+1] log(j)
              + (N-m) log(N-m) - N log(N).

The convention 0 log(0) = 0 includes m=N. The constant m cancels
analytically in F_m(n)-2F_m(n+1)+F_m(n+2). All probabilities,
coefficients, and logarithm bounds below are exact fractions.

This verifies the displayed finite sample, not the universal theorem.
"""

from fractions import Fraction as Q
from functools import lru_cache
from time import perf_counter


TERMS = 48


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def atanh_log_bounds(x):
    """Enclose log(x), for 1 <= x <= 2, by its positive atanh series.

    With z=(x-1)/(x+1), the omitted tail after TERMS terms is at most
    2*z**(2*TERMS+1)/((2*TERMS+1)*(1-z*z)). This follows by replacing
    every remaining odd denominator by 2*TERMS+1 and summing a geometric
    series. Here 0 <= z <= 1/3.
    """
    require(1 <= x <= 2, "logarithm range reduction failed")
    z = (x - 1) / (x + 1)
    z2 = z * z
    power = z
    total = Q(0)
    for j in range(TERMS):
        total += power / (2 * j + 1)
        power *= z2
    lower = 2 * total
    remainder = 2 * power / ((2 * TERMS + 1) * (1 - z2))
    return lower, lower + remainder


LOG2 = atanh_log_bounds(Q(2))


@lru_cache(maxsize=None)
def integer_log_bounds(a):
    require(isinstance(a, int) and a >= 1, "invalid integer logarithm")
    k = a.bit_length() - 1
    lo, hi = atanh_log_bounds(Q(a, 1 << k))
    return lo + k * LOG2[0], hi + k * LOG2[1]


def add_log(coefficients, argument, coefficient):
    """Expand log(a/b) as log(a)-log(b), combining coefficients exactly."""
    if not coefficient:
        return
    argument = Q(argument)
    require(argument > 0, "nonpositive logarithm argument")
    for a, c in ((argument.numerator, coefficient),
                 (argument.denominator, -coefficient)):
        if a != 1:
            coefficients[a] = coefficients.get(a, Q(0)) + c


def masses(N, m):
    require(N >= 1 and 0 < m <= N, "inadmissible binomial parameters")
    if m == N:
        result = [Q(0)] * N + [Q(1)]
    else:
        p = (1 - m / N) ** N
        result = [p]
        for k in range(N):
            p *= Q(N - k, k + 1) * m / (N - m)
            result.append(p)
    require(sum(result) == 1, "binomial masses do not sum to one")
    require(sum(k * p for k, p in enumerate(result)) == m,
            "binomial mean check failed")
    return result


def second_difference_bounds(n, m):
    coefficients = {}
    for N, sign in ((n, 1), (n + 1, -2), (n + 2, 1)):
        probabilities = masses(N, m)
        tail = Q(0)
        for j in range(1, N + 1):
            tail += probabilities[N - j + 1]
            add_log(coefficients, j, sign * tail)
        if m < N:
            add_log(coefficients, N - m, sign * (N - m))
        add_log(coefficients, N, -sign * N)

    lower = upper = Q(0)
    for a, coefficient in coefficients.items():
        if not coefficient:
            continue
        lo, hi = integer_log_bounds(a)
        if coefficient < 0:
            lo, hi = hi, lo
        lower += coefficient * lo
        upper += coefficient * hi
    require(lower <= upper, "invalid interval ordering")
    return lower, upper


def main():
    started = perf_counter()
    count = endpoints = 0
    smallest = None
    smallest_case = None
    ns = list(range(1, 25)) + [32, 48, 64]
    for n in ns:
        means = {Q(1, 4096), Q(1, 16), Q(1, 4), Q(1, 2), Q(1),
                 Q(n, 4), Q(n, 2), Q(3 * n, 4),
                 Q(n) - Q(1, 16), Q(n) - Q(1, 2), Q(n)}
        for m in sorted(means):
            require(0 < m <= n, "sample outside parameter domain")
            lo, hi = second_difference_bounds(n, m)
            require(lo > 0,
                    f"strict positivity not certified at n={n}, m={m}")
            count += 1
            endpoints += (m == n)
            if smallest is None or lo < smallest:
                smallest, smallest_case = lo, (n, m)

    exponent = 0
    while smallest <= Q(1, 10 ** exponent):
        exponent += 1
    print(f"PASS: {count} strictly positive second differences certified")
    print(f"n = 1,...,24,32,48,64; {endpoints} endpoint cases m=n")
    print("Means include 1/4096, 1/16, 1/4, 1/2, 1, n/4, n/2, "
          "3n/4, n-1/16, n-1/2, n (duplicates removed).")
    print(f"Every exact lower bound exceeds 10^(-{exponent}); "
          f"smallest at n={smallest_case[0]}, m={smallest_case[1]}.")
    print(f"Exact finite masses; {TERMS}-term rational logarithm bounds; "
          "the +m term cancels before interval evaluation.")
    print(f"Elapsed: {perf_counter() - started:.3f} s")


if __name__ == "__main__":
    main()
