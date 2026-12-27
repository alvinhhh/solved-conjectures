#!/usr/bin/env python3
"""Small exact check of the integer statements in sections 1 and 2.

Only the Python standard library is used. No floating-point arithmetic or external files are needed.
Run with both python3 -IB verify.py and python3 -IBO verify.py.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, isqrt


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def choose(a, b):
    return comb(a, b) if 0 <= b <= a else 0


def probability_ie(m, k, n):
    denominator = comb(m, k) ** n
    numerator = sum((-1) ** i * comb(k, i) * choose(m - i, k) ** n
                    for i in range(k + 1))
    return Q(numerator, denominator)


def probability_union_sequence(m, k, max_n):
    """Count ordered subset sequences by union size, independent of IE.

    From a union of size s, adding d fresh positions has
    C(m-s,d) C(s,k-d) choices. Query acceptance adds C(s,k) choices.
    """
    c = comb(m, k)
    counts = [0] * (m + 1)
    counts[0] = 1
    for n in range(1, max_n + 1):
        following = [0] * (m + 1)
        for s, count in enumerate(counts):
            if count:
                for d in range(min(k, m - s) + 1):
                    following[s + d] += (count * choose(m - s, d)
                                         * choose(s, k - d))
        counts = following
        require(sum(counts) == c ** n, 'union sequence normalization')
        query_count = sum(count * choose(s, k)
                          for s, count in enumerate(counts))
        yield n, Q(query_count, c ** (n + 1))


def series_log(y, terms=24):
    """Rational ln enclosure for 1 <= y <= 2 via 2 atanh(z).

    All omitted terms are positive. The geometric majorant for their
    denominators gives remainder <= 2 z^(2N+1)/((2N+1)(1-z^2)).
    """
    require(1 <= y <= 2, 'log range reduction')
    z = (y - 1) / (y + 1)
    lower = 2 * sum((z ** (2 * j + 1) / (2 * j + 1)
                     for j in range(terms)), Q(0))
    remainder = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return lower, lower + remainder


@lru_cache(maxsize=None)
def log_bounds(x):
    x = Q(x)
    require(x > 0, 'positive logarithm input')
    y, exponent = x, 0
    while y < 1:
        y *= 2
        exponent -= 1
    while y >= 2:
        y /= 2
        exponent += 1
    lo, hi = series_log(y)
    two_lo, two_hi = series_log(Q(2))
    if exponent >= 0:
        return lo + exponent * two_lo, hi + exponent * two_hi
    return lo + exponent * two_hi, hi + exponent * two_lo


def linear_bounds(terms):
    lo, hi = Q(0), Q(0)
    for coefficient, argument in terms:
        a, b = log_bounds(Q(argument))
        if coefficient >= 0:
            lo += coefficient * a
            hi += coefficient * b
        else:
            lo += coefficient * b
            hi += coefficient * a
    return lo, hi


def decimal_outward(interval, digits=12):
    scale = 10 ** digits
    lo, hi = interval
    lower = (lo * scale).__floor__()
    upper = (hi * scale).__ceil__()

    def format_integer(v):
        sign = '-' if v < 0 else ''
        v = abs(v)
        return f'{sign}{v // scale}.{v % scale:0{digits}d}'

    return f'[{format_integer(lower)}, {format_integer(upper)}]'


def exact_decimal_floor(x, scale):
    return (x * scale).__floor__()


def check_peak_reversal():
    expected = {
        1: [83333, 25511, 12126, 7464, 5463, 4525, 4109, 3999],
        2: [15151, 5774, 4061, 4007, 4788, 6380, 9015, 13085],
    }
    peaks = {}
    for k in (1, 2):
        values = []
        for n, independent_probability in probability_union_sequence(12, k, 8):
            probability = probability_ie(12, k, n)
            require(probability == independent_probability, f'12-box model {k=} {n=}')
            values.append(probability ** n)
        row = [exact_decimal_floor(x, 10 ** 6) for x in values]
        require(row == expected[k], f'12-box table row {k}')
        peak_n = min(range(1, 9), key=lambda n: values[n - 1])
        require(peak_n == {1: 8, 2: 4}[k], f'peak location {k}')
        require(sum(x == values[peak_n - 1] for x in values) == 1,
                f'finite peak uniqueness {k}')
        peaks[k] = values[peak_n - 1]
        print(f'm=12 k={k}: floor(10^6 p^n) = {row}; unique finite peak n={peak_n}')

    # Analytic tail hypotheses; monotonicity arguments are given in the report.
    require(Q(11, 12) ** 8 < Q(1, 2), 'k=1 continuous peak lies before 8')
    require(Q(11, 12) ** 7 > Q(1, 2), 'k=1 continuous peak lies after 7')
    require(8 * log_bounds(Q(6, 5))[0] > 1, 'k=2 tail derivative hypothesis')
    u8 = 2 * Q(5, 6) ** 8
    require(0 < u8 < 1, 'k=2 tail lower bound is positive')
    tail_at_eight = (1 - u8) ** 8
    require(tail_at_eight > Q(6698, 10 ** 6), 'k=2 tail constant 6698')
    require(tail_at_eight > peaks[2], 'k=2 infinite tail exceeds finite minimum')
    require(peaks[1] < peaks[2], 'strict peak reversal')
    print('k=2 tail lower bound at n=8:', decimal_outward((tail_at_eight, tail_at_eight)))
    print('p(12,8,1)^8 =', peaks[1])
    print('p(12,4,2)^4 =', peaks[2])
    for k in (1, 2):
        lo, hi = log_bounds(1 / peaks[k])
        print(f'P_{k}(12), natural units:', decimal_outward((lo / 12, hi / 12)))


def check_analytic_constants():
    b = Q(5, 7)
    j = linear_bounds([(-2 * b * b, b), (-2 * (1 - b), 1 - b),
                       (-2 * (1 - b * b), 1 + b)])
    derivative = linear_bounds([(4 * b, 1 + 1 / b), (Q(2), 1 - b)])
    require(j[1] < Q(5313, 10000), 'J(5/7) < .5313')
    require(derivative[0] > -Q(1, 200), 'J derivative > -.005')
    require(derivative[1] < 0, 'J derivative < 0')
    tangent_bound = Q(5313, 10000) + Q(1, 200) * (b - Q(1, 2))
    require(tangent_bound < Q(533, 1000), 'J tangent bound < .533')
    require(2 * log_bounds(Q(3))[1] - 3 < 0, 'J concavity on upper interval')
    require(log_bounds(Q(3, 2))[0] > 0, 'J derivative on lower interval')
    require(log_bounds(Q(126))[0] > 9 * Q(533, 1000), 'm=9 base')
    require(log_bounds(Q(11, 6))[0] > Q(533, 1000), 'large-m increment')
    require(log_bounds(Q(2))[0] > Q(2, 3), 'middle layer exceeds tail bound')
    # e^2 > 7 from a positive Taylor partial sum, without computing exp.
    exp2_lower = sum((Q(2) ** r / factorial(r) for r in range(6)), Q(0))
    require(exp2_lower > 7, 'e^2 > 7')
    require(Q(3, 2) ** 2 > 2, 'ratio 3/2 exceeds sqrt(2)')
    print('J(5/7):', decimal_outward(j))
    print("J'(5/7):", decimal_outward(derivative))
    print('uniform tangent bound:', decimal_outward((tangent_bound, tangent_bound)))
    for x in (Q(3), Q(126), Q(11, 6), Q(2), Q(6, 5)):
        print(f'ln({x}):', decimal_outward(log_bounds(x)))
    print('e^2 lower bound from terms r=0,...,5:', exp2_lower)


def check_source_domain_probe():
    """Distinguish integer peaks from the source's real-load continuation.

    This is not a probability experiment with fractional item count. For the
    real continuation of (60), k=2 at t=7/2 exceeds the *entire* k=1 curve.
    Integer square roots give exact bounds on the two half-integer powers.
    """
    scale = 10 ** 20

    def square_root_bounds(x):
        x = Q(x)
        r = isqrt(x.numerator * scale * scale // x.denominator)
        lo, hi = Q(r, scale), Q(r + 1, scale)
        require(lo * lo <= x <= hi * hi, 'square-root enclosure')
        return lo, hi

    a, b = Q(5, 6), Q(15, 22)
    a_lo, a_hi = square_root_bounds(a)
    b_lo, b_hi = square_root_bounds(b)
    p_lo = 1 - 2 * a ** 3 * a_hi + b ** 3 * b_lo
    p_hi = 1 - 2 * a ** 3 * a_lo + b ** 3 * b_hi
    require(0 < p_lo <= p_hi < 1, 'continuation value is in (0,1)')
    # Maximum of -(t/12)ln(1-(11/12)^t) is ln(2)^2/(12 ln(12/11)).
    l_lo, l_hi = log_bounds(Q(2))
    alpha_lo, alpha_hi = log_bounds(Q(12, 11))
    one = (l_lo ** 2 / (12 * alpha_hi), l_hi ** 2 / (12 * alpha_lo))
    two = (-Q(7, 24) * log_bounds(p_hi)[1],
           -Q(7, 24) * log_bounds(p_lo)[0])
    require(two[0] > one[1], 'real k=2 witness exceeds real k=1 supremum')
    print('source-domain probe, real k=1 maximum:', decimal_outward(one))
    print('source-domain probe, real k=2 at t=7/2:', decimal_outward(two))


def check_small_sizes():
    expected = {2: 1125, 3: 1045, 4: 1148, 5: 1162,
                6: 1437, 7: 1490, 8: 1836}
    rows = 0
    for m in range(2, 9):
        B = comb(m, m // 2)
        minimum = None
        witnesses = []
        for k in range(1, m):
            for n, independent_probability in probability_union_sequence(m, k, 2 * m - 1):
                probability = probability_ie(m, k, n)
                require(probability == independent_probability, f'finite model {m=} {k=} {n=}')
                if n == 1:
                    require(probability == Q(1, comb(m, k)), 'one-item identity')
                    continue
                rows += 1
                value = B * probability ** n
                if (m, n, k) == (3, 2, 1):
                    require(probability ** n == Q(25, 81), 'exception value')
                    require(probability ** n < Q(1, B), 'exception beats n=1')
                    continue
                require(value > 1, f'strict global finite comparison {m=} {n=} {k=}')
                entry = exact_decimal_floor(value, 1000)
                if minimum is None or entry < minimum:
                    minimum = entry
                    witnesses = [(n, k)]
                elif entry == minimum:
                    witnesses.append((n, k))
        require(minimum == expected[m], f'finite table minimum {m}')
        print(f'm={m}: minimum floor(1000 B_m p^n)={minimum}; floor witnesses={witnesses}')
    print('finite n>=2 rows checked, including the one explicit exception:', rows)
    # These finite checks accompany, not replace, the ratio proof in the report.
    require(comb(9, 4) == 126, 'B_9')
    require(comb(11, 5) / Q(comb(10, 5)) == Q(11, 6), 'sharp first large-m ratio')


def main():
    check_peak_reversal()
    check_analytic_constants()
    check_small_sizes()
    check_source_domain_probe()
    print('PASS: exact finite certificates, independent probability counts, tail hypotheses, and log constants.')
    print('The analytic inequalities and the interpretation of integer loads are in PROOF.md.')


if __name__ == '__main__':
    main()
