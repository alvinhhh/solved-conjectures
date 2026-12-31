"""Rational enclosure checks for the two numerical tables in EFFECTIVE.md.

Run with python3 check_constants.py.
No third-party packages or input files are required.
"""

from fractions import Fraction as Q
from math import factorial


def check_series(w, start, values, derivatives=None):
    term = w**start
    value = term
    derivative = start * term / w
    for j in range(start + 3, start + 31, 3):
        term *= -w**3 / (j * (j - 1))
        value += term
        derivative += j * term / w
    nxt = start + 33
    radius = 2 * abs(term * w**3 / (nxt * (nxt - 1)))
    if not (Q(values[0]) < value - radius < value + radius < Q(values[1])):
        raise ArithmeticError('check failed at Q(values[0]) < value - radius < value + radius < Q(values[1])')
    if derivatives:
        radius *= nxt / abs(w)
        if not (Q(derivatives[0]) < derivative - radius < derivative + radius < Q(derivatives[1])):
            raise ArithmeticError('check failed at Q(derivatives[0]) < derivative - radius < derivative + radius < Q(derivatives[1])')


def exp_lower(x):
    """Positive arguments up to four, summing through degree 40."""
    if not (0 <= x <= 4):
        raise ArithmeticError('check failed at 0 <= x <= 4')
    term = result = Q(1)
    for i in range(1, 41):
        term *= x / i
        result += term
    return result


def exp_upper(x):
    return exp_lower(x) + 2 * x**41 / factorial(41)


def neg_exp_upper(x):
    return 1 / exp_lower(x)


def log_upper(x):
    if not (1 <= x <= 6):
        raise ArithmeticError('check failed at 1 <= x <= 6')
    z = (x - 1) / (x + 1)
    return 2 * (sum(z**j / j for j in range(1, 100, 2)) + z**101 / (101 * (1 - z*z)))


def round_up(x):
    # Round before composing Taylor bounds to keep the fractions short.
    return Q(-((-x.numerator * 10**12) // x.denominator), 10**12)


def verify_row(lo, hi, j_max, v_max, z_max=None, left_max=None, right_min=None):
    l = Q(lo)
    s = Q(hi) if hi else None
    d = Q(".4") + Q(".3") * l
    c = max(Q(".75"), Q(".57") + Q(".068") * l)
    j = (Q(".55") * (Q(".75") / Q(".984") + 1 / (Q(".984") + l / 2))
         + Q(".18") + Q(".367") * log_upper(l) + Q(".72") / l) / l**2
    if not (j < Q(j_max)):
        raise ArithmeticError('check failed at j < Q(j_max)')
    t = Q("4.77") * c / d
    if s:
        t *= neg_exp_upper(Q(".984") * 4 * Q("2.4") / s**2)
    t = round_up(t)
    v = (Q("2.1") / 4 * (c / l)**2 * (2 * (exp_upper(t) - 1 - t) / t**2 - 1)
         * (1 + neg_exp_upper(Q(".984") * 4 * (1 - Q("2.4") / l**2))))
    if not (v < Q(v_max)):
        raise ArithmeticError('check failed at v < Q(v_max)')
    if not hi:
        return
    z = Q("2.53") / 12 * exp_upper(1 + s / 32) * (d / l) * (d / l + Q(".025") * s)
    if not (z < Q(z_max)):
        raise ArithmeticError('check failed at z < Q(z_max)')
    if not (max(Q(j_max), Q(j_max) * neg_exp_upper(l*l / 16) + Q(v_max) + Q(z_max)) < Q(left_max)):
        raise ArithmeticError('check failed at max(Q(j_max), Q(j_max) * neg_exp_upper(l * l / 16) + Q(v_max) + Q(z_max)) < Q(left_max)')
    if not ((Q(".5") - s / 96) / exp_upper(s**3 / 768) > Q(right_min)):
        raise ArithmeticError("check failed at (Q('.5') - s / 96) / exp_upper(s ** 3 / 768) > Q(right_min)")


if __name__ == "__main__":
    check_series(Q(-2), 0, ("2.730", "2.732"), ("-3.261", "-3.259"))
    check_series(Q(-2), 1, ("-3.612", "-3.610"), ("4.675", "4.677"))
    check_series(Q(1), 0, (".838", ".840"), ("-.468", "-.467"))
    check_series(Q(1), 1, (".918", ".920"), (".680", ".681"))
    check_series(Q("2.31"), 0, ("-.343", "-.341"))
    check_series(Q("2.31"), 1, (".544", ".546"))
    verify_row("2.1", "2.25", ".337", ".017", ".165", ".440", ".469")
    verify_row("2.25", "3", ".292", ".036", ".167", ".417", ".452")
    verify_row("3", "4", ".163", ".031", ".151", ".276", ".421")
    verify_row("4", "6", ".093", ".028", ".153", ".216", ".330")
    verify_row("6", None, ".043", ".019")
    print("Both numerical tables verified by rational enclosures.")
