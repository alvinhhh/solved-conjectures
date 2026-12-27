"""Reproduce the small integer coefficients from the uniform charge bound."""
from fractions import Fraction as Q
from math import ceil, floor

from selection import TWELVE


def integer_weights(lengths, target=373, c=Q(279, 1000)):
    p = [1 + Q(x, 200) for x in lengths]
    r = p[-1]
    w = [0] * len(p)
    for i in reversed(range(len(p) - 1)):
        factors = [(r - 1) * (x - p[i]) + c * p[i] for x in p]
        residual = (r - p[i]) * target - sum(
            w[j] * factors[j] for j in range(i + 2, len(p))
        )
        w[i + 1] = max(0, ceil(residual / factors[i + 1]))
    available = target - sum(a * (x - 1) for a, x in zip(w, p))
    w[0] = floor(available / (p[0] - 1))
    if not (min(w) > 0):
        raise AssertionError('coefficients.py failed at check 20')
    return w


if __name__ == "__main__":
    lengths, expected = zip(*TWELVE)
    derived = integer_weights(lengths)
    if not (tuple(derived) == expected):
        raise AssertionError('coefficients.py failed at check 27')
    if not (sum(w * n for w, n in zip(derived, lengths)) == 74596):
        raise AssertionError('coefficients.py failed at check 28')
    print("Integer window coefficients", *derived)
