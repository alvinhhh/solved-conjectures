"""Exact reference implementation of the 11/5 and 9/4 window rules.

Rows and returned row indices are zero-based in Python. Integer and Fraction
inputs give exact comparisons. Finite floats are compared as their exact
binary values. A tie is resolved by the smaller row index.
"""
from itertools import accumulate
from fractions import Fraction


# A pair (m,w) means coefficient w on the window of length m*t/200.
TWELVE = (
    (100, 48), (200, 7), (250, 9), (288, 10), (320, 14), (346, 14),
    (368, 17), (388, 18), (406, 20), (423, 22), (439, 24), (455, 28),
)
FOUR = ((184, 7), (312, 7), (376, 9), (440, 15))


def _exact(x):
    if isinstance(x, (int, Fraction)):
        return x
    if isinstance(x, float):
        if not (-float("inf") < x < float("inf")):
            raise ValueError("Expected a finite number.")
        return Fraction(x)
    raise TypeError("Expected integers, Fractions or finite floats.")


def _prefixes(rows):
    n = len(rows)
    out = []
    for row in rows:
        row = [_exact(x) for x in row]
        if len(row) != n or row[-1] < 0 or any(x < y for x, y in zip(row, row[1:])):
            raise ValueError("Expected a square matrix of weakly decreasing nonnegative rows.")
        out.append(list(accumulate(row, initial=0)))
    return out


def _score(prefix, t, windows):
    # t is the one-based step. Unsaturated windows include a fractional entry.
    n = len(prefix) - 1
    start = t - 1
    result = 0
    for length, weight in windows:
        full, fraction = divmod(length * t, 200)
        end = min(n, start + full)
        window = 200 * (prefix[end] - prefix[start])
        if end < n:
            window += fraction * (prefix[end + 1] - prefix[end])
        result += weight * window
    return result


def select(rows, *, windows=TWELVE):
    """Return one ordering. Use windows=FOUR for the four-window variant."""
    prefixes = _prefixes(rows)
    available = list(range(len(rows)))
    order = []
    for t in range(1, len(rows) + 1):
        i = max(available, key=lambda j: _score(prefixes[j], t, windows))
        order.append(i)
        available.remove(i)
    return order


def rewards(rows, order):
    """Return the cumulative reward at each successive horizon."""
    out = []
    total = 0
    for j in range(len(order)):
        total += sum(_exact(rows[i][j]) for i in order[:j + 1])
        out.append(total)
    return out
