"""Exact diagonal counts for sample polystochastic arrays of order four."""

from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import permutations, product
from math import prod
from operator import xor

SYMBOLS = range(4)
ORDERS = tuple(permutations(SYMBOLS))
# Relative weights of the Klein, cyclic and uniform arrays, in that order.
MIXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (2, 1, 1))


def require(ok, d, message):
    if not ok:
        raise ValueError(f"d={d}: {message}")


def direct(d):
    """Fix the first coordinate to list each unordered diagonal exactly once."""
    cells = {}
    for x in product(SYMBOLS, repeat=d):
        v = int(reduce(xor, x) == 0)
        z = int(sum(x) % 4 == 0)
        # Explicit entries for the five arrays, all scaled by 16.
        cells[x] = (16 * v, 16 * z, 4, 8 * (v + z), 8 * v + 4 * z + 1)
    for i in range(d):
        for y in product(SYMBOLS, repeat=d - 1):
            line = [cells[y[:i] + (a,) + y[i:]] for a in SYMBOLS]
            require(all(sum(col) == 16 for col in zip(*line)), d, "bad line sum")
    totals = [0] * len(MIXES)
    count = 0
    for tail in product(ORDERS, repeat=d - 1):
        points = zip(SYMBOLS, *tail)
        for j, entries in enumerate(zip(*(cells[x] for x in points))):
            totals[j] += prod(entries)
        count += 1
    require(count == 24 ** (d - 1), d, "wrong diagonal count")
    return tuple(Fraction(t, 16**4) for t in totals)


def extend(states):
    """Append one coordinate to each ordered quartet of running group sums."""
    result = Counter()
    for state, count in states.items():
        for order in ORDERS:
            key = tuple((v ^ a, (z + a) % 4) for (v, z), a in zip(state, order))
            result[key] += count
    return result


def permanent(states, k, c, u):
    total = sum(
        count * prod(4 * k * (v == 0) + 4 * c * (z == 0) + u for v, z in state)
        for state, count in states.items()
    )
    # All four points were labeled, so divide by 4! as well as the entry scales.
    return Fraction(total, 24 * (4 * (k + c + u))**4)


def main():
    reported = (1, 8, 256, 5120, 126976)
    states = {((0, 0),) * 4: 1}
    for d in range(1, 13):
        states = extend(states)
        require(sum(states.values()) == 24**d, d, "wrong ordered count")
        if d == 1:
            continue
        values = tuple(permanent(states, *mix) for mix in MIXES)
        if d <= 4:
            require(values == direct(d), d, "direct enumeration disagrees")
        bound = Fraction(8) ** (d - 3) * (3 ** (d - 1) + 2 + 3 * (-1)**d)
        if d <= 6:
            require(bound == reported[d - 2], d, "reported value disagrees")
        klein, cyclic, uniform, half, mixed = values
        require(klein == bound, d, "Klein value disagrees")
        # The four cyclic sums add to 6d modulo 4, ruling out four zeros for odd d.
        require(cyclic == (0 if d % 2 else bound), d, "cyclic parity disagrees")
        require(uniform == Fraction(24 ** (d - 1), 4**4), d, "uniform value disagrees")
        require(max(uniform, half, mixed) < bound, d, "fractional sample reaches bound")
    print("Checked five arrays by enumeration for d=2..4 and by group sums for d=2..12.")


if __name__ == "__main__":
    main()
