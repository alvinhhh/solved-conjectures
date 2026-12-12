"""Exact finite checks for the covering inequality. Python 3.10+, standard library."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import gcd, lcm, prod
from random import Random


def require(ok, *details):
    if not ok:
        raise ArithmeticError(details)


@cache
def divisors(k):
    return tuple(d for d in range(2, k + 1) if k % d == 0)


@cache
def mass(k):
    return sum((Q(1, d) for d in divisors(k)), Q(0))


@cache
def mask(k, d, a):
    return sum(1 << x for x in range(a, k, d))


@cache
def extrema(k, translate=True):
    """Enumerate representatives of all choices before the last singleton."""
    if k == 1:
        return 0, 0, 1
    options, period = [], 1
    for d in divisors(k)[:-1]:
        # Shifts by multiples of period fix earlier residues. On Z/d they
        # have exactly gcd(period,d) orbits, represented by 0,...,gcd-1.
        size = gcd(period, d) if translate else d
        options.append(tuple(mask(k, d, a) for a in range(size)))
        period = lcm(period, d)
    lo, hi, tested = k, 0, 0
    for choice in product(*options):
        union = 0
        for part in choice:
            union |= part
        covered = union.bit_count()
        # The class modulo k can duplicate any covered point if one exists,
        # or add one new point if any remain.
        lo = min(lo, max(1, covered))
        hi = max(hi, min(k, covered + 1))
        tested += 1
    expected = prod(divisors(k)[:-1]) // (period if translate else 1)
    require(tested == expected, k, tested, expected)
    return lo, hi, tested


@cache
def rho(k):
    return Q(extrema(k)[1], k)


def check_system(m, n, f, reverse):
    """Compare the cyclic union and the row, column and discarded cells pointwise."""
    dm, dn = divisors(m), divisors(n)
    direct = 0
    for d, residue in f.items():
        direct |= mask(m * n, d, residue)
    # This selection may use either the first or the last eligible divisor.
    if reverse:
        dm, dn = dm[::-1], dn[::-1]
    row = [0] * m
    column = [0] * m
    extra = [0] * m
    charge = 0
    for e in dn:
        used = 0
        for x in range(m):
            active = [d for d in dm if x % d == f[d * e] % d]
            d = active[0] if active else 1
            used += bool(active)
            row[x] |= mask(n, e, f[d * e] % e)
            for omitted in active[1:]:
                extra[x] |= mask(n, e, f[omitted * e] % e)
                charge += n // e
        require(extrema(m)[0] <= used <= extrema(m)[1], m, n, e, used)
    for y in range(n):
        e = next((i for i in dn if y % i == f[i]), 1)
        xs = 0
        for d in dm:
            xs |= mask(m, d, f[d * e] % d)
        require(xs.bit_count() <= extrema(m)[1], m, n, y)
        for x in range(m):
            if (xs >> x) & 1:
                column[x] |= 1 << y
    require(max(v.bit_count() for v in row) <= extrema(n)[1], m, n)
    joined = [r | b | t for r, b, t in zip(row, column, extra)]
    for z in range(m * n):
        require((direct >> z) & 1 == (joined[z % m] >> (z % n)) & 1, m, n, z)
    require(sum(t.bit_count() for t in extra) <= charge, m, n, charge)
    bound = mass(m) ** 2 * mass(n) / (1 + mass(m))
    require(Q(charge, m * n) <= bound, m, n, charge)
    require(Q(direct.bit_count(), m * n) <= rho(m) + rho(n) + bound, m, n)


def main():
    limit = 59
    representatives = 0
    for k in range(1, limit + 1):
        lo, hi, tested = extrema(k)
        representatives += tested
        if k <= 47:
            require((lo, hi) == extrema(k, False)[:2], k)
        s, v = mass(k), rho(k)
        require(0 <= lo <= hi <= k, k)
        require(Q(lo, k) >= s / (1 + s), k, lo)
        require((1 - v) * s <= v - v ** 2 / 2, k, hi)
    print(f"Periods 1..{limit}, {representatives} representatives. Unreduced check through 47.")
    pairs = scalar = samples = 0
    rng = Random(250723041)
    for m, n in product(range(1, limit + 1), repeat=2):
        if gcd(m, n) != 1:
            continue
        a, b = rho(m), rho(n)
        target = (1 + a) * (1 + b)
        if 0 < a <= b and target <= 2:
            require(mass(m) ** 2 * mass(n) / (1 + mass(m)) < a * b, m, n)
            scalar += 1
        if m * n <= limit:
            value = 1 + rho(m * n)
            require(value <= target, m, n)
            require((value == target) == (m == 1 or n == 1), m, n)
            pairs += 1
        if m <= 47 and n <= 47:
            for reverse in (False, True):
                f = {d: rng.randrange(d) for d in divisors(m * n)}
                check_system(m, n, f, reverse)
                samples += 1
    print(f"Exact ordered pairs {pairs}, scalar bounds {scalar}, sampled systems {samples}.")


if __name__ == "__main__":
    main()
