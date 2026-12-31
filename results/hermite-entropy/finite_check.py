"""Verify the Gaussian entropy bound for even orders 2 through 158.

Requires python-flint 0.9.0 and grid.json in the same directory.
"""
import json
from heapq import heappop, heappush
from math import comb, factorial
from pathlib import Path

from flint import arb, arb_poly, ctx, fmpq, fmpz_poly


ORDERS = range(2, 159, 2)
DENOM = 2**48
PANEL_LIMIT = 8192


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate key {key!r}")
        result[key] = value
    return result


def covers_maximum(m, j):
    """Prove exp(-j/4) <= binom(m,m/2) by a rational Taylor bound."""
    x = fmpq(-j, 4)
    n = 2 * m + 64
    term = total = fmpq(1)
    for i in range(1, n + 1):
        term = term * x / i
        total += term
    if not 0 <= x < n + 1:
        raise ValueError("Invalid exponential series ratio")
    return total + term * x / (n + 1 - x) <= comb(m, m // 2)


def load_grid(path):
    grid = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_keys)
    if type(grid) is not dict or set(grid) != {str(m) for m in ORDERS}:
        raise ValueError("Expected precisely the even orders from 2 through 158")
    for m in ORDERS:
        rows = grid[str(m)]
        if type(rows) is not list or not rows:
            raise ValueError(f"Missing intervals for m={m}")
        last = None
        for row in rows:
            if type(row) is not list or len(row) != 2 or any(type(n) is not int for n in row):
                raise ValueError(f"Expected integer pair [k, j] for m={m}")
            k, j = row
            if not 1 <= k <= m or not -8 * m <= j < 0:
                raise ValueError(f"Out-of-range pair for m={m}, k={k}, j={j}")
            if last is None and k != m:
                raise ValueError(f"First interval must use k=m for m={m}")
            if last is not None and j <= last:
                raise ValueError(f"Endpoints must increase for m={m}")
            last = j
        if not covers_maximum(m, last):
            raise ValueError(f"Final endpoint does not certify full coverage for m={m}")
    return grid


def polynomial(m, k):
    """Return the monic integer polynomial a with a(x²) = sqrt(m!) P(x)."""
    p, q = fmpz_poly([1]), fmpz_poly([0, 1])
    for i in range(1, m):
        p, q = q, q.left_shift(1) - min(i, k) * p
    if q.degree() != m or q[m] != 1 or any(q.coeffs()[1::2]):
        raise ArithmeticError("Invalid degree, parity or leading coefficient")
    return fmpz_poly(q.coeffs()[::2])


def primitive(a):
    """Compute C, R with a(x²) = C + (x - d/dx)[x R(x²)]."""
    coeff = list(a.coeffs())
    for i in range(len(coeff) - 1, 0, -1):
        coeff[i - 1] += (2 * i - 1) * coeff[i]
    return coeff[0], fmpz_poly(coeff[1:])


def F(s):
    """Enclose 2 (exp(-s) - 1 + s) / s², including the removable singularity."""
    if s.abs_upper() < arb(2)**-40:
        return 1 - s / 3 + arb(0, s.abs_upper()**2)
    return 2 * ((-s).expm1() + s) / (s * s)


class GaussianIntegrals:
    def __init__(self, m, k):
        self.a = polynomial(m, k)
        self.scale = arb(factorial(m)).sqrt()
        self.c2, self.r2 = primitive(self.a**2)
        self.c3, self.r3 = primitive(self.a**3)
        if k == m and self.c2 != factorial(m):
            raise ArithmeticError("Failed exact check at zero")
        self.prec = 144 + 2 * m
        self.cutoff = 1 << (6 * m).bit_length()
        while any(c < 0 for c in self.a(fmpz_poly([self.cutoff, 1])).coeffs()):
            self.cutoff *= 2
        self.tails = {}
        self.translations = {}
        self.ranges = {}

    def tail(self, i):
        """Return the integrals of P² and P³ over x² >= i / DENOM."""
        if i not in self.tails:
            v = fmpq(i, DENOM)
            with ctx.workprec(self.prec):
                u = arb(v) / 2
                a = u.sqrt().erfc()
                b = 2 * (u / arb.pi()).sqrt() * (-u).exp()
                t2 = self.c2 * a + self.r2(v) * b
                t3 = self.c3 * a + self.r3(v) * b
            self.tails[i] = t2 / self.scale**2, t3 / self.scale**3
        return self.tails[i]

    def panel_range(self, i, j):
        """Enclose P on the whole panel using an exact integer translation."""
        if (i, j) not in self.ranges:
            center = (i + j + DENOM) // (2 * DENOM)
            if center not in self.translations:
                self.translations[center] = arb_poly(self.a(fmpz_poly([center, 1])))
            left = arb(fmpq(i, DENOM)) - center
            right = arb(fmpq(j, DENOM)) - center
            value = self.translations[center](left.union(right)) / self.scale
            self.ranges[i, j] = value.lower(), value.upper()
        return self.ranges[i, j]

    def panel(self, i, j, tau):
        """Return a certified upper bound and a priority for subdivision."""
        lower, upper = self.panel_range(i, j)
        if not (tau * lower >= -256):
            return None
        a2, a3 = self.tail(i)
        b2, b3 = self.tail(j)
        mass, moment = a2 - b2, a3 - b3
        high, low = F(tau * lower), F(tau * upper)
        bound = (mass * high).upper()
        estimate = (mass * low).lower()
        if lower < upper:
            # Integrate the chord of F(tau P) against P² times Gaussian measure.
            weight = (upper * mass - moment) / (upper - lower)
            chord = mass * low + (high - low) * weight
            bound = bound.min(chord.upper()).upper()
            if mass > 0:
                mean = (moment / mass).upper()
                estimate = estimate.max((mass * F(tau * mean)).lower()).lower()
        if not (bound.is_finite() and estimate.is_finite()):
            raise ArithmeticError("Nonfinite panel enclosure")
        if not (bound <= 2):
            return None
        return bound, (bound - estimate).upper()

    def certify(self, exponent):
        tau = (arb(exponent) / 8).exp()
        end = self.cutoff * DENOM
        # The translated polynomial at the cutoff has nonnegative coefficients.
        minimum = self.a(self.cutoff) / self.scale
        total = (self.tail(end)[0] * F(tau * minimum)).upper()
        pending = [(0, end)]
        queue = []
        for _ in range(PANEL_LIMIT):
            if not pending:
                if total.upper() <= 1:
                    return
                _, i, j, old_bound = heappop(queue)
                total -= old_bound
            else:
                i, j = pending.pop()
                result = self.panel(i, j, tau)
                if result is not None:
                    bound, priority = result
                    total += bound
                    heappush(queue, (-priority, i, j, bound))
                    continue
            mid = (i + j) // 2
            if mid == i:
                raise ArithmeticError("Exhausted dyadic resolution")
            pending.extend([(i, mid), (mid, j)])
        raise ArithmeticError("Panel budget exhausted")


def main():
    grid = load_grid(Path(__file__).with_name("grid.json"))
    intervals = endpoints = 0
    ctx.threads = 1
    with ctx.workprec(160):
        for m in ORDERS:
            last = None
            for k, j in grid[str(m)]:
                integrals = GaussianIntegrals(m, k)
                for endpoint in ([j] if last is None else [last, j]):
                    try:
                        integrals.certify(endpoint)
                    except ArithmeticError as error:
                        raise ArithmeticError(f"m={m}, k={k}, log(tau)={endpoint}/8") from error
                    endpoints += 1
                intervals += 1
                last = j
    print(f"Verified {len(ORDERS)} even orders, {intervals} intervals, "
          f"{endpoints} positive endpoint checks.")


if __name__ == "__main__":
    main()
