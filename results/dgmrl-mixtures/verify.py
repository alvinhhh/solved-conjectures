#!/usr/bin/env python3
"""Exact checks for finite mixtures of nonnegative uniform laws.

Standard library only. All inputs and calculations use Fraction. A verdict for
a fixed uniform mixture checks a quadratic on every entire endpoint cell;
it is not a grid test. Finite stress checks of general identities are labelled
separately. Failed checks raise CheckFailure, including under python -O.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
import argparse
import sys


class CheckFailure(Exception):
    pass


def require(condition, message):
    if not condition:
        raise CheckFailure(message)


def poly_add(a, b):
    return tuple((a[k] if k < len(a) else F(0))
                 + (b[k] if k < len(b) else F(0))
                 for k in range(max(len(a), len(b))))


def poly_scale(a, k):
    return tuple(k * c for c in a)


def poly_mul(a, b):
    result = [F(0)] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            result[i + j] += u * v
    return tuple(result)


def derivative(a):
    return tuple(k * a[k] for k in range(1, len(a))) or (F(0),)


def evaluate(a, x):
    result = F(0)
    for c in reversed(a):
        result = result * x + c
    return result


@dataclass(frozen=True)
class Uniform:
    lo: F
    hi: F

    def __post_init__(self):
        object.__setattr__(self, 'lo', F(self.lo))
        object.__setattr__(self, 'hi', F(self.hi))
        require(0 <= self.lo < self.hi, 'invalid uniform support')

    def tails(self, x):
        """Return strict survival and tail first moment, from integration."""
        x = F(x)
        if x <= self.lo:
            return F(1), (self.lo + self.hi) / 2
        if x >= self.hi:
            return F(0), F(0)
        width = self.hi - self.lo
        return ((self.hi - x) / width,
                (self.hi**2 - x**2) / (2 * width))

    def cell_polynomials(self, interior):
        """S(x)=A-B*x, T(x)=C-B*x*x/2 on this open cell."""
        if interior < self.lo:
            return F(1), F(0), (self.lo + self.hi) / 2
        if interior > self.hi:
            return F(0), F(0), F(0)
        width = self.hi - self.lo
        return self.hi / width, 1 / width, self.hi**2 / (2 * width)


def normalize(laws, weights):
    laws, weights = tuple(laws), tuple(F(w) for w in weights)
    require(len(laws) == len(weights) > 0, 'law/weight length mismatch')
    require(all(w >= 0 for w in weights), 'negative weight')
    require(sum(weights) == 1, 'weights must sum to one')
    return tuple((law, w) for law, w in zip(laws, weights) if w > 0)


def mixture_tails(parts, x):
    s = t = F(0)
    for law, w in parts:
        si, ti = law.tails(x)
        s += w * si
        t += w * ti
    return s, t


def ratio(parts, x):
    s, t = mixture_tails(parts, x)
    require(x > 0 and s > 0, 'ratio outside positive-survival age domain')
    return t / (x * s)  # 1 + GMRL, with the same monotonicity.


def quadratic_maximum(coefficients, left, right):
    c, b, a = coefficients
    candidates = [left, right]
    if a < 0:
        vertex = -b / (2 * a)
        if left < vertex < right:
            candidates.append(vertex)
    values = [(evaluate(coefficients, x), x) for x in candidates]
    return max(values)


def global_uniform_verdict(laws, weights):
    """Necessary and sufficient DGMRL test for this finite uniform mixture.

    S and T are continuous across the finitely many endpoints. On a cell,
    T/(x*S) has positive denominator and derivative numerator
    -A*C + 2*B*C*x - A*B*x*x/2. Checking its maximum, with exact rationals,
    settles that entire cell, including limiting endpoint signs.
    """
    parts = normalize(laws, weights)
    endpoints = sorted({F(0)} | {a for law, _ in parts
                                for a in (law.lo, law.hi)})
    records = []
    for left, right in zip(endpoints, endpoints[1:]):
        interior = (left + right) / 2
        A = B = C = F(0)
        for law, w in parts:
            a, b, c = law.cell_polynomials(interior)
            A += w * a
            B += w * b
            C += w * c
        require(A - B * interior > 0, 'unexpected zero-survival cell')
        numerator = (C, F(0), -B / 2)
        denominator = (F(0), A, -B)
        quotient_sign = poly_add(
            poly_mul(derivative(numerator), denominator),
            poly_scale(poly_mul(numerator, derivative(denominator)), F(-1)))
        require(len(quotient_sign) == 4 and quotient_sign[3] == 0,
                'derivative cubic cancellation failed')
        expected = (-A * C, 2 * B * C, -A * B / 2)
        require(quotient_sign[:3] == expected, 'derivative identity failed')
        for x in (left, interior, right):
            s, t = mixture_tails(parts, x)
            require(s == A - B * x and t == evaluate(numerator, x),
                    'integrated tails disagree with cell polynomials')
        peak, age = quadratic_maximum(expected, left, right)
        records.append((left, right, expected, peak, age))
    return all(row[3] <= 0 for row in records), records


def failure_witness(laws, weights, records):
    parts = normalize(laws, weights)
    for left, right, polynomial, peak, age in records:
        if peak <= 0:
            continue
        # On this cell |P'| ≤ L, so P is positive within the chosen
        # radius of its maximizer. Pick two interior rational ages.
        _, b, a = polynomial
        L = abs(b) + 2 * abs(a) * max(abs(left), abs(right))
        radius = peak / (2 * (1 + L))
        lo, hi = max(left, age - radius), min(right, age + radius)
        x, y = (2 * lo + hi) / 3, (lo + 2 * hi) / 3
        require(left < x < y < right and
                min(evaluate(polynomial, x), evaluate(polynomial, y)) > 0,
                'positive derivative interval missing')
        rx, ry = ratio(parts, x), ratio(parts, y)
        require(rx < ry, 'bad increasing-pair certificate')
        return x, y, rx, ry
    raise CheckFailure('requested a witness for a passing mixture')


def ordered_uniform_test(laws, weights):
    parts = normalize(laws, weights)
    require(all(parts[k][0].hi < parts[k + 1][0].lo
                for k in range(len(parts) - 1)), 'supports not strictly ordered')
    tests = []
    for k, (law, w) in enumerate(parts[:-1]):
        later = parts[k + 1:]
        Q = sum(v for _, v in later)
        mu = sum(v * (item.lo + item.hi) / 2 for item, v in later) / Q
        lhs = w * law.hi * (mu - law.hi)
        rhs = Q * mu * (law.hi - law.lo)
        tests.append((lhs, rhs))
    return all(lhs <= rhs for lhs, rhs in tests), tests


def weights_on_simplex(n, denominator):
    def distribute(remaining, count):
        if count == 1:
            yield (F(remaining, denominator),)
            return
        for first in range(remaining + 1):
            for rest in distribute(remaining - first, count - 1):
                yield (F(first, denominator),) + rest
    yield from distribute(denominator, n)


def pair_coefficients(laws, x, y):
    rows = []
    for law in laws:
        sx, U = law.tails(x)
        sy, V = law.tails(y)
        rows.append((x * sx, y * sy, U, V))
    C = [U * B - V * A for A, B, U, V in rows]
    E = {(i, j): rows[i][2] * rows[j][1] + rows[j][2] * rows[i][1]
         - rows[i][3] * rows[j][0] - rows[j][3] * rows[i][0]
         for i, j in combinations(range(len(laws)), 2)}
    return rows, C, E


def copositive_pair(c, d, e):
    return c >= 0 and d >= 0 and (e >= 0 or e * e <= 4 * c * d)


def check_pair_reduction(laws, weights, x, y):
    rows, C, E = pair_coefficients(laws, x, y)
    A, B, U, V = (sum(w * row[k] for w, row in zip(weights, rows))
                   for k in range(4))
    direct = U * B - V * A
    expanded = sum(w * w * c for w, c in zip(weights, C))
    expanded += sum(weights[i] * weights[j] * e for (i, j), e in E.items())
    require(direct == expanded, 'finite-family quadratic identity failed')
    if all(c >= 0 for c in C) and all(copositive_pair(C[i], C[j], e)
                                      for (i, j), e in E.items()):
        require(direct >= 0, 'pair criterion failed to control whole mixture')
    if direct >= 0:
        return False
    require(A > 0 and B > 0, 'negative test without positive denominators')
    r = (U / A + V / B) / 2
    u = [row[2] - r * row[0] for row in rows]
    v = [r * row[1] - row[3] for row in rows]
    require(sum(w * z for w, z in zip(weights, u)) < 0
            and sum(w * z for w, z in zip(weights, v)) < 0,
            'separating ratio has wrong signs')
    singles = [i for i in range(len(laws)) if u[i] < 0 and v[i] < 0]
    if singles:
        require(C[singles[0]] < 0, 'claimed singleton witness is not negative')
        return True
    F_indices = [i for i, z in enumerate(u) if z < 0 and weights[i] > 0]
    G_indices = [j for j, z in enumerate(v) if z < 0 and weights[j] > 0]
    for i in F_indices:
        for j in G_indices:
            if u[i] * v[j] <= v[i] * u[j]:
                continue
            alpha, beta = u[j] - v[j], v[i] - u[i]
            require(alpha > 0 and beta > 0, 'nonpositive witness coefficients')
            total = alpha + beta
            a, b = alpha / total, beta / total
            require(a * u[i] + b * u[j] < 0
                    and a * v[i] + b * v[j] < 0,
                    'constructed pair does not separate both ratios')
            Aa, Bb, Uu, Vv = (a * rows[i][k] + b * rows[j][k]
                               for k in range(4))
            require(Aa > 0 and Bb > 0 and Uu * Bb - Vv * Aa < 0,
                    'constructed pair is not a monotonicity counterexample')
            require(not copositive_pair(C[i], C[j], E[min(i, j), max(i, j)]),
                    'negative pair contradicts its exact copositivity test')
            return True
    raise CheckFailure('negative aggregate has no one- or two-law witness')


def check_split_identities(law, x, y, b, mu, t):
    sx, tx = law.tails(x)
    sy, ty = law.tails(y)
    delta, H, d = sx - sy, tx - ty, y - x
    ax, ay = x * (1 + t * sx), y * (1 + t * sy)
    require(x * delta <= H <= y * delta, 'tail-moment interval bounds failed')
    cross = (mu + t * tx) * ay - (mu + t * ty) * ax
    if ax > ay:
        threshold = t * (ay * tx - ax * ty) / (ax - ay)
        require((cross >= 0) == (mu <= threshold), 'fixed-odds threshold failed')
    else:
        require(cross >= 0, 'nonobstructing denominator pair obstructed')
    z, s, N, D = t * delta / d, t * sy, mu + t * ty, 1 + t * sy
    require(cross == d * D * N - t * (x * delta * N - y * H * D),
            'pair monotonicity cross-product identity failed')
    require(y * D <= N <= mu + b * s, 'conditional-mean bounds failed')
    u, r = b - y, s - z * (b - y)
    require(r >= 0, 'uniform chord condition failed')
    difference = (1 + s) * (mu + b * s) - z * y * (mu - y + (b - y) * s)
    expansion = (mu - z * b * (mu - b) + z * u * (2 * mu - b + u)
                 + z * z * u**3 + r * (mu + b + z * u * (2 * b - y))
                 + b * r * r)
    require(difference == expansion, 'chord sufficiency expansion failed')
    if z * b * (mu - b) <= mu:
        require(cross >= 0, 'chord criterion failed to imply monotonicity')
    if cross >= 0:
        bound = d * D * (N + t * y * delta)
        require(t * x * delta * (mu - b) <= bound
                <= d * (1 + t) * (mu + 2 * t * b),
                'positive-weight necessity estimate failed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--self-test-failure', action='store_true')
    args = parser.parse_args()
    if args.self_test_failure:
        require(False, 'intentional failure: explicit checks survive -O')

    lower, upper = Uniform(1, 2), Uniform(3, 4)
    cases = [
        ('published p=1/4', F(1, 4), True),
        ('published p=3/4', F(3, 4), False),
        ('sharp boundary p=7/13', F(7, 13), True),
        ('just below boundary', F(7, 13) - F(1, 1000), True),
        ('just above boundary', F(7, 13) + F(1, 1000), False),
        ('endpoint p=0', F(0), True),
        ('endpoint p=1', F(1), True),
    ]
    for label, p, expected in cases:
        weights = (p, 1 - p)
        verdict, records = global_uniform_verdict((lower, upper), weights)
        require(verdict == expected, f'{label}: unexpected verdict')
        print(f'PASS {label}: DGMRL={verdict}')
        if not verdict:
            x, y, rx, ry = failure_witness((lower, upper), weights, records)
            print(f'  exact increase: x={x}, y={y}, T/(xS)={rx} < {ry}')

    # A failure region much narrower than a fixed-precision search grid.
    p = F(7, 13) + F(1, 2**1100)
    verdict, records = global_uniform_verdict((lower, upper), (p, 1-p))
    require(not verdict, 'narrow failure region missed')
    x, y, rx, ry = failure_witness((lower, upper), (p, 1-p), records)
    require(1 < x < y < 2 and rx < ry, 'narrow witness failed')
    print('PASS exact witness at p=7/13+2^(-1100)')

    triple = (lower, upper, Uniform(5, 6))
    named_triples = [
        ('three equal weights', (F(1, 3),) * 3, False),
        ('three passing weights', (F(1, 3), F(1, 4), F(5, 12)), True),
        ('two simultaneous block boundaries',
         tuple(F(n, 10189) for n in (4807, 2574, 2808)), True),
        ('zero middle weight', (F(1, 2), F(0), F(1, 2)), False),
    ]
    for label, weights, expected in named_triples:
        verdict, records = global_uniform_verdict(triple, weights)
        ordered, tests = ordered_uniform_test(triple, weights)
        require(verdict == ordered == expected, f'{label}: block criterion failed')
        print(f'PASS {label}: DGMRL={verdict}; block (lhs,rhs)={tests}')
        if not verdict:
            print(f'  exact increase: {failure_witness(triple, weights, records)}')

    ordered_count = 0
    for laws in ((Uniform(0, 1), Uniform(2, 3)),
                 (Uniform(F(1, 2), 2), Uniform(3, 5)), triple,
                 (Uniform(0, 1), Uniform(2, 3), Uniform(4, 5), Uniform(6, 7))):
        for weights in weights_on_simplex(len(laws), 10):
            verdict, _ = global_uniform_verdict(laws, weights)
            ordered, _ = ordered_uniform_test(laws, weights)
            require(verdict == ordered, 'ordered-block stress mismatch')
            ordered_count += 1
    print(f'PASS exact global cell test vs ordered cutoff: {ordered_count} mixtures')

    split_count = 0
    for law in (Uniform(0, 2), lower, Uniform(F(1, 2), 2)):
        ages = [F(k, 8) for k in range(1, 17)]
        for x, y in combinations(ages, 2):
            for t in (F(1, 10), F(1), F(7, 6), F(3), F(20)):
                check_split_identities(law, x, y, F(2), F(7, 2), t)
                split_count += 1
    print(f'PASS exact split algebra/chord/necessity checks: {split_count} pairs')

    pair_count = witnesses = 0
    families = [triple,
                (Uniform(0, 2), Uniform(1, 3), Uniform(2, 5)),
                (Uniform(0, 1), Uniform(0, 3), Uniform(1, 4), Uniform(2, 6))]
    ages = tuple(F(k, 2) for k in range(1, 12))
    for laws in families:
        for x, y in combinations(ages, 2):
            for weights in weights_on_simplex(len(laws), 6):
                witnesses += check_pair_reduction(laws, weights, x, y)
                pair_count += 1
    print(f'PASS finite-age quadratic and pair reduction: {pair_count} cases; '
          f'{witnesses} negative aggregates reduced to exact pair witnesses')
    require(copositive_pair(F(1), F(4), F(-4)), 'equality copositivity failed')
    require(not copositive_pair(F(1), F(4), F(-5)), 'negative copositivity failed')
    require(copositive_pair(F(0), F(4), F(0)), 'zero diagonal equality failed')
    require(not copositive_pair(F(0), F(4), F(-1)), 'zero diagonal failure missed')
    print('PASS copositivity equality and zero-diagonal cases')

    # A zero atom in the lower law simply rescales its positive-age odds.
    zero_mass, t, mu = F(2, 5), F(3, 2), F(7, 2)
    for x in (F(1, 4), F(1), F(3, 2), F(2)):
        s, moment = lower.tails(x)
        direct = (mu + t * (1 - zero_mass) * moment) / (
            x * (1 + t * (1 - zero_mass) * s))
        effective_t = t * (1 - zero_mass)
        reduced = (mu + effective_t * moment) / (x * (1 + effective_t * s))
        require(direct == reduced, 'zero atom did not rescale positive-age odds')
    # A terminal lower atom creates a strict upward jump with surviving Y.
    x, b, t, mu = F(7, 4), F(2), F(1), F(7, 2)
    before = (mu + t * b) / (x * (1 + t))
    at_endpoint = mu / b
    require(before == F(11, 7) < F(7, 4) == at_endpoint,
            'terminal-atom upward jump was missed')
    # Unbounded density at zero is compatible with the weighted slope bound:
    # F_X(x)=sqrt(x), with ages chosen as rational squares.
    for root_x, root_y in combinations((F(k, 10) for k in range(1, 11)), 2):
        x, y = root_x**2, root_y**2
        require(x * (root_y - root_x) <= F(1, 2) * (y - x),
                'weighted slope bound failed for sqrt CDF')
    print('PASS zero-atom odds, terminal-atom jump, and weighted-slope boundary checks')
    print('ALL CHECKS PASSED (exact rational arithmetic; no Lean execution)')


if __name__ == '__main__':
    try:
        main()
    except CheckFailure as error:
        print(f'CHECK FAILED: {error}', file=sys.stderr)
        sys.exit(1)
