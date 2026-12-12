#!/usr/bin/env python3
"""Exact finite checks for a lower-median weighted-voting example.

Run with Python 3 and the standard library. Every numerical comparison uses
Fraction or integers. Validation remains active under python -O.
Finite checks do not prove a continuous-distribution or asymptotic claim.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial


ETA = F(1, 1024)


class Checks:
    def __init__(self):
        self.count = 0
        self.controls = 0

    def require(self, condition, message):
        self.count += 1
        if not condition:
            raise RuntimeError(message)

    def equal(self, actual, expected, message):
        self.require(actual == expected, message + ": " + str((actual, expected)))

    def reject(self, function, message):
        try:
            function()
        except ValueError:
            self.require(True, message)
            return
        self.require(False, message)

    def catch(self, correct, incorrect, message):
        self.require(correct != incorrect, message)
        self.controls += 1


def multiply(a, b):
    result = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return tuple(result)


def linear_power(a, b, power):
    return tuple(F(comb(power, j)) * a ** (power - j) * b ** j
                 for j in range(power + 1))


def evaluate(poly, x):
    value = F(0)
    for coefficient in reversed(poly):
        value = value * x + coefficient
    return value


def primitive(poly):
    return (F(0),) + tuple(c / (i + 1) for i, c in enumerate(poly))


def integral(poly, a=F(0), b=F(1)):
    anti = primitive(poly)
    return evaluate(anti, b) - evaluate(anti, a)


def derivative(poly):
    return tuple(i * c for i, c in enumerate(poly) if i) or (F(0),)


class Density:
    """Normalized (q-a)^power (b-q)^power on [a,b], zero outside.

    With a=0,b=1 this is a polynomial smooth on [0,1]. With interior
    endpoints its extension is C^(power-1), not a C-infinity bump.
    """

    def __init__(self, a, b, power):
        a, b = F(a), F(b)
        if not (0 <= a < b <= 1) or power < 2:
            raise ValueError("Invalid density parameters")
        poly = multiply(linear_power(-a, F(1), power),
                        linear_power(b, F(-1), power))
        mass = integral(poly, a, b)
        self.a, self.b = a, b
        self.poly = tuple(c / mass for c in poly)
        self.anti = primitive(self.poly)

    def mass(self, left, right):
        if right < left:
            raise ValueError("Reversed integration interval")
        left, right = max(left, self.a), min(right, self.b)
        if right <= left:
            return F(0)
        return evaluate(self.anti, right) - evaluate(self.anti, left)


def normalize(raw):
    raw = tuple(F(x) for x in raw)
    if not raw or any(x < 0 for x in raw) or sum(raw) == 0:
        raise ValueError("Weights must be nonnegative with positive total")
    total = sum(raw)
    return tuple(x / total for x in raw)


def permutation_distributions(weights):
    """Keep every label, including distinct labels with identical weights."""
    n = len(weights)
    counts = [Counter() for _ in weights]
    for order in permutations(range(n)):
        left = F(0)
        for label in order:
            right = left + weights[label]
            counts[label][left, right] += 1
            left = right
    return [{interval: F(count, factorial(n)) for interval, count in row.items()}
            for row in counts]


def predecessor_terms(weights, label):
    n = len(weights)
    others = tuple(i for i in range(n) if i != label)
    terms = []
    for size in range(n):
        probability = F(factorial(size) * factorial(n - 1 - size), factorial(n))
        for subset in combinations(others, size):
            left = sum((weights[i] for i in subset), F(0))
            terms.append((left, left + weights[label], size, probability))
    return terms


def predecessor_distribution(terms):
    result = defaultdict(F)
    for left, right, _, probability in terms:
        result[left, right] += probability
    return dict(result)


def pivot(histogram, quota):
    return sum((probability for (left, right), probability in histogram.items()
                if left < quota <= right), F(0))


def integrated_intervals(histogram, density):
    return sum((probability * density.mass(left, right)
                for (left, right), probability in histogram.items()), F(0))


def integrated_cells(histogram, density):
    """Independently integrate the step function between all quota breaks."""
    breaks = sorted({F(0), F(1), density.a, density.b}
                    | {x for interval in histogram for x in interval})
    return sum((pivot(histogram, (a + b) / 2) * density.mass(a, b)
                for a, b in zip(breaks, breaks[1:])), F(0))


def integrated_arrival(terms, n, density):
    """Expand the conditional expectation as a polynomial in arrival time."""
    poly = [F(0)] * n
    for left, right, size, _ in terms:
        quota_mass = density.mass(left, right)
        for j in range(n - size):
            poly[size + j] += quota_mass * comb(n - 1 - size, j) * (-1) ** j
    return integral(poly)


def beta_integral(a, b):
    # Integrate t^a (1-t)^b by binomial expansion, independently of factorials.
    return sum((F((-1) ** j * comb(b, j), a + j + 1)
                for j in range(b + 1)), F(0))


def survival_polynomial(n, k):
    if n < 1 or not 1 <= k <= n:
        raise ValueError("Invalid order-statistic rank")
    result = [F(0)] * (n + 1)
    for j in range(k):
        term = multiply(linear_power(F(0), F(1), j),
                        linear_power(F(1), F(-1), n - j))
        for degree, coefficient in enumerate(term):
            result[degree] += comb(n, j) * coefficient
    return tuple(result)


def survival_moment(poly, power):
    if power < 1:
        raise ValueError("Moment power must be positive")
    return sum((power * coefficient / (degree + power)
                for degree, coefficient in enumerate(poly)), F(0))


def signed_values(n, z, y, eta=ETA):
    if n < 2 or n % 2 or not (0 <= z <= 1 and 0 <= y <= 1 and 0 <= eta <= 1):
        raise ValueError("Invalid signed-bound parameters")
    z, y, eta = F(z), F(y), F(eta)
    x, a, mu = 1 + eta * z, 1 + eta * y, 1 + eta / 2
    m = (x + mu) / 2
    w = x / (n * a)
    direct = n * n * (w + w * w - w / n - x / (n * m))
    factored = n * (m - a) * x / (a * m) + (x - a) * x / (a * a)
    linear = (n * (m - a) + x - a) / mu
    correction = 6 * (n + 1) * eta * eta * ((z - F(1, 2)) ** 2
                                          + (y - F(1, 2)) ** 2)
    return direct, factored, linear + correction, (x, a, mu, m)


def check_electorates(check, densities):
    cases = [
        (1,), (0, 1), (1, 2), (1, 1, 1, 1), (0, 1, 2, 2, 3),
        tuple(1 + ETA * y for y in (F(0), F(1, 5), F(2, 3), F(1))),
        tuple(1 + ETA * y for y in (F(0), F(1, 7), F(2, 5), F(1, 2), F(3, 4), F(1))),
        (0, 1, 1, 2, 2, 3, 3),
    ]
    integrations = 0
    for raw in cases:
        weights = normalize(raw)
        n = len(weights)
        check.require(max(weights) <= F(2, n), "Electorate exceeds weight hypothesis")
        histograms = permutation_distributions(weights)
        quotas = {F(0), F(1), F(-1, 7), F(8, 7)}
        endpoints = sorted({x for row in histograms for interval in row for x in interval})
        quotas.update(endpoints)
        quotas.update((a + b) / 2 for a, b in zip(endpoints, endpoints[1:]))
        for label, histogram in enumerate(histograms):
            terms = predecessor_terms(weights, label)
            weighted_sets = predecessor_distribution(terms)
            check.equal(histogram, weighted_sets, "Permutation/set distribution")
            check.equal(sum(histogram.values()), F(1), "Predecessor probability mass")
            for quota in sorted(quotas):
                check.equal(pivot(histogram, quota), pivot(weighted_sets, quota), "Quota pivot")
            for density in densities:
                exact = integrated_intervals(histogram, density)
                check.equal(exact, integrated_cells(weighted_sets, density), "Quota cells")
                check.equal(exact, integrated_arrival(terms, n, density), "Arrival polynomial")
                check.require(0 <= exact <= 1, "Integrated probability range")
                integrations += 1
            for t in (F(0), F(1, 7), F(1, 2), F(6, 7), F(1)):
                moments = [F(0)] * 5
                for left, _, size, _ in terms:
                    probability = t ** size * (1 - t) ** (n - 1 - size)
                    z = left - t * (1 - weights[label])
                    for power in range(5):
                        moments[power] += probability * z ** power
                q = sum(w * w for w in weights)
                check.equal(moments[0], F(1), "Conditional mass")
                check.equal(moments[1], F(0), "Centered first moment")
                check.equal(moments[2], t * (1 - t) * (q - weights[label] ** 2), "Variance")
                check.require(moments[4] <= 3 * q * q, "Fourth-moment bound")
        for quota in sorted(quotas):
            check.equal(sum(pivot(row, quota) for row in histograms),
                        F(1) if 0 < quota <= 1 else F(0), "Unique pivot")
        for density in densities:
            check.equal(sum(integrated_intervals(row, density) for row in histograms),
                        F(1), "Integrated unique pivot")
    return len(cases), sum(len(case) for case in cases), integrations


def check_medians(check):
    sizes = (2, 4, 6, 8, 10, 16, 24, 32)
    for n in sizes:
        for k in sorted({1, n // 2, n}):
            survival = survival_polynomial(n, k)
            check.equal(evaluate(survival, F(0)), F(1), "Survival at zero")
            check.equal(evaluate(survival, F(1)), F(0), "Survival at one")
            for power in range(1, 5):
                expected = F(1)
                for j in range(power):
                    expected *= F(k + j, n + 1 + j)
                check.equal(survival_moment(survival, power), expected, "Order-statistic moment")
        k = n // 2
        survival = survival_polynomial(n, k)
        mean = survival_moment(survival, 1)
        second = survival_moment(survival, 2)
        check.equal(mean, F(k, n + 1), "Lower-median mean")
        check.equal(second - mean + F(1, 4), F(1, 4 * (n + 1)), "Centered median moment")
        upper_mean = survival_moment(survival_polynomial(n, k + 1), 1)
        check.catch(mean, upper_mean, "Inclusive survival sum must be detected")
        check.catch(mean, F(k, n), "Wrong median denominator must be detected")

        mu = 1 + ETA / 2
        first = ETA * (n * (mean / 2 - F(1, 4)) + mean - F(1, 2)) / mu
        check.equal(first, -ETA * F(n + 2, 4 * (n + 1)) / mu, "Expected linear bias")
        check.require(first <= -ETA / 16, "Negative linear bias bound")
        median_centered = second - mean + F(1, 4)
        exact_correction = 6 * (n + 1) * ETA ** 2 * (median_centered + F(1, 12 * n))
        coarse_correction = 6 * (n + 1) * ETA ** 2 * (median_centered + F(1, n))
        check.require(exact_correction <= coarse_correction <= 24 * ETA ** 2,
                      "Expected correction bound")
        check.require(first + coarse_correction <= -ETA / 32, "Expected signed bound")
    return len(sizes)


def check_signed_bound(check):
    points = (F(0), F(1, 17), F(1, 4), F(1, 2), F(2, 3), F(16, 17), F(1))
    total = 0
    for n, eta, z, y in product((2, 4, 10, 1000000), (F(0), ETA, F(1, 16), F(1)), points, points):
        direct, factored, upper, parameters = signed_values(n, z, y, eta)
        check.equal(direct, factored, "Signed expression factorization")
        check.require(direct <= upper, "Deterministic signed bound (2)")
        x, a, mu, m = parameters
        radius = abs(z - F(1, 2)) + abs(y - F(1, 2))
        for b in (a, m):
            check.equal(x / (a * b) - 1 / mu,
                        (x - a) / (a * b) + (mu - b) / (b * mu), "Denominator identity")
            check.require(abs(x / (a * b) - 1 / mu) <= 2 * eta * radius,
                          "Denominator error bound")
        total += 1
    return total


def check_finite_grid(check, density):
    """A finite discrete law, deliberately distinct from a continuous uniform."""
    grid = (F(0), F(1, 3), F(2, 3), F(1))
    rows = []
    for n in (2, 4, 6):
        mass = mean_y = mean_z = expected_d = expected_upper = bias = F(0)
        for sample in combinations_with_replacement(grid, n):
            multiplicity = factorial(n)
            for count in Counter(sample).values():
                multiplicity //= factorial(count)
            probability = F(multiplicity, len(grid) ** n)
            z, y = sample[n // 2 - 1], sum(sample, F(0)) / n
            d, factored, upper, parameters = signed_values(n, z, y)
            check.equal(d, factored, "Finite-sample factorization")
            check.require(d <= upper, "Finite-sample signed bound")
            x, _, _, m = parameters
            weights = normalize(1 + ETA * value for value in sample)
            terms = predecessor_terms(weights, n // 2 - 1)
            tested = integrated_arrival(terms, n, density)
            check.equal(tested, integrated_intervals(predecessor_distribution(terms), density),
                        "Finite-grid integrated pivot")
            mass += probability
            mean_y += probability * y
            mean_z += probability * z
            expected_d += probability * d
            expected_upper += probability * upper
            bias += probability * n * n * (tested - x / (n * m))
        check.equal(mass, F(1), "Multinomial mass")
        check.equal(mean_y, F(1, 2), "Finite-grid sample mean")
        check.require(mean_z < F(1, 2), "Finite-grid lower-median direction")
        check.require(expected_d <= expected_upper, "Finite-grid expected signed bound")
        rows.append((n, "negative" if bias < 0 else "positive" if bias > 0 else "zero"))
    return rows


def main():
    check = Checks()
    densities = (Density(0, 1, 2), Density(F(1, 4), F(3, 4), 4))
    for density in densities:
        check.equal(density.mass(F(0), F(1)), F(1), "Density normalization")
        check.equal(integral(multiply((F(1, 2), F(-1)), derivative(density.poly)),
                             density.a, density.b), F(1), "First integration by parts")
        check.equal(integral(multiply((F(0), F(1, 2), F(-1, 2)),
                                      derivative(derivative(density.poly))),
                             density.a, density.b), F(-1), "Second integration by parts")
    for a, b in product(range(13), repeat=2):
        check.equal(beta_integral(a, b), F(factorial(a) * factorial(b), factorial(a + b + 1)),
                    "Beta integral")

    cases, labels, integrations = check_electorates(check, densities)
    median_sizes = check_medians(check)
    signed_inputs = check_signed_bound(check)
    finite_rows = check_finite_grid(check, densities[0])

    histogram = permutation_distributions(normalize((1, 2)))[0]
    correct = pivot(histogram, F(1, 3))
    integrated = integrated_intervals(histogram, densities[0])
    check.equal(integrated, F(17, 81), "Known polynomial quota integral")
    w, q = F(1, 3), F(5, 9)
    check.equal(integrated - (w + w * w - w * q), F(-4, 81), "Known finite residual in (1)")
    wrong_left = sum((p for (a, b), p in histogram.items() if a <= 0 <= b), F(0))
    wrong_right = sum((p for (a, b), p in histogram.items() if a < F(1, 3) < b), F(0))
    check.equal(correct, F(1, 2), "Exact quota endpoint example")
    check.catch(pivot(histogram, F(0)), wrong_left, "Closed left endpoint must be detected")
    check.catch(correct, wrong_right, "Open right endpoint must be detected")
    zero_histogram = permutation_distributions(normalize((0, 1)))[0]
    wrong_zero = sum((p for (a, b), p in zero_histogram.items() if a <= 0 <= b), F(0))
    check.catch(pivot(zero_histogram, F(0)), wrong_zero, "Zero-weight false pivot must be detected")
    wrong_coefficient = F(factorial(1) * factorial(2), factorial(5))
    check.catch(beta_integral(1, 2), wrong_coefficient, "Wrong beta denominator must be detected")

    for invalid in ((), (0, 0), (-1, 2)):
        check.reject(lambda values=invalid: normalize(values), "Invalid weights must be rejected")
    for n, k in ((0, 1), (2, 0), (2, 3)):
        check.reject(lambda n=n, k=k: survival_polynomial(n, k), "Invalid median rank")
    check.reject(lambda: signed_values(3, F(1, 2), F(1, 2)), "Odd signed-bound sample size")

    print("PASS: exact arithmetic; validation is independent of optimization flags.")
    print("Electorates: %d; labels: %d; quota-density integrals: %d." % (cases, labels, integrations))
    print("Beta integrals: 169; median sample sizes: %d; signed-bound inputs: %d."
          % (median_sizes, signed_inputs))
    print("Finite four-point laws: " + "; ".join("n=%d integrated bias %s" % row for row in finite_rows) + ".")
    print("Negative controls caught: %d; exact checks: %d." % (check.controls, check.count))
    print("Finite checks do not prove the continuous-uniform or asymptotic result.")


if __name__ == "__main__":
    main()
