"""Exact, independent cross-checks of the Bernstein positivity argument.

Python standard library only. Run with python -B positive.py. No network or writes.
"""
from fractions import Fraction as F
from math import comb, factorial
from itertools import product
import json


def bernoulli_numbers(limit):
    # B_1=-1/2 convention, from sum_{k=0}^{m} C(m+1,k) B_k=0.
    values = [F(1)]
    for m in range(1, limit + 1):
        values.append(-sum(F(comb(m + 1, k)) * values[k]
                           for k in range(m)) / (m + 1))
    return values


def from_numbers(n, numbers):
    # Monomial-to-Bernstein transform of B_n(x)/n!.
    return [sum(F(comb(k, j)) * numbers[n - j]
                for j in range(k + 1)) / factorial(n)
            for k in range(n + 1)]


def primitive_coefficients(previous):
    n = len(previous)
    prefixes = [F(0)]
    for value in previous:
        prefixes.append(prefixes[-1] + value / n)
    average = sum(prefixes) / (n + 1)
    return [v - average for v in prefixes]


def to_power(coefficients):
    n = len(coefficients) - 1
    result = [F(0)] * (n + 1)
    for k, a in enumerate(coefficients):
        for j in range(n - k + 1):
            result[k + j] += a * comb(n, k) * comb(n - k, j) * (-1)**j
    return result


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def check():
    numbers = bernoulli_numbers(128)
    require(numbers[:7] == [F(1), F(-1, 2), F(1, 6), F(0),
                            F(-1, 30), F(0), F(1, 42)], "Bernoulli convention")
    current = [F(1)]
    samples = {}
    for n in range(1, 129):
        current = primitive_coefficients(current)
        independent = from_numbers(n, numbers)
        require(current == independent, f"two constructions disagree at n={n}")
        require(sum(current) == 0, f"zero mean n={n}")
        require(max(map(abs, current)) <= F(1, 2**n), f"norm n={n}")
        density = [1 - 2**n * a for a in current]
        if n == 1:
            require(density == [F(2), F(0)], "n=1 endpoint exception")
        else:
            require(all(F(2, 3) <= a <= F(5, 3) for a in density),
                    f"strict quantitative positivity n={n}")
        require(sum(a / (n + 1) for a in density) == 1, "mixture normalization")
        if n <= 24:
            expected_power = [F(comb(n, j)) * numbers[n-j] / factorial(n)
                              for j in range(n+1)]
            require(to_power(current) == expected_power, f"polynomial identity n={n}")
        if n <= 8:
            samples[str(n)] = {"min_density_coefficient": str(min(density)),
                               "max_abs_b_coefficient": str(max(map(abs, current)))}

    # Exhaust all vertices of the adjacent-difference cube for n<=12.
    # The primitive is linear, so convexity extends these finite checks to that
    # cube at each tested n. The written proof handles every n.
    cube_vertices = 0
    for n in range(1, 13):
        for signs in product((-1, 1), repeat=n):
            q = primitive_coefficients([F(s) for s in signs])
            require(sum(q) == 0, "lemma mean")
            require(max(map(abs, q)) <= F(1, 2), "lemma norm")
            cube_vertices += 1
        for k in range(n+1):
            exact = sum(abs(k-j) for j in range(n+1))
            require(2*exact == n*(n+1)-2*k*(n-k), "distance sum identity")
            require(2*exact <= n*(n+1), "distance sum bound")

    # Reject a deliberately perturbed coefficient; a checker that merely
    # checks positivity would miss an incorrect claimed polynomial identity.
    a = from_numbers(4, numbers)
    a[2] += F(1, 100)
    require(to_power(a) != [F(comb(4,j))*numbers[4-j]/factorial(4)
                           for j in range(5)], "mutation was not detected")
    print(json.dumps({"status": "PASS", "exact_coefficient_degrees": 128,
                      "polynomial_reconstructions": 24,
                      "lemma_cube_vertices": cube_vertices,
                      "samples": samples}, indent=2))


if __name__ == "__main__":
    check()
