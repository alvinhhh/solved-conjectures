"""Exact tests for the two volumes, including an independent polygon calculation."""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod


def require(left, right, context):
    if left != right:
        raise ArithmeticError(f"{context}: {left} != {right}")


def jacobi(a, b, t, limit):
    """Three-term recurrence, evaluated from P_0 and P_1."""
    s = a + b
    values = [Q(1), (a - b + (s + 2) * t) / 2]
    for n in range(2, limit + 1):
        h = 2 * n + s
        first = (h - 1) * (h * (h - 2) * t + a**2 - b**2)
        second = 2 * (n + a - 1) * (n + b - 1) * h
        denominator = 2 * n * (n + s) * (h - 2)
        values.append((first * values[-1] - second * values[-2]) / denominator)
    return values


def area(vertices):
    pairs = zip(vertices, vertices[1:] + vertices[:1])
    return sum(x * w - y * z for (x, y), (z, w) in pairs) / 2


def polygons(a, b, u, v):
    """Vertices in counterclockwise order, allowing coincidences when v = 0."""
    p, q = u / (1 + b), v / (1 + a)
    d, e = u / (2 + b), v / (2 + a)
    signed = [(p, 0), (d, d), (0, p), (-q, p), (-q, 0), (-e, -e), (0, -q), (p, -q)]
    r, s = v * (2 + b) / (1 + a), v * (1 + b) / (2 + a)
    convex = [(0, 0), (r + u, 0), (r, u), (0, s + u)]
    return area(signed), area(convex)


def check(a, b, t, limit):
    u, v = (t + 1) / 2, (t - 1) / 2
    rise_a, rise_b = [Q(1)], [Q(1)]
    for k in range(1, limit + 1):
        rise_a.append(rise_a[-1] * (k + a))
        rise_b.append(rise_b[-1] * (k + b))
    volumes = []
    for n, polynomial in enumerate(jacobi(a, b, t, limit)):
        label = n, a, b, t
        signed = sum(comb(n, k) * v**k * u**(n-k) / (rise_a[k] * rise_b[n-k])
                     for k in range(n + 1))
        volumes.append(signed)
        require(rise_a[n] * rise_b[n] * signed / factorial(n), polynomial, label)
        scales = [(n + b + 1 - i) / (a + i) for i in range(1, n + 1)]
        convex = sum(prod(scales[:k]) * v**k * u**(n-k)
                     / (factorial(k) * factorial(n-k)) for k in range(n + 1))
        require(rise_a[n] * convex, polynomial, label)
        if n == 2:
            require(polygons(a, b, u, v), (signed, convex), label)
        if a == b == 0 and n >= 2:
            require(n*n * signed, (2*n - 1)*t*volumes[-2] - volumes[-3], label)
    if a == b and abs(a) == Q(1, 2):
        first_kind = a < 0
        values = [Q(1), t if first_kind else 2*t]
        for n in range(2, limit + 1):
            values.append(2*t*values[-1] - values[-2])
        for n, value in enumerate(values):
            multiplier = 1 if first_kind else n + 1
            require(multiplier * rise_a[n] * volumes[n], value, (n, a, t))


def main():
    parameters = list(map(Q, ["-9/10", "-1/2", "-1/7", "0", "1/2", "3", "10/3"]))
    arguments = list(map(Q, ["1", "1001/1000", "5/4", "2", "11/3"]))
    limit = 10
    for a, b, t in product(parameters, parameters, arguments):
        check(a, b, t, limit)
    cases = len(parameters)**2 * len(arguments)
    print(f"Verified both formulas at {cases*(limit+1)} rational inputs.")
    print(f"Checked {cases} polygon pairs, the Legendre recurrence and both Chebyshev families.")


if __name__ == "__main__":
    main()
