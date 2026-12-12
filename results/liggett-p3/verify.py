"""Check the sextic certificate with integers only. Run with Python 3."""
from itertools import product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    # Coefficients in increasing order of degree.
    factors = ((100, -1, 100), (60, 39, 50), (65, 106, 50))
    c = (390000, 885600, 1419505, 1604116, 1281150, 722500, 250000)
    expanded = [0] * 7
    for i, j, k in product(range(3), repeat=3):
        expanded[i + j + k] += factors[0][i] * factors[1][j] * factors[2][k]
    require(tuple(expanded) == c, "coefficient mismatch")
    require(min(c) > 0, "nonpositive coefficient")
    gaps = [4 * a * d - b * b for a, b, d in factors]
    require(all(d > 0 for _, _, d in factors) and min(gaps) > 0,
            "a quadratic might have a real root")
    require(min(factors[0]) < 0 < max(factors[0]), "missing mixed signs")
    require(99**2 - 2 * 70**2 == 1, "invalid upper bound for sqrt(2)")
    margins = []
    for i in range(1, 6):
        neighbors = c[i - 1] * c[i + 1]
        require(c[i]**4 > 2 * neighbors**2, f"ratio failed at {i}")
        margins.append(70 * c[i]**2 - 99 * neighbors)
    require(min(margins) > 0, "rational margin failed")
    print("Coefficients", *expanded)
    print("Negative discriminants, with signs reversed", *gaps)
    print("Margins", *margins)


if __name__ == "__main__":
    main()
