"""Exact tests at the three midpoints for integer side lengths and powers."""

from math import isqrt


def check_midpoint(sides, i, n):
    # Scale all lengths by two. The sole radical is twice the median.
    a, b, c = sides
    opposite = sides[i]
    twice_median_sq = 2 * sum(s * s for s in sides) - 3 * opposite ** 2
    if twice_median_sq <= 0:
        raise ArithmeticError(sides)
    for mask in range(1, 8):
        # Indicator weights for the seven nonempty subsets of vertices.
        x, y, z = weights = tuple((mask >> j) & 1 for j in range(3))
        bound = max(x, y) * (b + c) ** n + max(y, z) * (2 * a) ** n
        rest = bound - (sum(weights) - weights[i]) * opposite ** n
        if rest <= 0 or rest * rest <= weights[i] * twice_median_sq ** n:
            raise ArithmeticError((sides, i, n, mask))


def main():
    count = 0
    for a in range(1, 33):
        for b in range(1, a + 1):
            for c in range(1, b + 1):
                if a >= b + c:
                    continue
                count += 1
                for i in range(3):
                    for n in range(1, 7):
                        check_midpoint((a, b, c), i, n)
    print(count, "triangles,", count * 3 * 6 * 7, "exact midpoint comparisons")

    # A, B, C and P in twentieths of a unit. The disk test holds,
    # but unit weights fail at the first power.
    vertices = ((0, 0), (60, 0), (0, 80))
    x, y = 1, 69
    sq = [(x - u) ** 2 + (y - v) ** 2 for u, v in vertices]
    if not (x > 0 and y > 0 and 4 * x + 3 * y < 240):
        raise ArithmeticError("point outside the open triangle")
    if not (sq[0] < 70 ** 2 and sum(sq) < 70 ** 2 + 100 ** 2):
        raise ArithmeticError("disk or squared sum")
    if sum(isqrt(100 * q) for q in sq) <= 10 * (70 + 100):
        raise ArithmeticError("linear obstruction")
    print("Verified the separation in the 3-4-5 triangle")


if __name__ == "__main__":
    main()
