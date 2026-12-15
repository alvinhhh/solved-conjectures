"""Exact examples for the boundary range. Standard library, Python 3.8+.

The projection has outer vertices e_1,...,e_(d-1), -sum e_i and center 0.
A lattice point upstairs is specified by projected coordinates and a height.
Recover volume by finite differences of the Ehrhart function, and internal
points by reciprocity. This only tests examples, not the lifting theorem.
"""

from functools import lru_cache
from itertools import product
from math import comb


def check(condition, record):
    if not condition:
        raise ArithmeticError(record)


@lru_cache(None)
def projections(d, k):
    # Nonnegative weights of the k-fold base simplex sum to k.
    # Subtract the least from all d weights. The differences are
    # integers, since the projected coordinates are the first d-1
    # weights minus the last. Conversely these data recover the point.
    def visit(t, remaining):
        if len(t) == d:
            if min(t) == 0:
                yield t, remaining
            return
        for i in range(remaining + 1):
            yield from visit(t + (i,), remaining - i)

    return tuple(visit((), k))


def height_bounds(d, outer, center, point):
    # Use integer numerators over d. At a fixed projection the
    # coefficient of the center varies from zero to 'unused'.
    # Both height bounds are affine in this coefficient.
    weights, unused = point
    result = []
    for side, select in enumerate((min, max)):
        row = tuple(interval[side] for interval in outer)
        fixed = sum(w * y for w, y in zip(weights, row))
        result.append(d * fixed + unused * select(sum(row), d * center[side]))
    return result


def ehrhart(outer, center, k):
    d = len(outer)
    total = 0
    for point in projections(d, k):
        low, high = height_bounds(d, outer, center, point)
        total += high // d + (-low) // d + 1
    return total


def verify(d, c, b, outer, center):
    e = [ehrhart(outer, center, k) for k in range(d + 1)]
    volume = sum((-1)**(d-k) * comb(d, k) * y for k, y in enumerate(e))
    # L(-1) by degree-d interpolation on 0,...,d.
    interior = sum((-1)**(d+k) * comb(d+1, k+1) * y for k, y in enumerate(e))
    boundary = e[1] - interior
    value = (boundary, interior, volume)
    check(value == (b, c, d*c+(d-1)*b-d*d+2), (outer, center, e, value))


def main():
    examples = 0
    for d, c in product(range(3, 8), range(2, 7)):
        for b in range(d+1, d*c+2*d+3):
            if b == d+1:
                outer = [(-1, -1)] + [(0, 0)] * (d-1)
                center = (0, c)
            else:
                outer = [(0, b-d-2)] + [(0, 0)] * (d-1)
                center = (0, c+1)
            verify(d, c, b, outer, center)
            examples += 1
    # The extremal boundary count allows distinct outer lengths.
    verify(3, 2, 14, [(0, 0), (0, 3), (0, 6)], (0, 3))
    print("Verified", examples, "triplets and one further extremal example.")


if __name__ == "__main__":
    main()
