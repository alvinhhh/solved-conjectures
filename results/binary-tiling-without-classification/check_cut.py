"""Test the two representatives of AFFINE.md using every 3- and 5-space."""

from collections import Counter
from itertools import combinations, product


def require(ok, *details):
    if not ok:
        raise ValueError(details)


def span(basis):
    points = [0]
    for row in basis:
        points += [p ^ row for p in points]
    return points


def spaces(k):
    """One row-reduced basis per k-space, using the leftmost bit as pivot."""
    for pivots in combinations(range(8), k):
        choices = []
        for p in pivots:
            free = [1 << j for j in range(p + 1, 8) if j not in pivots]
            choices.append([x | (1 << p) for x in span(free)])
        for basis in product(*choices):
            yield span(basis)


def representative_one():
    # Quotient coordinates are 0, six basis vectors, and their sum.
    circuit = [0, 1, 2, 4, 8, 16, 32, 63]
    points = {u | (v << 6) for u in circuit for v in range(4)}
    # Coordinate positions on the circuit, including 0 and 63.
    # Each low unit word evaluates on one basis vector and on 63.
    common = {0, 1, 2, 4, 8, 16, 32, 63}
    return points, common


def representative_two():
    # Pack (x,z,u) as a bit, a nibble, then three bits, low to high.
    normals = [1, 2, 4, 8, 15]
    labels = [15 ^ v for v in normals[:4]] + [15]
    tetrahedron = [0, 1, 2, 4]
    points = {u << 5 for u in range(8)}
    points |= {1 | (z << 1) | (u << 5)
               for z in labels for u in tetrahedron}
    points |= {1 | ((7 ^ u) << 5) for u in tetrahedron}
    common = {0, 1, 33} | {32 | (y << 1) for y in normals}
    return points, common


def main():
    required = [Counter({16: 28, 32: 1, 0: 227}),
                Counter({16: 16, 8: 48, 32: 1, 0: 191})]
    supports = []
    complements = []
    for (points, common), expected in zip(
            [representative_one(), representative_two()], required):
        require(len(points) == 32 and len(common) == 8, points, common)
        magnitudes = [abs(sum((-1) ** ((x & y).bit_count() % 2)
                              for x in points)) for y in range(256)]
        require(Counter(magnitudes) == expected, Counter(magnitudes))
        support = {f for f, w in enumerate(magnitudes) if w}
        require({x ^ y for x in common for y in common} <= support, common)
        supports.append(support)
        complements.append(common)
    count = 0
    for plane in spaces(3):
        count += 1
        for supported in supports:
            require(not supported.issuperset(plane), plane)
    require(count == 97155, count)
    covered = [set(), set()]
    partners = [0, 0]
    count = 0
    for space in spaces(5):
        count += 1
        for j, supported in enumerate(supports):
            if supported.isdisjoint(space[1:]):
                partners[j] += 1
                covered[j].update(space[1:])
                require(len({x ^ y for x in space
                             for y in complements[j]}) == 256, j, space)
    require(count == 97155, count)
    require(partners == [1920, 120], partners)
    for j in range(2):
        require(covered[j] == set(range(256)) - supports[j], j)
        print("type", j + 1, "linear partners", partners[j],
              "covered nonzero frequencies", len(covered[j]))
    print(count, "spaces in each dimension checked")


if __name__ == "__main__":
    main()
