"""Independently count the normalized sets in DUAL.md by their differences."""

from itertools import combinations


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def representatives():
    circuit = (0, 1, 2, 4, 8, 16, 32, 63)
    yield "circuit", {x | (k << 6) for x in circuit for k in range(4)}

    tetrahedron = (0, 1, 2, 4)
    small = {u << 5 for u in range(8)}
    large = {1 | (z << 1) | (u << 5)
             for z in (14, 13, 11, 7, 15) for u in tetrahedron}
    large.update(1 | ((u ^ 7) << 5) for u in tetrahedron)
    yield "tetrahedron", small | large

    yield "split", {i | (x << (1 + 2 * i)) | (z << 5) | (((x == 3) ^ (z == 3)) << 7)
                    for i in range(2) for x in range(4) for z in range(4)}


def cliques(allowed):
    """All eight-sets containing zero whose nonzero differences are allowed."""
    neighbors = {x: sum(1 << y for y in allowed if x ^ y in allowed)
                 for x in allowed}

    def extend(points, options):
        need = 8 - len(points)
        if not need:
            yield points
            return
        while options.bit_count() >= need:
            bit = options & -options
            options ^= bit
            p = bit.bit_length() - 1
            yield from extend(points + (p,), options & neighbors[p])

    yield from extend((0,), sum(1 << x for x in allowed))


def linear(points):
    return all(x ^ y in points for x, y in combinations(points[1:], 2))


def main():
    expected = {"circuit": (491520, 1920, 8),
                "tetrahedron": (120, 120, 32),
                "split": (408, 120, 32)}
    for name, points in representatives():
        require(len(points) == 32, name)
        allowed = set(range(256)) - {a ^ b for a in points for b in points}
        count = subspaces = 0
        for complement in cliques(allowed):
            count += 1
            subspaces += linear(complement)
        support = {x for x in range(1, 256)
                   if sum((x & y).bit_count() & 1 for y in points) != 16}
        spectra = list(cliques(support))
        require(not any(map(linear, spectra)), name)
        obtained = count, subspaces, len(spectra)
        require(obtained == expected[name], (name, obtained))
        print(name, count, "normalized complements,", subspaces,
              "linear,", len(spectra), "normalized shared spectra")


if __name__ == "__main__":
    main()
