"""Independent small checks for decide.py. Run with python3 -B or python3 -OB."""

from itertools import product

from decide import decide


def direct(table):
    """Search directly for distinct columns giving distinct products."""
    def extend(i, columns, products):
        if i == len(table):
            return True
        for j, z in enumerate(table[i]):
            if j not in columns and z not in products:
                if extend(i + 1, columns | {j}, products | {z}):
                    return True
        return False

    return extend(0, set(), set())


def check(table, expected):
    result = decide(table)
    if result is not expected:
        raise RuntimeError(f"expected {expected}, got {result} for {table}")


def exhaustive():
    for n, count in [(1, 1), (2, 8), (3, 113)]:
        elements = range(n)
        tested = 0
        for entries in product(elements, repeat=n * n):
            table = [entries[i:i + n] for i in range(0, n * n, n)]
            if all(table[table[x][y]][z] == table[x][table[y][z]]
                   for x, y, z in product(elements, repeat=3)):
                check(table, direct(table))
                tested += 1
        if tested != count:
            raise RuntimeError(f"found {tested} labelled semigroups of order {n}")


def cyclic(n):
    return [[(x + y) % n for y in range(n)] for x in range(n)]


def rees(group, P, zero=True):
    """Construct a table from the multiplication rule, numbering zero last."""
    points = list(product(range(len(P[0])), range(len(group)), range(len(P))))
    if zero:
        points.append(None)
    index = {x: i for i, x in enumerate(points)}

    def multiply(x, y):
        if x is None or y is None:
            return None
        i, g, a = x
        j, h, b = y
        p = P[a][j]
        return None if p is None else (i, group[group[g][p]][h], b)

    return [[index[multiply(x, y)] for y in points] for x in points]


def replace_zero(table, n):
    """Replace the last (absorbing) element by C_n, identifying it with 1_G."""
    start = len(table) - 1
    points = range(start + n)

    def multiply(x, y):
        if max(x, y) < start:
            return table[x][y]
        if min(x, y) < start:
            return max(x, y)
        return start + (x + y - 2 * start) % n

    return [[multiply(x, y) for y in points] for x in points]


def small_examples():
    # All 2 by 2 sandwich matrices over C2 with an extra zero, including
    # empty rows and columns. Every resulting table has order nine.
    for a, b, c, d in product((None, 0, 1), repeat=4):
        table = rees(cyclic(2), [[a, b], [c, d]])
        check(table, direct(table))

    # Check both orders of a successful and a failing principal factor.
    for lower, upper in [(2, 3), (3, 2), (3, 3)]:
        table = replace_zero(rees(cyclic(upper), [[0]]), lower)
        check(table, direct(table))

    klein = [[x ^ y for y in range(4)] for x in range(4)]
    for table in [klein, cyclic(4), cyclic(5), cyclic(6),
                  rees(cyclic(1), [[0, 0, None], [0, None, 0]]),
                  rees(cyclic(1), [[0, None, None], [0, 0, 0]])]:
        check(table, direct(table))


def cycle_examples():
    # A six-cycle with diagonal label sum 4 and off-diagonal sum s.
    # In C4, the case s = 2 requires detecting a nonzero even sum.
    for s in range(4):
        P = [[1, None, s], [0, 1, None], [None, 0, 2]]
        table = rees(cyclic(4), P)
        check(table, s != 0)
        # Products outside the upper class now land in a three-element ideal.
        check(replace_zero(table, 3), s != 0)

    # Only the diagonal carries flow. The inconsistent undirected cycle
    # in the upper triangle cannot be traversed as a directed cycle.
    check(rees(cyclic(2), [[0, 0, 1], [None, 0, 0], [None, None, 0]]), False)

    # Simple semigroups without an absorbing zero.
    for s in (0, 1):
        P = [[0, 1, 0], [1, 0, 1], [0, 1, s]]
        check(rees(cyclic(2), P, zero=False), bool(s))

    # C3 semidirect C4, with the generator of C4 acting by inversion.
    # Number (a,t) by 3t+a. Vary an entry inside and outside the odd kernel.
    group = [[3 * ((x // 3 + y // 3) % 4) + (x + (-1)**(x // 3) * y) % 3
              for y in range(12)] for x in range(12)]
    for s in (1, 6):
        P = [[0, None, s], [0, 0, None], [None, 0, 0]]
        check(rees(group, P), s == 6)


def invalid_tables():
    for table in [[], [[0, 0]], [[1]], [[-1]], [[False]], [[1, 0], [0, 0]]]:
        try:
            decide(table)
        except ValueError:
            continue
        raise RuntimeError(f"accepted invalid table {table}")


if __name__ == "__main__":
    invalid_tables()
    exhaustive()
    small_examples()
    cycle_examples()
    print("All checks passed.")
