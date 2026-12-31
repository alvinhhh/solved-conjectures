"""Check the binary diagonal reduction by direct rank and independent selection.

Python 3.10+, standard library. Vectors are bit masks, matrices are tuples of rows.
"""
from itertools import combinations, product
from random import Random


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def rank(columns):
    pivots = {}
    for v in columns:
        while v:
            h = v.bit_length()
            if h not in pivots:
                pivots[h] = v
                break
            v ^= pivots[h]
    return len(pivots)


def rows(n, a, b, marked):
    return tuple((b if a >> i & 1 else 0) ^ (a if b >> i & 1 else 0)
                 ^ (a if marked and a >> i & 1 else 0) for i in range(n))


def direct(n, generators):
    """Use each generator at most once. Also check the rank-rounding identity."""
    values = [0] * (1 << len(generators))
    matrices = [rows(n, *g) for g in generators]
    require(all(rank(m) == 2 for m in matrices), "generator")
    sums = [(0,) * n]
    for m in matrices:
        sums += [tuple(a ^ b for a, b in zip(u, m)) for u in sums]
    for mask, mat in enumerate(sums):
        z = sum(row & (1 << j) for j, row in enumerate(mat))
        lift = [row ^ ((z | 1 << n) if z >> j & 1 else 0)
                for j, row in enumerate(mat)] + [z]
        values[mask] = (rank(mat) + 1) // 2
        require(2 * values[mask] == rank(lift), ("lift", mask, mat))
    return maxima(values)


def maxima(values):
    bit = 1
    while bit < len(values):
        for i in range(len(values)):
            if i & bit:
                values[i] = max(values[i], values[i ^ bit])
        bit <<= 1
    return values


def selection(n, generators):
    """Maximize the number of jointly independent pairs by original support."""
    pairs = [(1 << i, a, b ^ ((1 << n) if mark else 0))
             for i, (a, b, mark) in enumerate(generators)]
    marked = [(i, a) for i, (a, _, mark) in enumerate(generators) if mark]
    pairs += [(1 << i | 1 << j, a, b)
              for (i, a), (j, b) in combinations(marked, 2)]
    values = [0] * (1 << len(generators))

    def visit(start, support, cols):
        values[support] = max(values[support], len(cols) // 2)
        if len(cols) + 2 > n + 1:
            return
        for i in range(start, len(pairs)):
            mask, a, b = pairs[i]
            if mask & support:
                continue
            new = cols + (a, b)
            if rank(new) == len(new):
                visit(i + 1, support | mask, new)

    visit(0, 0, ())
    return maxima(values)


def mixed():
    rng = Random(31721)
    for d in range(1, 5):
        count = 0
        for trial in range(12):
            n = 6 + trial % 3
            family = []
            for i in range(6):
                mark = i < d or bool(rng.randrange(2))
                a = 1 << i if i < d else rng.randrange(1, 1 << (d if mark else n))
                b = rng.randrange(1, 1 << n)
                while a == b:
                    b = rng.randrange(1, 1 << n)
                family.append((a, b, mark))
            actual, predicted = direct(n, family), selection(n, family)
            for mask, (x, y) in enumerate(zip(actual, predicted)):
                require(x <= y and (x >= 2) == (y >= 2), (d, trial, mask, x, y))
                require(d > 3 or x == y, (d, trial, mask, x, y))
                count += 1
        print(f"diagonal dimension {d}: 12 families, {count} supports")


def coefficient_zero(family):
    """Sum the six-coordinate Pfaffians over the binary cube, in characteristic two."""
    matrices = [rows(7, *g) for g in family]
    parity = 0
    for mask in range(16):
        m = [0] * 7
        for i, mat in enumerate(matrices):
            if mask >> i & 1:
                m = [x ^ y for x, y in zip(m, mat)]
        z = mask  # The four diagonal vectors are the first four unit vectors.
        lift = [row ^ ((z | 128) if z >> j & 1 else 0)
                for j, row in enumerate(m)] + [z]
        for pos, subset in enumerate(combinations(range(8), 6)):
            columns = sum(1 << r for r in subset)
            # Over F_2 the Pfaffian equals its square, the determinant.
            if rank(lift[r] & columns for r in subset) == 6:
                parity ^= 1 << pos
    return not parity


def four():
    zeros = gaps = 0
    for labels in product(range(4), repeat=4):
        family = [(1 << i, 64 | (label << 4), True)
                  for i, label in enumerate(labels)]
        paired = all(labels.count(a) % 2 == 0 for a in set(labels))
        zero = coefficient_zero(family)
        x, y = direct(7, family)[-1], selection(7, family)[-1]
        require(paired == zero, (labels, paired, zero))
        require(x == 3 - int(paired), (labels, x))
        require(y == 3 - int(len(set(labels)) == 1), (labels, y))
        zeros += zero
        gaps += x < y
    require((zeros, gaps) == (40, 36), (zeros, gaps))
    print(f"four marked labels: 256 assignments, {zeros} cancellations, {gaps} rank gaps")


if __name__ == "__main__":
    mixed()
    four()
