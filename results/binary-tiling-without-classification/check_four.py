"""Exact four-section examples and all lifts of their supported triangles."""
from itertools import product


def check(condition, *data):
    if not condition:
        raise ArithmeticError(data)


def parity(i):
    return i.bit_count() & 1


def walsh(size, points):
    w = [0] * size
    for p in points:
        w[p] += 1
    h = 1
    while h < size:
        for j in range(0, size, h + h):
            for i in range(j, j + h):
                w[i], w[i + h] = w[i] + w[i + h], w[i] - w[i + h]
        h += h
    return tuple(w)


def plane(s, t):
    return frozenset(i for i in range(32) if parity(s & i) == parity(t & i) == 0)


def examples():
    bits = list(product(range(2), repeat=3))
    yield 3, [plane(s, t) for s, t in ((1, 2), (4, 8), (5, 10), (9, 14))]
    parts = []
    for i, normal in enumerate((1, 2, 4, 7)):
        _, a, b, _ = (z for z in range(8) if not parity(z & normal))
        parts.append(frozenset(((s * a ^ t * b) << 2) | (s * t << (i // 2))
                               | (u << (1 - i // 2)) for s, t, u in bits))
    yield 4, parts
    c = frozenset(s | t << 1 | u << 2 | (s * t) << 3 | (s * u) << 4 for s, t, u in bits)
    d = frozenset(s | t << 1 | u << 2 | (s * t ^ t ^ u) << 3 | (s * u ^ t) << 4
                  for s, t, u in bits)
    yield 5, [c, c, d, d]


def verify(dim, parts):
    check(all(len(block) == 8 for block in parts))
    c = [walsh(32, block) for block in parts]
    check(all(sum(abs(v) == 8 for v in row) == 1 << (5 - dim) for row in c))
    labels = (0, 1, 2, 4)
    units = (7, 1, 2, 4)
    b = {x << 5 | h for x, block in zip(labels, parts) for h in block}
    w = walsh(256, b)
    check(w[0] == 32 and all(abs(v) in (0, 8, 16) for v in w[1:]))
    check({i for i, v in enumerate(w) if abs(v) == 16} == {e << 5 for e in units})
    for unit, label in zip(units, labels):
        f = unit << 5
        small = {p for p in b if parity(p & f) == (w[f] > 0)}
        check(small == {p for p in b if p >> 5 == label})
    check(all(value == sum(row[t & 31] * (-1)**parity(x & (t >> 5))
                           for x, row in zip(labels, c)) for t, value in enumerate(w)))

    support = {}
    for y in range(1, 32):
        magnitudes = sorted(abs(row[y]) for row in c if row[y])
        check(magnitudes in ([], [8], [4, 4]))
        if magnitudes:
            support[y] = {i for i, row in enumerate(c) if abs(row[y]) == 4}
    spaces = set()
    triangle_count = 0
    for k, unit in enumerate(units):
        u = unit << 5
        ys = {y for y in support if k not in support[y]}
        lifts = {y: [x << 5 | y for x in range(8)
                     if w[x << 5 | y] and w[(x ^ unit) << 5 | y]] for y in ys}
        for y, z in product(ys, repeat=2):
            if not (y < z < y ^ z and y ^ z in ys):
                continue
            triangle_count += 1
            lifted = set()
            for p, q in product(lifts[y], lifts[z]):
                if p ^ q not in lifts[y ^ z]:
                    continue
                space = frozenset(a ^ d for a in (0, u) for d in (0, p, q, p ^ q))
                check(len(space) == 8 and all(w[v] for v in space))
                lifted.add(space)
            check(len(lifted) >= 2, k, y, z)
            spaces.update(lifted)
    check(len(spaces) >= 2)
    return dim, len(support), triangle_count, len(spaces)


if __name__ == "__main__":
    for d, blocks in examples():
        print("dimension, active frequencies, marked triangles, different lifts", verify(d, blocks))
