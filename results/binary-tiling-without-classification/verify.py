"""Finite checks for the structural steps of the sixteen-point proof."""

from itertools import combinations, combinations_with_replacement


def check(value, *message):
    if not value:
        raise ArithmeticError(message)


def extend(space, v):
    return space + tuple(u ^ v for u in space)


def span(generators):
    space = (0,)
    for v in generators:
        if v not in space:
            space = extend(space, v)
    return space


def rows_rank(rows):
    pivots = {}
    for v in rows:
        while v:
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v
                break
            v ^= pivots[j]
    return len(pivots)


def quadratic_test():
    # In symplectic coordinates run through every possible linear part.
    # Test that no disjoint quadratic exists by row reduction on monomials.
    checked = 0
    for n, r in ((6, 6), (7, 6), (8, 6), (8, 8)):
        mask = sum(1 << i for i in range(0, r, 2))
        poly = [((x >> 1) & x & mask).bit_count() & 1 for x in range(1 << n)]
        mon = [x | sum(((x >> i) & (x >> j) & 1) << (n + k)
                       for k, (i, j) in enumerate(combinations(range(n), 2)))
               for x in range(1 << n)]
        for u in range(1 << n):
            active = [mon[x] for x, b in enumerate(poly) if (b + (u & x).bit_count()) & 1]
            check(rows_rank(active) == n * (n + 1) // 2, n, r, u)
            checked += 1
    return checked


def support(v):
    return sum(bool((v >> j) & 3) for j in range(0, 8, 2))


def lagrangians():
    # At each step take the least vector outside the current span.
    # The new coset must consist entirely of singular vectors.
    sing = frozenset(i for i in range(256) if not support(i) % 2)

    def visit(space, basis):
        if len(space) == 16:
            yield space, basis
            return
        start = basis[-1] + 1 if basis else 1
        for v in range(start, 256):
            if v not in sing or v in space:
                continue
            if all(v ^ i >= v and v ^ i in sing for i in space):
                yield from visit(extend(space, v), basis + (v,))

    yield from visit((0,), ())


def lift(v):
    return sum((0, 3, 5, 6)[(v >> (2 * j)) & 3] << (4 * j) for j in range(4))


def patterns(words):
    return frozenset(sum(((a >> j) & 1) << k for k, a in enumerate(words))
                     for j in range(16))


def tetrads():
    n = bad = common = fano = paired = 0
    blocks = tuple(15 << (4 * j) for j in range(4))
    for space, basis in lagrangians():
        n += 1
        words = blocks + tuple(map(lift, basis))
        code = span(words)
        check(len(code) == 256 and all(w.bit_count() % 4 == 0 for w in code), basis)
        cols = patterns(words)
        check(len(cols) == 16, basis)
        four = {w for w in code if w.bit_count() == 4}
        check(len(four) == 28, basis)
        check(all(sum(w >> j & 1 for w in four) == 7 for j in range(16)), basis)
        check(all(sum(bool(w & v) for v in four) == 13 for w in four), basis)
        full = {u for u in space if support(u) == 4}
        check(len(full) == 9, basis)
        for x in full:
            y = next(y for y in full if x ^ y in full)
            labels = (lift(x), lift(y), blocks[1] | blocks[3], blocks[2] | blocks[3])
            check(len(patterns(labels)) == 16, basis, x, y)
        kernels = [frozenset(u for u in space if not (u >> j & 3)) for j in range(0, 8, 2)]
        check(all(len(k) == 4 for k in kernels), basis)
        # Search directly for a period of the affine columns or seven blocks.
        period = any(all((v ^ t) in cols for v in cols) for t in
                     {u ^ min(cols) for u in cols} - {0})
        fan = any(all((w ^ u) in four for w in (a, b, a ^ b)) and u != a ^ b
                  for a, b in combinations(four, 2) if a ^ b in four
                  for u in four if u != a and u != b)
        common += len(set(kernels)) < 4
        if len(set(kernels)) < 4:
            check(fan, basis, 'Fano')
        else:
            check(period, basis, 'period')
        fano += fan
        paired += period
        bad += not (period or fan)
    check(n == 270 and not bad, n, bad)
    return n, common, fano, paired


def walsh(n, subset):
    vals = [0] * (1 << n)
    for x in subset:
        vals[x] = 1
    for i in range(n):
        step = 1 << i
        for j in range(0, len(vals), 2 * step):
            for k in range(j, j + step):
                a, b = vals[k], vals[k + step]
                vals[k], vals[k + step] = a + b, a - b
    return {i for i, x in enumerate(vals) if x}


def slices():
    counts = []
    for n, mask, linear in ((3, 1, 4), (4, 5, 0), (4, 5, 3), (5, 5, 16)):
        singular = {u for u in range(1 << n)
                    if not (((u & (u >> 1) & mask).bit_count() +
                             (u & linear).bit_count()) & 1)}
        total = passed = 0
        sizes = range(1, 1 + (1 << n)) if n != 5 else [4]
        for size in sizes:
            for comb in combinations(range(1, 1 << n), size - 1):
                total += 1
                if walsh(n, (0,) + comb) <= singular:
                    passed += 1
                    check(size % 4 == 0, n, linear, comb)
                    if n == 5:
                        raise ArithmeticError(comb)
                    if n == 4 and size == 4:
                        check(rows_rank(comb) == 2, comb)
        counts.append((n, linear, total, passed))
    return counts


def signs():
    planes = sorted({tuple(sorted((x, y, x ^ y))) for x, y in combinations(range(1, 16), 2)})
    check(len(planes) == 35)
    sets = [set(t) for t in planes]
    total = disjoint = 0
    for q in combinations_with_replacement(range(35), 4):
        total += 1
        s = [sets[k] for k in q]
        pair = next(((i, j) for i, j in combinations(range(4), 2) if s[i].isdisjoint(s[j])), None)
        if pair is None:
            check(set.intersection(*s) or rows_rank(set.union(*s)) <= 3, q)
            continue
        disjoint += 1
        i, j = pair
        for u in [0, *s[i]]:
            counts = [k for k in range(4) if u == 0 or u in s[k]]
            check(counts and len(counts) != 2 * int(j in counts), q, u)
    check(total == 73815)
    return total, disjoint


if __name__ == "__main__":
    print("quadratics", quadratic_test())
    print("quotients, repeated kernels, tetrad spaces, periodic columns", tetrads())
    print("slices (dimension, linear form, inspected, supported)", slices())
    print("four planes, disjoint pair possible", signs())
