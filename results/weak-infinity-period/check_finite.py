"""Compare the two-generator formulas to complete graphs without floating point."""

from itertools import combinations
from math import gcd


def sign(x):
    return (x > 0) - (x < 0)


def compare(left, right):
    """Compare sqrt(A)-sqrt(B) to sqrt(C)-sqrt(D) by two squarings."""
    a, b = left
    c, d = right
    t = a + d - c - b
    u, v = a * d, c * b
    # Sign of t + 2 sqrt(u) - 2 sqrt(v).
    if t < 0:
        return -compare(right, left)
    if t == 0:
        return sign(u - v)
    g = t * t + 4 * (u - v)
    if g >= 0:
        return int(g > 0 or u > 0)
    return sign(16 * t * t * u - g * g)


def larger(left, right):
    return left if compare(left, right) >= 0 else right


def increment(p, h, u, v):
    if p == '0':
        return int(u == 0), 0
    if p == '1/2':
        return u + h, u
    if p == '1':
        return h * h, 0
    if p == '2':
        return (u + h) ** 2 + v * v, u * u + v * v
    if p == 'inf':
        return min(h, max(0, u + h - v)) ** 2, 0
    raise ValueError(p)


def formula(a, b, x, p):
    r = x * pow(a, -1, b) % b
    s = x * pow(b, -1, a) % a
    k = (x - a * r - b * s) // (a * b)
    if k <= 0:
        return 0, 0
    offset = k - 1 if p in ('2', 'inf') else 0
    return larger(increment(p, b, r + b * offset, s),
                  increment(p, a, s + a * offset, r))


def edge(z, w, p):
    meet = tuple(map(min, z, w))
    if p == '1/2':
        # Distinct factorizations differ above the meet in one coordinate each.
        return larger(*[(max(i, j), min(i, j)) for i, j in zip(z, w)])
    squared = {
        '0': lambda v: sum(t > 0 for t in v) ** 2,
        '1': lambda v: sum(v) ** 2,
        '2': lambda v: sum(t * t for t in v),
        'inf': lambda v: max(v) ** 2,
    }[p]
    return max(squared(z), squared(w)), squared(meet)


def bottleneck(vertices, p):
    """Prim's algorithm on the full graph, in arbitrary vertex order."""
    if len(vertices) < 2:
        return 0, 0
    last, *unseen = vertices
    best = {}
    result = (0, 0)
    while unseen:
        pick = None
        for v in unseen:
            e = edge(last, v, p)
            if v not in best or compare(e, best[v]) < 0:
                best[v] = e
            if pick is None or compare(best[v], best[pick]) < 0:
                pick = v
        result = larger(result, best[pick])
        unseen.remove(pick)
        last = pick
    return result


def check_late(a, b, x, s):
    if compare(formula(a, b, x, 'inf'), (b * b, 0)):
        raise ArithmeticError(('infinity', a, b, x))
    u, v = formula(a, b, x, '2')
    if not s:
        if compare((u, v), (b * b, 0)):
            raise ArithmeticError(('zero residue', a, b, x))
        return
    # Test both sides of a 1% relative band for the quadratic deficit.
    den = 200 * x * x
    for factor, expected in ((99, -1), (101, 1)):
        num = b * den - factor * b * (a * s) ** 2
        if num <= 0 or compare((u * den**2, v * den**2), (num**2, 0)) != expected:
            raise ArithmeticError(('deficit', a, b, x, factor))


def main():
    for left, right, expected in [((9, 4), (4, 1), 0), ((9, 1), (4, 0), 0),
                                  ((3, 1), (2, 0), -1), ((8, 2), (2, 0), 0),
                                  ((17, 4), (9, 1), 1)]:
        if compare(left, right) != expected or compare(right, left) != -expected:
            raise ArithmeticError(('comparison', left, right))
    graphs = late = 0
    for a, b in combinations(range(2, 13), 2):
        if gcd(a, b) != 1:
            continue
        for x in range(201):
            vertices = [(i, (x - a * i) // b) for i in range(x // a + 1)
                        if (x - a * i) % b == 0]
            for p in ('0', '1/2', '1', '2', 'inf'):
                tree = bottleneck(vertices, p)
                closed = formula(a, b, x, p)
                if compare(tree, closed):
                    raise ArithmeticError((a, b, x, p, tree, closed))
                graphs += 1
        for rem in range(a * b):
            x = 10000 * a * b + rem
            s = next(i for i in range(a) if (x - b * i) % a == 0)
            check_late(a, b, x, s)
            late += 1
    print(f"{graphs} exact graph comparisons and {late} late residue checks passed")


if __name__ == '__main__':
    main()
