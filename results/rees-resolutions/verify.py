"""Construct and check finite examples of resolutions of Rees matrix tables.

Run with python3 verify.py. Each transversal is a list of (row, column)
pairs of triples. The checker recomputes products from the input matrix.
"""

from collections import Counter, defaultdict
from itertools import permutations, product
from operator import xor


def require(condition, message):
    if not condition:
        raise ValueError(message)


def addition(q):
    return lambda x, y: (x + y) % q


def verify(group, mul, P, resolution):
    """Check all three bijections and the partition of the entire table."""
    elements = set(product(range(len(P[0])), group, range(len(P))))
    size = len(elements)
    require(len(resolution) == size, "wrong number of transversals")
    seen = set()
    for cells in resolution:
        require(len(cells) == size, "wrong transversal size")
        require({r for r, c in cells} == elements, "row defect")
        require({c for r, c in cells} == elements, "column defect")
        symbols = {(i, mul(mul(g, P[lam][j]), h), u)
                   for (i, g, lam), (j, h, u) in cells}
        require(symbols == elements, "product defect")
        seen.update(cells)
    # All cells belong to the table, and exactly size**2 were supplied.
    require(len(seen) == size**2, "cell partition defect")


def labels(edges, left, right, degree):
    """Remove perfect matchings in order, retaining parallel edge identities."""
    result = {}
    for label in range(degree):
        adj = defaultdict(list)
        for e in edges:
            if e not in result:
                adj[left[e]].append(e)
        matched = {}

        def augment(x, visited):
            for edge in adj[x]:
                y = right[edge]
                if y in visited:
                    continue
                visited.add(y)
                if y not in matched or augment(left[matched[y]], visited):
                    matched[y] = edge
                    return True
            return False

        for x in adj:
            require(augment(x, set()), "no perfect matching")
        for e in matched.values():
            result[e] = label
    require(len(result) == len(edges), "unmatched edges")
    return result


def resolve(group, mul, P, colors):
    """Split symbols into batches, label twice, then translate both labels."""
    m, n = len(P[0]), len(P)
    rows = Counter({r: m for r in product(range(n), group)})
    cols = Counter({c: n for c in product(range(m), group)})
    parts = {t: [] for t in group}
    for cell, t in colors.items():
        parts[t].append(cell)
    resolution = []
    for edges in parts.values():
        row = {e: e[0] for e in edges}
        col = {e: e[1] for e in edges}
        require(Counter(row.values()) == rows, "unbalanced rows")
        require(Counter(col.values()) == cols, "unbalanced columns")
        count, split = Counter(), {}
        for e in edges:
            (lam, g), (j, h) = e
            z = mul(g, mul(P[lam][j], h))
            split[e] = (z, count[z] // m)
            count[z] += 1
        require(count == {z: m * n for z in group}, "unbalanced symbols")
        i = labels(edges, row, split, m)
        u = labels(edges, col, {e: (i[e], split[e][0]) for e in edges}, n)
        for a, b in product(range(m), range(n)):
            cells = []
            for e in edges:
                (lam, g), (j, h) = e
                cells.append((((i[e] + a) % m, g, lam), (j, h, (u[e] + b) % n)))
            resolution.append(cells)
    return resolution


def complete(group, mul, P, f):
    """Use a complete mapping of a group with identity 0."""
    inverse = {x: next(y for y in group if mul(x, y) == 0) for x in group}
    require(set(map(f, group)) == set(group), "invalid mapping")
    require({mul(x, f(x)) for x in group} == set(group), "incomplete mapping")
    colors = {}
    for lam, row in enumerate(P):
        for j, p in enumerate(row):
            for g, t in product(group, repeat=2):
                h = mul(inverse[p], mul(f(g), t))
                colors[(lam, g), (j, h)] = t
    return resolve(group, mul, P, colors)


def cyclic(q, P):
    """For odd area the input is normalized with P[1][1] a power of two."""
    n, m = len(P), len(P[0])
    require(q >= 2 and (q & (q - 1)) == 0, "expected a power of two")
    group = range(q)
    odd = m * n % 2
    offsets = {}
    if odd:
        require(m >= 3 and n >= 3, "missing pivot block")
        s = P[1][1]
        require(0 < s <= q // 2 and q % s == 0, "invalid pivot")
        offsets = {(0, 0): 0, (0, 1): int(s == 1), (1, 0): 0, (1, 1): 0}
    ones = m * n // 2 - sum(offsets.values())
    for block in product(range(n), range(m)):
        if block not in offsets:
            offsets[block] = int(ones > 0)
            ones -= offsets[block]
    colors = {}
    for (lam, j), d in offsets.items():
        for g, h in product(group, repeat=2):
            colors[(lam, g), (j, h)] = (h - g - d + P[lam][j]) % q

    def trade(t, rows, cols):
        # The two-row rectangle also uses cyclic predecessor.
        for k, c in enumerate(cols):
            x, y = (rows[k], c), (rows[k - 1], c)
            require((colors[x], colors[y]) == (t, t + 1), "invalid trade")
            colors[x], colors[y] = t + 1, t

    if odd:
        for t in range(0, q, 2):
            for a in range(0, q // 2, s):
                if s == 1:
                    h = (a + t + 1) % q
                    trade(t, [(0, a), (1, a + 1)], [(1, h), (0, h)])
                else:
                    D = range(a, a + s)
                    rows = [(int(g != a), g) for g in D]
                    cols = [(int(g == a), (g + t) % q) for g in D]
                    trade(t, rows, cols)
    return resolve(group, addition(q), P, colors)


def compose(x, y):
    return tuple(x[k] for k in y)


def lift_s3():
    """Normalize a noncommutative example, lift from C2, and pull back."""
    group = list(permutations(range(3)))
    e, r, w = (0, 1, 2), (1, 2, 0), (1, 0, 2)
    P = [[w, r, e], [r, e, w], [e, w, r]]
    kernel = [e, r, compose(r, r)]
    reps = [e, w]
    inv = {x: tuple(x.index(k) for k in e) for x in group}

    def mul(x, *rest):
        for y in rest:
            x = compose(x, y)
        return x

    A = [[mul(inv[row[0]], p, inv[P[0][j]], P[0][0])
          for j, p in enumerate(row)] for row in P]
    Q = [[int(x not in kernel) for x in row] for row in A]
    quotient = cyclic(2, Q)
    verify(range(2), xor, Q, quotient)

    def original(i, g, lam):
        return i, mul(inv[P[0][i]], P[0][0], g, inv[P[lam][0]]), lam

    resolution = []
    for transversal, v in product(quotient, kernel):
        cells = []
        for (i, a, lam), (j, b, k) in transversal:
            p = A[lam][j]
            for u in kernel:  # The identity is a complete mapping of A3.
                g = mul(reps[a], u)
                h = mul(inv[p], u, v, p, reps[b])
                cells.append((original(i, g, lam), original(j, h, k)))
        resolution.append(cells)
    return group, compose, P, resolution


def controls():
    """Isolate each bijection failure and a repeated valid transversal."""
    G, P = range(3), [[0]]
    add = addition(3)
    good = complete(G, add, P, lambda x: x)
    verify(G, add, P, good)
    (a, x), (b, y), c = good[0]
    for defect, first in [
        ("row", [(a, x), (a, y), c]),
        ("column", [(a, x), (b, x), c]),
        ("product", [(a, y), (b, x), c]),
        ("cell partition", good[1]),
    ]:
        try:
            verify(G, add, P, [first] + good[1:])
        except ValueError as error:
            require(str(error) == defect + " defect", "unexpected rejection")
        else:
            raise ValueError("accepted " + defect + " defect")


def check(name, group, mul, P, resolution):
    verify(group, mul, P, resolution)
    size = len(resolution)
    print(f"{name}: {size} transversals, {size**2} cells")


def main():
    # Dimensions below refer to P (rows by columns).
    for q, P in [
        (2, [[0, 0]]),
        (4, [[0, 0, 0], [0, 1, 3]]),
        (8, [[0, 0], [0, 7], [0, 2]]),
        (2, [[0, 0, 0], [0, 1, 0], [0, 0, 1]]),
        (4, [[0, 0, 0, 0, 0], [0, 2, 3, 1, 2], [0, 1, 0, 3, 1]]),
        (8, [[0, 0, 0], [0, 1, 7], [0, 2, 5]]),
        (8, [[0, 0, 0], [0, 2, 5], [0, 6, 0]]),
        (8, [[0, 0, 0], [0, 4, 6], [0, 3, 1]]),
    ]:
        n, m = len(P), len(P[0])
        case = f"s={P[1][1]}" if n * m % 2 else "even area"
        name = f"C{q} {n}x{m} {case}"
        check(name, range(q), addition(q), P, cyclic(q, P))
    for name, group, mul, P, f in [
        ("C5 1x3", range(5), addition(5), [[2, 4, 1]], lambda x: x),
        ("V4 3x3", range(4), xor, [[3, 1, 2], [2, 0, 3], [1, 1, 0]],
         lambda x: (0, 2, 3, 1)[x]),
    ]:
        check(name, group, mul, P, complete(group, mul, P, f))
    check("S3 3x3 lift from C2", *lift_s3())
    controls()
    print("All resolutions verified and four invalid resolutions rejected.")


if __name__ == "__main__":
    main()
