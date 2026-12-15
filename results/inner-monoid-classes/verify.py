"""Enumerate finite monoids of partial maps and compare with tests on S.

The two calculations use different defining equations. The tests use (i)-(iv)
of section 2, and the enumeration uses the generator domains from section 3.
"""
from itertools import permutations, product


def associative(table):
    return all(table[table[i][j]][k] == table[i][table[j][k]]
               for i, j, k in product(range(len(table)), repeat=3))


def calculate(table):
    n = len(table)
    points = range(n)
    extended = range(n + 1)
    mul = [list(row) + [x] for x, row in enumerate(table)] + [list(extended)]

    def conjugate(x, y):
        for g, h in product(extended, repeat=2):
            if (mul[x][g] == mul[g][y] and mul[y][h] == mul[h][x]
                    and mul[mul[h][x]][g] == y and mul[mul[g][y]][h] == x):
                return True
        return False

    domains = [{x for x in points if mul[a][x] == mul[x][a] == x} for a in points]
    pairs = [(x, y) for x, y in product(points, repeat=2) if conjugate(x, y)]
    invariant = all((x in d) == (y in d) for x, y in pairs for d in domains)
    singleton = all(x == y for x, y in pairs)
    nested = all(a <= b or b <= a for a, b in product(domains, repeat=2))

    def restrict(d):
        return tuple(x if x in d else -1 for x in points)

    def product_map(f, g):
        return tuple(-1 if i == -1 else g[i] for i in f)

    def generator(g, h):
        a = mul[g][h]
        return tuple(mul[mul[h][x]][g] if mul[a][x] == mul[x][a] == x else -1
                     for x in points)

    letters = {generator(g, h) for g, h in product(extended, repeat=2)}
    monoid = {tuple(points)}
    todo = list(monoid)
    while todo:
        f = todo.pop()
        for g in letters:
            fg = product_map(f, g)
            if fg not in monoid:
                monoid.add(fg)
                todo.append(fg)

    products = {(f, g): product_map(f, g) for f, g in product(monoid, repeat=2)}
    absorbing = {z for z in monoid if all(
        products[z, r] == products[r, z] == z for r in monoid
    )}
    if absorbing != {restrict(set(points).intersection(*domains))}:
        raise ValueError(("absorbing element", table, absorbing))

    idempotents = {f for f in monoid if products[f, f] == f}
    central = all(products[e, r] == products[r, e] for e in idempotents for r in monoid)
    semi = idempotents == monoid and all(
        fg == products[g, f] for (f, g), fg in products.items()
    )
    chain = semi and all(fg in (f, g) for (f, g), fg in products.items())
    if (central, semi, chain) != (invariant, singleton, singleton and nested):
        raise ValueError(("class", table, central, semi, chain))
    if central:
        intersections = {frozenset(points)}
        for domain in domains:
            intersections |= {d.intersection(domain) for d in intersections}
        if idempotents != {restrict(d) for d in intersections}:
            raise ValueError(("idempotents", table))
    return len(monoid), central, semi, chain


def example(name, elements, op, expected):
    table = [[elements.index(op(x, y)) for y in elements] for x in elements]
    if not associative(table):
        raise ValueError(name)
    result = calculate(table)
    if result[1:] != expected:
        raise ValueError((name, result))
    print(name, "size of Inn", result[0], "Clifford, semilattice, chain", result[1:])


if __name__ == "__main__":
    for n, expected in [(1, 1), (2, 8), (3, 113)]:
        cases = []
        for flat in product(range(n), repeat=n * n):
            table = [flat[i:i+n] for i in range(0, n*n, n)]
            if associative(table):
                cases.append(calculate(table))
        if len(cases) != expected:
            raise ValueError((n, len(cases)))
        print("order", n, "labelled semigroups", len(cases),
              "Clifford, semilattice, chain", tuple(map(sum, zip(*cases)))[1:])

    example("S3", list(permutations(range(3))), lambda s, t: tuple(s[i] for i in t),
            (True, False, False))
    example("matrix units", [None] + list(product(range(2), repeat=2)),
            lambda a, b: (a[0], b[1]) if a and b and a[1] == b[0] else None,
            (False, False, False))
    example("three-bit intersection", list(range(8)), lambda x, y: x & y,
            (True, True, False))
    example("finite minimum", list(range(7)), min, (True, True, True))
    example("rectangular band", list(product(range(2), range(3))), lambda x, y: (x[0], y[1]),
            (False, False, False))
    example("two-point transformations", list(product(range(2), repeat=2)),
            lambda s, t: tuple(s[i] for i in t), (False, False, False))
