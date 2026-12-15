"""Check table multiplication against explicit graphs on five small actions.

The direct calculation enumerates all equivariant maps, including the empty map
when there are no points. Each table is checked against every binary projection.
"""
from itertools import permutations, product


def compose(x, y):
    return tuple(x[i] for i in y)


def endomorphisms(group, n):
    """Enumerate orbit images and check the resulting functions pointwise."""
    seen = set()
    reps = []
    for i in range(n):
        if i not in seen:
            reps.append(i)
            seen.update(u[i] for u in group)
    for images in product(range(n), repeat=len(reps)):
        values = {u[i]: u[j] for i, j in zip(reps, images) for u in group}
        f = tuple(values[i] for i in range(n))
        if tuple(f[i] for i in reps) == images and all(
            compose(u, f) == compose(f, u) for u in group
        ):
            yield f


def projection(graph, n):
    rows = [x + y for x, y in graph]
    return {(i, j): {(r[i], r[j]) for r in rows}
            for i, j in product(range(2 * n), repeat=2)}


def normalize(table, n):
    """Delete unsupported entries in place until there is no change."""
    positions = {i for i, _ in table}
    while True:
        changed = False
        for i, j in table:
            if not table[i, j]:
                for key in table:
                    table[key] = set()
                return table
            for k in positions:
                keep = {(a, b) for a, b in table[i, j]
                        if any((a, c) in table[i, k] and (c, b) in table[k, j]
                               for c in range(n))}
                if keep != table[i, j]:
                    table[i, j] = keep
                    changed = True
        if not changed:
            return table


def generator(g, h, group, n):
    table = {}
    pairs = set(product(range(n), repeat=2))
    for i, j in product(range(2 * n), repeat=2):
        if i // n == j // n:
            moves = [u for u in group if u[i % n] == j % n]
            table[i, j] = {(a, b) for a, b in pairs if all(u[a] == b for u in moves)}
        else:
            left, right = sorted((i, j))
            if g[right - n] == left or h[left] == right - n:
                table[i, j] = {(a, b) if i < j else (b, a)
                               for a, b in pairs if h[a] == b and g[b] == a}
            else:
                table[i, j] = pairs
    return normalize(table, n)


def multiply(first, second, n):
    free = set(product(range(n), repeat=2))
    joined = {(i, j): first.get((i, j), free) & second.get((i - n, j - n), free)
              for i, j in product(range(3 * n), repeat=2)}
    normalize(joined, n)
    outside = list(range(n)) + list(range(2 * n, 3 * n))
    return {(i, j): joined[outside[i], outside[j]] for i, j in first}


def check(name, group, expected):
    n = len(group[0])
    maps = list(endomorphisms(group, n))
    tables = {}
    for g, h in product(maps, repeat=2):
        p = compose(g, h)
        graph = frozenset((x, compose(h, compose(x, g))) for x in maps
                          if compose(x, p) == x == compose(p, x))
        table = generator(g, h, group, n)
        if table != projection(graph, n):
            raise ValueError((name, "generator", g, h))
        tables[graph] = table
    generators = len(tables)
    checked = set()
    while pending := set(product(tables, repeat=2)) - checked:
        for first, second in pending:
            graph = frozenset((x, z) for x, y in first for w, z in second if y == w)
            table = multiply(tables[first], tables[second], n)
            if table != projection(graph, n):
                raise ValueError((name, "product", first, second))
            tables[graph] = table
            checked.add((first, second))
    counts = len(maps), generators, len(tables)
    if counts != expected:
        raise ValueError((name, counts, expected))
    print(name, "maps", len(maps), "choices", len(maps) ** 2,
          "generator graphs", generators, "tables", len(tables), "products", len(checked))


if __name__ == "__main__":
    s3 = list(permutations(range(3)))
    regular = [tuple(s3.index(compose(s, t)) for t in s3) for s in s3]
    check("empty", [()], (1, 1, 1))
    check("C2 regular", [(0, 1), (1, 0)], (2, 2, 2))
    check("S3 natural and two fixed points", [s + (3, 4) for s in s3], (12, 19, 21))
    check("S3 regular and one fixed point", [s + (6,) for s in regular], (7, 7, 7))
    check("S3 regular", regular, (6, 7, 7))
