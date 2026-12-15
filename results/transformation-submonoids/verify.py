"""Compare the quotient presentation with direct partial maps on small monoids."""
from itertools import permutations, product


def compose(g, h):
    return tuple(g[i] for i in h)


def generated(n, generators):
    maps = {tuple(range(n))}
    todo = list(maps)
    while todo:
        g = todo.pop()
        for h in generators:
            gh = compose(g, h)
            if gh not in maps:
                todo.append(gh)
                maps.add(gh)
    return tuple(sorted(maps))


def base(g, h):
    gh = compose(g, h)
    return (frozenset(i for i, a in enumerate(gh) if i == a),
            frozenset(enumerate(gh)), g, h)


def join(left, right):
    a, r, g, h = left
    b, q, k, ell = right
    return (frozenset(i for i in a if h[i] in b),
            r | frozenset((g[i], g[j]) for i, j in q),
            compose(g, k), compose(ell, h))


def inspect(code, maps):
    a, r, g, h = code
    domain = [x for x in maps if all(i in a for i in x)
              and all(x[i] == x[j] for i, j in r)]
    support = frozenset(i for x in domain for i in x)
    probes = {(i, j): {(x[i], x[j]) for x in domain}
              for i, j in product(range(len(g)), repeat=2)}
    kernel = frozenset(ij for ij, values in probes.items() if all(u == v for u, v in values))
    result = {x: compose(h, compose(x, g)) for x in domain}
    if any(compose(g, compose(y, h)) != x for x, y in result.items()):
        raise ValueError("Failed inverse")
    return frozenset(result.items()), (support, kernel, probes, g, h)


def equivalent(left, right):
    a, r, pairs, g, h = left
    b, q, _, k, ell = right
    if (a, r) != (b, q):
        return False, False
    joint = all(h[u] == ell[v] for i, j in zip(g, k) for u, v in pairs[i, j])
    separate = all(h[i] == ell[i] for i in a) and all(ij in r for ij in zip(g, k))
    return joint, separate


def direct(g, h, maps):
    gh = compose(g, h)
    return frozenset((x, compose(h, compose(x, g))) for x in maps
                     if compose(x, gh) == x == compose(gh, x))


def check(name, n, generators):
    maps = generated(n, generators)
    constant = all((i,) * n in maps for i in range(n))
    representatives = {}
    pending = []
    comparisons = 0
    separate_failures = 0

    def insert(code, graph):
        nonlocal comparisons, separate_failures
        output, tests = inspect(code, maps)
        if output != graph:
            raise ValueError((name, code, "incorrect graph"))
        for other, (_, previous) in representatives.items():
            joint, separate = equivalent(tests, previous)
            comparisons += 1
            if joint != (graph == other):
                raise ValueError((name, code, "joint test"))
            if separate != joint:
                separate_failures += 1
                if constant or separate:
                    raise ValueError((name, code, "unexpected separate-test result"))
        if graph not in representatives:
            representatives[graph] = code, tests
            pending.append(graph)

    for g, h in product(maps, repeat=2):
        insert(base(g, h), direct(g, h, maps))
    done = set()
    while pending:
        f = pending.pop()
        for k in list(representatives):
            for first, second in ((f, k), (k, f)):
                if (first, second) in done:
                    continue
                done.add((first, second))
                lookup = dict(second)
                expected = frozenset((x, lookup[y]) for x, y in first if y in lookup)
                insert(join(representatives[first][0], representatives[second][0]), expected)
    if len(done) != len(representatives) ** 2:
        raise ValueError("Incomplete closure")
    if name == "binary pairs" and not separate_failures:
        raise ValueError("Missed the sparse example")
    print(name, "maps", len(maps), "generators", len(maps)**2, "products", len(done),
          "comparisons", comparisons, "equal graphs requiring joint test", separate_failures)


if __name__ == "__main__":
    check("empty", 0, [()])
    check("extra permutation", 2, [(1, 0)])
    check("cycle and reset", 3, [(1, 2, 0), (0, 0, 0)])
    check("cycle and rank two", 3, [(1, 2, 0), (0, 0, 2)])
    check("all transformations", 3, list(permutations(range(3))) + [(0, 0, 2)])
    check("binary pairs", 4, [(2, 3, 0, 1), (1, 0, 3, 2), (0, 0, 2, 2)])
    check("no transitivity", 4, [(1, 0, 2, 3), (0, 1, 0, 2)])
