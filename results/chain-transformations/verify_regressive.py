"""Check the graph lists for all six monoids, the counts and the join rule.

Run with Python 3.10+ and the standard library. The pointed models use 0
for undefined. Total maps carry a dummy 0 to keep tuple indexing uniform.
In a graph table entry -1 means the transformation is outside the domain.
"""

from collections import defaultdict
from itertools import product
from math import prod


def check(test, *detail):
    if not test:
        raise ValueError(detail)


def compose(f, g):
    return tuple(f[i] for i in g)


def maps(n, family):
    first = 0 if family.startswith(("P", "I")) else 1
    for values in product(*(range(first, i + 1) for i in range(1, n + 1))):
        positive = [x for x in values if x]
        if family.endswith("C") and positive != sorted(positive):
            continue
        if family.startswith("I") and len(positive) != len(set(positive)):
            continue
        yield (0,) + values


def closure(monoid):
    index = {x: i for i, x in enumerate(monoid)}
    mult = [[index[compose(f, g)] for g in monoid] for f in monoid]
    indices = range(len(monoid))
    generators = set()
    for g, h in product(indices, repeat=2):
        s = mult[g][h]
        # The extra final entry makes -1 absorbing in tuple composition.
        graph = tuple(mult[h][mult[a][g]] if mult[s][a] == a == mult[a][s] else -1
                      for a in indices)
        generators.add(graph + (-1,))
    queue = list(generators)
    found = generators.copy()
    for word in queue:
        for gen in generators:
            result = compose(gen, word)
            if result not in found:
                found.add(result)
                queue.append(result)
    return found


def boolean(monoid, n, family):
    graphs = {}
    for bits in range(1 << n):
        fixed = frozenset(i + 1 for i in range(n) if bits >> i & 1)
        if family == "C":
            if 1 not in fixed:
                continue
            e = (0,) + tuple(max(z for z in fixed if z <= i) for i in range(1, n + 1))

            def permitted(a):
                return compose(e, a) == a == compose(a, e)
        else:
            def permitted(a):
                return all(i in fixed and y in fixed for i, y in enumerate(a) if y)
        graphs[fixed] = tuple(i if permitted(a) else -1 for i, a in enumerate(monoid)) + (-1,)
    for s, t in product(graphs, repeat=2):
        check(compose(graphs[t], graphs[s]) == graphs[s & t], family, n, s, t)
    check(len(set(graphs.values())) == 2 ** (n - int(family == "C")), n, family)
    return set(graphs.values()), len(graphs), len(graphs) ** 2


def configurations(n, family):
    points = set(range(1 if family == "F" else 0, n + 1))
    for c in maps(n, family):
        if compose(c, c) != c:
            continue
        live = frozenset(c[i] for i in points)
        for bits in range(1 << (n + 1)):
            roots = frozenset(i for i in range(n + 1) if bits >> i & 1)
            if not live <= roots <= points or max(roots) != max(live):
                continue
            if family == "PC":
                if any(c[z] or z == n or z + 1 in roots for z in roots - live):
                    continue
                if any(c[i] and any(c[i] < z <= i for z in roots) for i in points):
                    continue
            elif any(all(i in roots for i in range(z + 1, n + 1)) for z in roots - live):
                continue
            yield (roots, live, tuple(c[i] for i in sorted(roots))), c


def formula(n, family, power):
    if family == "PC":
        # Live-ending strings L/(1-L-T), then the initial unmarked interval.
        tails = [0]
        for j in range(1, n + 1):
            tails.append(2 ** (power * (j - 1)) + sum(
                (2 ** (power * (k - 1)) + int(k >= 2)) * tails[j - k]
                for k in range(1, j)))
        return 1 + sum(tails)
    points = set(range(1 if family == "F" else 0, n + 1))
    total = 0
    for state in product(range(3), repeat=len(points)):
        roots = {x for x, s in zip(sorted(points), state) if s}
        live = {x for x, s in zip(sorted(points), state) if s == 2}
        free = points - roots
        if min(points) not in live or max(roots) != max(live):
            continue
        if max(roots - live, default=-2) >= max(free, default=-1):
            continue
        total += prod(sum(b <= i for b in live) ** (power if i in free else 1)
                      for i in points - live)
    return total


def join(d, e):
    labels = list(range(len(d)))
    for i in range(len(labels)):
        for m in (d, e):
            a, b = labels[i], labels[m[i]]
            labels = [min(a, b) if t in (a, b) else t for t in labels]
    return tuple(labels)


def pairs(monoid, n, family):
    index = {x: i for i, x in enumerate(monoid)}
    groups = defaultdict(list)
    for triple, c in configurations(n, family):
        groups[triple].append(c)
    domains = sum(map(len, groups.values()))
    check(domains == formula(n, family, 1), n, family, "domain count")
    graphs = {}
    for (roots, _, _), configs in groups.items():
        for c, d in product(configs, repeat=2):
            graphs[roots, c, d] = tuple(
                index[compose(a, d)] if set(a[1:]) <= roots and compose(a, c) == a else -1
                for a in monoid) + (-1,)
    unique = set(graphs.values())
    check(len(unique) == len(graphs) == formula(n, family, 2), n, family, "arrows")
    check(len({tuple(v != -1 for v in g) for g in unique}) == domains, n, family, "domains")
    count = 0
    if n <= 3:
        for (a, c, d), (b, e, f) in product(graphs, repeat=2):
            k = join(d, e)
            roots = frozenset(r for r in a & b if r <= max(k))
            actual = compose(graphs[b, e, f], graphs[a, c, d])
            check(graphs[roots, compose(k, c), compose(k, f)] == actual, family, n, c, d, e, f)
            count += 1
    return unique, domains, count


def main():
    print("n family maps domains arrows products")
    products = 0
    for n in range(1, 5):
        for family in ("F", "PF", "PC", "C", "IF", "IC"):
            monoid = list(maps(n, family))
            model = boolean if family in ("C", "IF", "IC") else pairs
            expected, domains, count = model(monoid, n, family)
            actual = closure(monoid)
            check(actual == expected, family, n, len(actual), len(expected))
            products += count
            print(n, family, len(monoid), domains, len(expected), count)
    print("Checked 24 graph lists and", products, "products")


if __name__ == "__main__":
    main()
