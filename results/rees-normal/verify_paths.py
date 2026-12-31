"""Compare the Rees extension test with elementary product closure.

Standard Python 3.10+. Nonnegative graph vertices are column indices.
A row l has vertex ~l. A mapping carries only nonempty label sets.
The integer tests use genuine infinite rays, encoded by their minima.
"""
from itertools import permutations, product


def require(condition, *why):
    if not condition:
        raise ValueError(why)


def regular(n, entries):
    iw = range(n)
    p = {key: v for key, v in zip(product(iw, repeat=2), entries, strict=True)
         if v is not None}
    if {l for l, i in p} == set(iw) and {i for l, i in p} == set(iw):
        return p
    return None


def compare(n, p, initial, single, times, union, inside, h):
    # First compute literal subsemigroup generation on the nonzero cells.
    support = {(i, l): initial[i, l] for l, i in p}
    reached = dict(initial)
    for _ in range(2*n+2):
        old = reached.copy()
        for (i, l), a in old.items():
            for (j, m), b in old.items():
                if (l, j) not in p:
                    continue
                out = times(times(a, single(p[l, j])), b)
                if (i, m) in reached:
                    out = union(reached[i, m], out)
                reached[i, m] = out
        if any(reached[key] != val for key, val in support.items()):
            reached = None
            break
        if reached == old:
            break
    else:
        raise ValueError('product closure did not settle', p, initial)

    # A separate simple walk traversal computes both versions of the test.
    edges = {v: [] for j in range(n) for v in (j, ~j)}
    for (l, j), u in p.items():
        edges[~l].append((j, single(u)))
    for (i, l), a in initial.items():
        edges[i].append((~l, a))
    full, short = {}, {}
    good, good_short = True, True

    def visit(chain, weight):
        nonlocal good, good_short
        first, last = chain[0], chain[-1]
        if last < 0:
            key = first, ~last
            # Right saturation. In the integer case all inputs are
            # already rays, so this union with the original is exact.
            w = union(weight, times(weight, h))
            if key not in full:
                full[key] = w
            else:
                full[key] = union(full[key], w)
            if not any((~chain[k], chain[j]) in p
                       for j in range(0, len(chain), 2)
                       for k in range(j+3, len(chain), 2)):
                short[key] = union(short[key], w) if key in short else w
        for y, label in edges[last]:
            w = label if weight is None else times(weight, label)
            if y == first:
                if inside(w, h):
                    continue
                good = False
                if not any((~chain[k], chain[j]) in p and
                           abs(k-j) not in (1, len(chain)-1)
                           for j in range(0, len(chain), 2)
                           for k in range(1, len(chain), 2)):
                    good_short = False
            elif y not in chain:
                visit(chain+(y,), w)

    for i in range(n):
        visit((i,), None)
    require(good == good_short == (reached is not None), 'cycle test', p, initial, h)
    if good:
        require(reached == full == short, 'least extension', p, initial, h)
    return good


def symmetric(n, degree, cases):
    perms = list(permutations(range(degree)))
    group = range(len(perms))
    table = [[perms.index(tuple(a[i] for i in b)) for b in perms] for a in perms]
    inv = [row.index(0) for row in table]

    def prod(a, b):
        return frozenset(table[x][y] for x in a for y in b)

    def single(a):
        return frozenset([a])

    normals = []
    for mask in range(1, 1 << len(group), 2):
        h = frozenset(i for i in group if mask & (1 << i))
        if prod(h, h) == h and all(prod(single(x), h) == prod(h, single(x)) for x in group):
            normals.append(h)
    passed = count = 0
    for entries in cases:
        p = regular(n, entries)
        if p is None:
            continue
        holes = [(i, l) for i in range(n) for l in range(n) if (l, i) not in p]
        # Every hole subset on the smaller groups. A fixed set of
        # singleton and mixed requests on the noncommutative examples.
        if degree < 3:
            options = [frozenset(i for i in group if k & (1 << i))
                       for k in range(1 << len(group))]
        else:
            options = [frozenset(), *map(single, group), frozenset([2, 3]), frozenset(group)]
        for h in normals:
            for choice in product(options, repeat=len(holes)):
                a = {(i, l): prod(single(inv[s]), h) for (l, i), s in p.items()}
                a.update({pair: subset for pair, subset in zip(holes, choice) if subset})
                passed += compare(n, p, a, single, prod, frozenset.union, frozenset.issubset, h)
                count += 1
    print(f'{n}x{n} S{degree}  {count} checked  {passed} feasible  {count-passed} infeasible')
    require(count > 0 and passed > 0, 'empty test')


def integers():
    # Every triple-label set is a ray [a,infinity) in the integers.
    # An intervening matrix edge is one integer. Both sums and
    # translations take minima to sums of minima. Union takes min.
    count = passed = 0
    for entries in product((None, -1, 0, 1), repeat=4):
        p = regular(2, entries)
        if p is None:
            continue
        holes = [(i, l) for i in range(2) for l in range(2) if (l, i) not in p]
        for h in (1, 2, 3):
            for choice in product((None, -2, 0, 1, 3), repeat=len(holes)):
                a = {(i, l): h-s for (l, i), s in p.items()}
                a.update({key: val for key, val in zip(holes, choice) if val is not None})
                passed += compare(2, p, a, int, int.__add__, min, int.__ge__, h)
                count += 1
    print(f'2x2 Z   {count} checked  {passed} feasible  {count-passed} infeasible')
    require(0 < passed < count, 'missing outcome')


if __name__ == '__main__':
    symmetric(2, 2, product((None, 0, 1), repeat=4))
    symmetric(3, 1, product((None, 0), repeat=9))
    symmetric(2, 3, [(1, None, None, 4), (1, 2, 3, None), (1, 3, 2, 5)])
    integers()
    print('PASS for the full and reduced tests, including every feasible least extension.')
