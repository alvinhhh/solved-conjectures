#!/usr/bin/env python3
"""Exact finite comparisons for the natural, shift, primary and Otto tests.

The reference relations search the defining witnesses directly. A shift
search terminates when the pair of positive powers first repeats. These
finite comparisons do not prove the infinite claims or measure the
asymptotic complexity of the recognition algorithms.
"""
from itertools import product


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def associative(t):
    s = range(len(t))
    return all(t[t[a][b]][c] == t[a][t[b][c]] for a, b, c in product(s, repeat=3))


def extend(t):
    n = len(t)
    for e in range(n):
        if all(t[e][a] == a == t[a][e] for a in range(n)):
            return t, e
    return tuple(row + (i,) for i, row in enumerate(t)) + (tuple(range(n+1)),), n


def direct(t, s):
    """Four relations evaluated on S with witnesses in S^1."""
    u = range(len(t))
    natural, shift, primary, otto = (set() for _ in range(4))
    for x, y in product(s, repeat=2):
        gs = [g for g in u if t[x][g] == t[g][y]]
        hs = [h for h in u if t[y][h] == t[h][x]]
        if gs and hs:
            otto.add((x, y))
        if any(t[t[h][x]][g] == y and t[t[g][y]][h] == x for g in gs for h in hs):
            natural.add((x, y))
        if any(t[g][h] == x and t[h][g] == y for g, h in product(u, repeat=2)):
            primary.add((x, y))
        possible = {(t[g][h], t[h][g]) for g in gs for h in hs}
        a, b = x, y
        seen = set()
        while (a, b) not in seen:
            if (a, b) in possible:
                shift.add((x, y))
                break
            seen.add((a, b))
            a, b = t[a][x], t[b][y]
    return natural, shift, primary, otto


def reach(graph, start):
    visited = {start}
    todo = [start]
    while todo:
        for v in graph[todo.pop()]:
            if v not in visited:
                visited.add(v)
                todo.append(v)
    return visited


def graph_pair(t, s, one):
    # Generate T as a monoid and discard redundant labels, including 1.
    generated, letters = {one}, []
    for x in s:
        if x not in generated:
            letters.append(x)
            todo = list(generated)
            while todo:
                a = todo.pop()
                for g in letters:
                    if t[a][g] not in generated:
                        generated.add(t[a][g])
                        todo.append(t[a][g])
    require(len(generated) == len(t), 'failed to generate the monoid')
    graph = {p: set() for p in product(s, repeat=2)}
    back = {p: set() for p in graph}
    for a, b in graph:
        for g in letters:
            src, dst = (t[g][a], b), (a, t[b][g])
            graph[src].add(dst)
            back[dst].add(src)
    return graph, back


def class_graph(t, e):
    """One chosen transport per idempotent, then the local groups."""
    u = range(len(t))
    arrows, loops = {}, {}
    for p, q in product(u, repeat=2):
        i, j = t[p][q], t[q][p]
        if t[i][p] != p or t[q][i] != q:
            continue
        require(i in e and j in e, 'arrow endpoints')
        arrows[i, j] = (p, q)
        if i == j:
            require(p not in loops or loops[p] == (q, i), 'inverse not unique')
            loops[p] = (q, i)
    roots = {i: min(j for j in e if (i, j) in arrows) for i in e}
    require(all(roots[i] == roots[j] for i, j in arrows), 'inconsistent root')
    chart = {x: set() for x in u}
    local = {x: set() for x in u}
    graph = {x: set() for x in u}

    def attach(dest, i, p, q):
        for x in u:
            if t[i][x] == t[x][i] == x:
                y = t[t[q][x]][p]
                dest[x].add(y)
                graph[x].add(y)
                graph[y].add(x)

    for i, j in roots.items():
        attach(chart, i, *arrows[i, j])
    for p, (q, i) in loops.items():
        attach(local, i, p, q)
    return chart, local, graph


def shift_graph(t, s, one):
    """Identify the direct limit with the stable image of left multiplication."""
    u = range(len(t))
    graph = {}
    for x in s:
        seen, z = set(), one
        while z not in seen:
            seen.add(z)
            z = t[x][z]
        cycle = {z}
        z = t[x][z]
        while z not in cycle:
            cycle.add(z)
            z = t[x][z]
        i, = [z for z in cycle if t[z][z] == z]
        vertices = set(t[i])
        sigma = {a: t[x][a] for a in vertices}
        require(set(sigma.values()) == vertices, 'stable image')
        graph[x] = i, vertices, sigma
    pairs = set()
    for x, y in product(s, repeat=2):
        i, a, sigma = graph[x]
        _, b, tau = graph[y]
        if len(a) != len(b):
            continue
        for v in b:
            # A label-preserving map is determined by the image v of i.
            if t[v][i] != v:
                continue
            image = {w: t[v][w] for w in a}
            if set(image.values()) != b:
                continue
            if all(tau[image[w]] == image[sigma[w]] for w in a):
                pairs.add((x, y))
                break
    return pairs


def check(table, name):
    n = len(table)
    s = range(n)
    require(n > 0 and all(len(r) == n and set(r) <= set(s) for r in table), name)
    require(associative(table), ('associativity', name))
    t, one = extend(table)
    u = range(len(t))
    e = {a for a in u if t[a][a] == a}
    f = e & set(s)
    natural, shift, primary, otto = direct(t, s)
    graph, back = graph_pair(t, s, one)

    def demand(test, reason):
        require(test, (name, reason, table))

    def local(a, b):
        return t[a][b] == b == t[b][a]

    def rectangular(a):
        return bool(a) and a <= f and all(t[t[x][y]][x] == x for x, y in product(a, repeat=2))

    chart, local_group, edges = class_graph(t, e)
    demand(shift_graph(t, s, one) == shift, 'labelled graph')
    left = [{t[a][x] for a in u} for x in u]
    right = [set(t[x]) for x in u]
    l = [{a for a in u if left[x] == left[a]} for x in u]
    r = [{b for b in u if right[x] == right[b]} for x in u]
    d = [set().union(*(l[b] for b in r[x])) for x in u]
    regular = {x for x in s if any(t[t[x][z]][x] == x for z in s)}
    all_idem = regular == f
    has_diag = all(len(d[x] & e) <= 1 for x in u)
    is_d = all_idem
    classes = 0
    for x in s:
        nx = {y for y in s if (x, y) in natural}
        demand(reach(edges, x) == nx, 'transport graph')
        reachable = set().union(*(local_group[v] for v in chart[x]))
        demand({y for y in u if chart[y] & reachable} == nx, 'three edges')
        cx = reach(graph, (x, x)) & reach(back, (x, x))
        demand(cx <= set(product(l[x], r[x])), 'component location')
        project = {}
        for a, b in product(l[x], r[x]):
            values = {t[g][b] for g in u if t[g][x] == a}
            demand(len(values) == 1 and values == {t[a][h] for h in u if t[x][h] == b},
                   'unambiguous projection')
            project[a, b] = next(iter(values))
        demand({project[c] for c in cx} == nx, 'component image')
        demand(set(project.values()) == d[x], 'Green image')
        supports = {a for a in e if local(a, x)}
        minima = {a for a in supports if not any(b != a and local(a, b) for b in supports)}
        demand(min(supports, key=lambda a: len(right[a])) in minima, 'selection by ideal size')
        for a in minima:
            classes += 1
            split = {t[t[q][x]][p] for p, q in product(u, repeat=2)
                     if t[p][q] == a and t[a][p] == p and t[q][a] == q}
            demand(split == nx, 'one idempotent formula')
            if all_idem:
                dx = {t[b][x] for b in d[a]}
                xd = {t[x][b] for b in d[a]}
                demand({t[y][p] for y in dx for p in d[a]} == nx, 'rectangle image')
                demand(len(nx) == len(dx)*len(xd), 'rectangle size')
                is_d = is_d and len(d[x]) == len(dx)*len(xd)
            if any(t[g][x] != t[x][g] for g in l[a] & r[a]):
                has_diag = False

    demand(is_d == all((x, y) in natural for x in s for y in d[x]), 'finite D criterion')
    demand(has_diag == (len(natural) == n), 'finite diagonal criterion')
    demand((len(natural) == n*n) == rectangular(set(s)), 'universal natural')
    central = all(t[x][a] == t[a][x] or not local(t[t[b][a]][c], x)
                  for x, a, b, c in product(s, repeat=4))
    demand(central == (len(natural) == n), 'local centralizer')
    ideal = all(t[x][a] in f and t[a][x] in f for a in f for x in s)
    demand((len(shift) == n*n) == (ideal and rectangular(f)), 'universal shift')
    demand((len(primary) == n*n) == rectangular(set(s)), 'universal primary')
    fixed = all(any(t[x][p] == p for p in s) and any(t[q][x] == q for q in s) for x in s)
    demand((len(otto) == n*n) == fixed, 'fixed points of translations')
    demand(primary <= shift <= otto and natural <= otto, 'relation containments')
    return classes, len(natural), len(shift), len(primary), len(otto)


def examples():
    for kills in (False, True):
        def mul(x, y):
            if x == 4 or y == 4:
                return 4
            if y < 2:
                return y if x < 2 else 2 + y
            return y if x < 2 and not kills else 4
        yield 'right-zero action ' + ('annihilating' if kills else 'trivial'), tuple(
            tuple(mul(x, y) for y in range(5)) for x in range(5))
    # Composition on all maps of a three-element set.
    maps = list(product(range(3), repeat=3))
    for name, family in [('S3', [g for g in maps if len(set(g)) == 3]), ('T3', maps)]:
        ids = {a: i for i, a in enumerate(family)}
        yield name, tuple(tuple(ids[tuple(x[y[z]] for z in range(3))] for y in family)
                          for x in family)
    yield 'matrix units', tuple(tuple(2*(x//2)+y%2
                                      if x < 4 and y < 4 and x%2 == y//2 else 4
                                      for y in range(5)) for x in range(5))
    yield 'rectangle', tuple(tuple((x//3)*3+y%3 for y in range(6)) for x in range(6))


def main():
    totals = []
    formulas = 0
    for n in range(1, 4):
        count = 0
        for cells in product(range(n), repeat=n*n):
            t = tuple(cells[i:i+n] for i in range(0, n*n, n))
            if associative(t):
                count += 1
                formulas += check(t, (n, count))[0]
        totals.append(count)
    require(totals == [1, 8, 113], 'incomplete enumeration')
    print('Labelled associative tables of orders 1..3:', totals)
    print('Checks of the class formula across all minimum supports:', formulas)
    for name, t in examples():
        values = check(t, name)
        print(name, 'order', len(t), 'related pairs (natural, shift, primary, Otto)', values[1:])
    print('PASS: finite comparisons only')


if __name__ == '__main__':
    main()
