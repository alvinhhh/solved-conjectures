"""Check the two cycle-rank lists against linear orders and exact variances.

An allowed permutation maps each vertex to itself or a neighbor. Its weight
is x raised to its number of cycles times y raised to its number of fixed
points. An excedance is an image later than its preimage in the given order.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial


def check(condition, *details):
    if not condition:
        raise AssertionError(details)


def cycles_of(graph):
    """Start at the least vertex and retain one of the two traversals."""
    def extend(path):
        for v in graph[path[-1]]:
            if v == path[0] and len(path) >= 3 and path[1] < path[-1]:
                yield path
            elif v > path[0] and v not in path:
                yield from extend(path + (v,))

    for u in range(len(graph)):
        yield from extend((u,))


def arcs(cycle):
    return tuple(zip(cycle, cycle[1:] + cycle[:1]))


def dot(a, z):
    return sum(x * y for x, y in zip(a, z))


def minor(matrix, i, j):
    return tuple(row[:j] + row[j+1:] for k, row in enumerate(matrix) if k != i)


def det(matrix):
    if not matrix:
        return 1
    return sum((-1)**j * x * det(minor(matrix, 0, j))
               for j, x in enumerate(matrix[0]) if x)


def candidate_lists(bounds, rows, h, feasible):
    """Use strict coordinate bounds for minima and signed slack systems for maxima."""
    r = len(bounds)
    if r == 0:
        return {()}, {()}
    ranges = [range(-min(b, h-1), min(b, h-1)+1) for b in bounds]
    small = {z for z in product(*ranges) if feasible(z)}
    large = set()
    for system in combinations(rows, r):
        matrix, limits = zip(*system)
        d = det(matrix)
        if not d:
            continue
        adj = [tuple((-1)**(i+j) * det(minor(matrix, i, j)) for i in range(r))
               for j in range(r)]
        # A basis cannot use both signs of a row. Move the signs to the right.
        # Parity forces even slack, and the opposite inequality gives t <= 2b.
        choices = [{s * (b-t) for s in (-1, 1) for t in range(0, min(h, 2*b+1), 2)}
                   for b in limits]
        for rhs in product(*choices):
            nums = [dot(row, rhs) for row in adj]
            if all(x % d == 0 for x in nums):
                z = tuple(x // d for x in nums)
                if feasible(z):
                    large.add(z)
    return small, large


def law(graph, cycles, x, y):
    """Partition by the cycle containing the least remaining vertex."""
    @lru_cache(None)
    def moments(vertices):
        if not vertices:
            return 1, 0, 0
        u = min(vertices)
        m, f, g = moments(vertices - {u})
        total, first, second = (x*y*m, x*y*(f+m), x*y*(g+2*f+m))
        for v in graph[u] & vertices:
            a, b, c = moments(vertices - {u, v})
            total, first, second = total+x*a, first+x*b, second+x*c
        for cycle in cycles:
            if u in cycle and vertices.issuperset(cycle):
                a, b, c = moments(vertices.difference(cycle))
                total, first, second = total+2*x*a, first+2*x*b, second+2*x*c
        return total, first, second

    vertices = frozenset(range(len(graph)))
    total, first, second = moments(vertices)
    weights = [2*x*moments(vertices.difference(c))[0] / total for c in cycles]
    return total, second/total - (first/total)**2, weights


def image_counts(graph):
    """Assign distinct allowed images directly. Every transposition contributes one."""
    n = len(graph)
    images = [None] * n
    allowed = [sorted(neighbors | {i}) for i, neighbors in enumerate(graph)]
    # Every image must be used by the last row that can take it.
    due = [0] * n
    for v in range(n):
        due[max(allowed[v])] |= 1 << v
    counts = Counter()

    def visit(i, used):
        if i < n:
            for v in allowed[i]:
                extended = used | (1 << v)
                if extended == used or due[i] & ~extended:
                    continue
                images[i] = v
                visit(i+1, extended)
            return
        seen = set()
        cycles = fixed = swaps = 0
        edges = []
        for u, v in enumerate(images):
            if u not in seen:
                cycles += 1
                w = u
                while w not in seen:
                    seen.add(w)
                    w = images[w]
            if u == v:
                fixed += 1
            elif images[v] == u:
                swaps += u < v
            else:
                edges.append((u, v))
        counts[cycles, fixed, swaps, tuple(edges)] += 1

    visit(0, 0)
    return counts


def literal_law(n, counts, x, y):
    # Clear a common denominator before accumulating literal moments.
    scale = (x.denominator * y.denominator)**n
    terms = []
    for (cycles, fixed, swaps, edges), count in counts.items():
        mass = scale * x**cycles * y**fixed
        check(mass.denominator == 1, mass)
        terms.append((count * mass.numerator, swaps, edges))
    total = sum(m for m, _, _ in terms)

    def variance(pos):
        first = second = 0
        for m, swaps, edges in terms:
            e = swaps + sum(pos[u] < pos[v] for u, v in edges)
            first += m * e
            second += m * e**2
        return Fraction(total*second - first**2, total**2)

    return Fraction(total, scale), variance


def run(name, n, edges, chords, orders, long=False):
    graph = [set() for _ in range(n)]
    for u, v in edges:
        graph[u].add(v)
        graph[v].add(u)
    cycles = list(cycles_of(graph))
    walks = [arcs(c) for c in cycles]
    rows = [(tuple(int((u, v) in w) - int((v, u) in w) for u, v in chords),
             len(w)-2) for w in walks]
    r = len(chords)
    basis = []
    for i in range(r):
        (entry,) = [(j, a[i], b) for j, (a, b) in enumerate(rows)
                    if a[i] and sum(map(abs, a)) == 1]
        basis.append(entry)
    bounds = [b for _, _, b in basis]

    def feasible(z):
        return (all((v-b) % 2 == 0 for v, b in zip(z, bounds))
                and all(abs(dot(a, z)) <= b for a, b in rows))

    h = 2 * factorial(r)
    small, large = candidate_lists(bounds, rows, h, feasible)
    box = product(*(range(-b, b+1, 2) for b in bounds))
    full = {z for z in box if feasible(z)}
    check(small == {z for z in full if all(abs(v) < h for v in z)}, name, 'minimum list')

    # Test membership without solving systems, using the rank of all rows
    # whose nearer signed bound has slack strictly below the cutoff.
    def qualifies(z, cutoff):
        near = [a for a, b in rows if b - abs(dot(a, z)) < cutoff]
        return any(det(m) for m in combinations(near, r))

    check(large == {z for z in full if qualifies(z, h)}, name, 'maximum list')
    if long:
        check(small < full and large < full, name, 'cutoffs')
        check((16, 3) in large and not qualifies((16, 3), 1), name, 'positive slack')
        check(any(qualifies(z, h+1) for z in full - large), name, 'boundary slack')

    samples = []
    for order in orders:
        check(sorted(order) == list(range(n)), name, order)
        pos = [0] * n
        for i, u in enumerate(order):
            pos[u] = i
        circ = [sum(1 if pos[u] < pos[v] else -1 for u, v in w) for w in walks]
        z = tuple(s * circ[j] for j, s, _ in basis)
        check(circ == [dot(a, z) for a, _ in rows], name, order, z)
        samples.append((pos, z))
    check({z for _, z in samples} == full, name, 'feasibility')

    counts = image_counts(graph)
    for x, y in [(Fraction(1), Fraction(1)), (Fraction(2, 3), Fraction(5, 4))]:
        total, var_fix, weights = law(graph, cycles, x, y)
        mass, variance = literal_law(n, counts, x, y)
        check(mass == total, name, x, y, 'mass')
        q = {z: sum(w * dot(a, z)**2 for w, (a, _) in zip(weights, rows)) for z in full}
        observed = [(z, variance(pos)) for pos, z in samples]
        for z, value in observed:
            check(4*value == var_fix + q[z], name, x, y, z, value)
        if long and x == y == 1:
            # Slacks 2, 0, 6. Tight rows alone miss this near-maximum.
            peak = max(q.values())
            check(99 * peak < 100 * q[16, 3] < 100 * peak, name, 'near maximum')
        for best, candidates in [(min, small), (max, large)]:
            optimum = best(q[z] for z in candidates)
            actual = best(v for _, v in observed)
            winners = {z for z in candidates if q[z] == optimum}
            check(winners == {z for z, v in observed if v == actual}, name, x, y, best.__name__)
    print(f'{name}: rank {r}, {len(samples)} orders, {len(full)} vectors, '
          f'lists {len(small)}/{len(large)}')


def main():
    triangle = [(0, 1), (1, 2), (2, 0)]
    cases = [
        ('forest', 5, [(0, 1), (1, 2), (1, 3)], []),
        ('pentagon with leaf', 6, [(i, (i+1) % 5) for i in range(5)] + [(0, 5)], [(0, 4)]),
        ('two triangles', 6, triangle + [(3, 4), (4, 5), (5, 3)], [(1, 2), (5, 4)]),
        ('diamond', 4, triangle + [(0, 3), (1, 3)], [(2, 1), (1, 3)]),
        ('K4', 4, list(combinations(range(4), 2)), [(1, 2), (1, 3), (2, 3)]),
        ('subdivided K4', 5, triangle + [(0, 3), (1, 3), (2, 4), (4, 3)],
         [(1, 2), (1, 3), (4, 3)]),
    ]
    for name, n, edges, chords in cases:
        run(name, n, edges, chords, permutations(range(n)))

    # Three paths from 0 to 1. Rotate 0 first. Each path can then have d
    # descents for any d from 0 through its number of internal vertices.
    # Place the last d internal vertices in reverse order after 1.
    paths = [[2], list(range(3, 20)), [20, 21]]
    edges = [edge for p in paths for edge in zip([0]+p, p+[1])]

    def witnesses():
        for cuts in product(*(range(len(p)+1) for p in paths)):
            before = [v for p, k in zip(paths, cuts) for v in p[:k]]
            after = [v for p, k in zip(paths, cuts) for v in reversed(p[k:])]
            yield [0] + before + [1] + after

    run('long theta', 22, edges, [(0, 3), (0, 20)], witnesses(), long=True)
    print('All exact checks passed.')


if __name__ == '__main__':
    main()
