#!/usr/bin/env python3
"""Bounded, deterministic checks of the no-four-cycle constructions.

Standard library only. Run with python3 -IB families.py or -IBO families.py.
All checks use explicit exceptions, including the deliberately bad controls.
"""

from itertools import combinations, product


class CheckError(RuntimeError):
    pass


def need(condition, message):
    if not condition:
        raise CheckError(message)


def rejects(action, label):
    try:
        action()
    except CheckError:
        return
    raise CheckError("negative control escaped: " + label)


class Group:
    """An explicitly enumerated product of cyclic groups."""

    def __init__(self, moduli, tabulate=True):
        self.moduli = moduli
        self.coordinates = list(product(*(range(n) for n in moduli)))
        self.order = len(self.coordinates)
        self.vertices = set(range(self.order))
        index = {v: i for i, v in enumerate(self.coordinates)}
        self.index = index
        self.add = [
            [index[tuple((a + b) % n for a, b, n in zip(x, y, moduli))]
             for y in self.coordinates]
            for x in self.coordinates
        ] if tabulate else Addition(self)
        self.neg = [index[tuple(-a % n for a, n in zip(x, moduli))]
                    for x in self.coordinates]

    def total(self, terms):
        result = 0
        for term in terms:
            result = self.add[result][term]
        return result


class Addition:
    """Compute only requested sums for the larger cycle groups."""

    def __init__(self, group):
        self.group = group

    def __getitem__(self, x):
        return AdditionRow(self.group, x)


class AdditionRow:
    def __init__(self, group, x):
        self.group, self.x = group, x

    def __getitem__(self, y):
        group = self.group
        return group.index[tuple((a + b) % n for a, b, n in
                                 zip(group.coordinates[self.x],
                                     group.coordinates[y], group.moduli))]


class Quotient:
    """(K + Z^2)/<(A,2,0),(B,0,2)> in canonical coordinates."""

    def __init__(self, group, a, b):
        self.order = 4 * group.order
        self.vertices = set(range(self.order))
        coords = list(product(range(group.order), range(2), range(2)))
        index = {v: i for i, v in enumerate(coords)}
        self.coordinates = coords
        self.add = []
        for h, i, j in coords:
            row = []
            for hh, ii, jj in coords:
                hhh = group.add[h][hh]
                if i + ii >= 2:
                    hhh = group.add[hhh][group.neg[a]]
                if j + jj >= 2:
                    hhh = group.add[hhh][group.neg[b]]
                row.append(index[(hhh, (i + ii) % 2, (j + jj) % 2)])
            self.add.append(row)
        self.neg = [row.index(0) for row in self.add]
        for h in group.vertices:
            for hh in group.vertices:
                need(self.add[4 * h][4 * hh] == 4 * group.add[h][hh],
                     "K does not embed as specified")
        need(self.add[2][2] == 4 * group.neg[a], "wrong sign of 2e")
        need(self.add[1][1] == 4 * group.neg[b], "wrong sign of 2f")
        for x in self.vertices:
            need(self.add[0][x] == x, "quotient identity")
            need(self.add[x][self.neg[x]] == 0, "quotient inverse")
            for y in self.vertices:
                need(self.add[x][y] == self.add[y][x], "quotient commutativity")
        # Exhaustive associativity for the fully enumerated small groups.
        if group.order <= 4:
            for x in self.vertices:
                for y in self.vertices:
                    xy = self.add[x][y]
                    for z in self.vertices:
                        need(self.add[xy][z] == self.add[x][self.add[y][z]],
                             "quotient associativity")


def cayley(group, directions):
    need(0 not in directions, "zero direction")
    need({group.neg[s] for s in directions} == directions,
         "directions not inverse closed")
    return {x: {group.add[x][s] for s in directions}
            for x in group.vertices}


def induced(graph, vertices):
    return {x: graph[x] & vertices for x in vertices}


def connected(graph):
    if not graph:
        return False
    seen = {next(iter(graph))}
    stack = list(seen)
    while stack:
        for y in graph[stack.pop()]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == len(graph)


def four_cycle(graph):
    pairs = set()
    for neighbors in graph.values():
        for pair in combinations(sorted(neighbors), 2):
            if pair in pairs:
                return True
            pairs.add(pair)
    return False


def degree(graph, expected):
    need(all(len(neighbors) == expected for neighbors in graph.values()),
         "incorrect graph degree")


def tight(host, visible, k, d):
    degree(host, d)
    degree(induced(host, visible), k)
    omitted = set(host) - visible
    need(omitted and visible, "partition must be proper")
    need(all(not (host[w] & omitted) for w in omitted),
         "omitted set not independent")
    need(len(omitted) * d == len(visible) * (d - k), "tightness count")


def cycles():
    for r in range(1, 161):
        group = Group((4 * r,), False) if r % 2 else Group((2 * r, 2), False)
        b = group.index[(1,)] if r % 2 else group.index[(1, 0)]
        a = group.index[(2 * r,)] if r % 2 else group.index[(0, 1)]
        image = (lambda v: v[0] % 4) if r % 2 else (
            lambda v: (v[0] + 2 * v[1]) % 4)
        omitted = {x for x, v in enumerate(group.coordinates) if image(v) == 0}
        visible = group.vertices - omitted
        directions = {b, group.neg[b], a}
        need(len(directions) == 3, "cycle direction collision")
        # Avoid a quadratic group table at the large cycle orders.
        host = cayley(group, directions)
        graph = induced(host, visible)
        tight(host, visible, 2, 3)
        need(connected(graph), "cycle disconnected")
        need(not four_cycle(graph), "cycle has a four-cycle")
        step = group.total((b, b, a))
        orbit, traversal = [], []
        w = 0
        while w not in orbit:
            orbit.append(w)
            path = [group.total((w,) + (b,) * i) for i in (1, 2, 3)]
            need(all(path[i + 1] in graph[path[i]] for i in range(2)),
                 "cycle path has a missing edge")
            next_w = group.add[w][step]
            need(group.add[next_w][b] in graph[path[-1]],
                 "cycle path join has a missing edge")
            traversal.extend(path)
            w = next_w
        need(w == 0 and set(orbit) == omitted, "increment fails to generate W")
        need(len(traversal) == 3 * r and set(traversal) == visible,
             "cycle paths do not partition visible vertices")
    return 160


def quartic():
    group = Group((6, 6, 6))
    axes = [group.index[tuple(int(i == j) for i in range(3))] for j in range(3)]
    directions = set(axes) | {group.neg[a] for a in axes}
    host = cayley(group, directions)
    omitted = {x for x, v in enumerate(group.coordinates)
               if len({c % 2 for c in v}) == 1}
    visible = group.vertices - omitted
    graph = induced(host, visible)
    need((len(omitted), len(visible)) == (54, 162), "quartic partition sizes")
    tight(host, visible, 4, 6)
    need(connected(graph), "quartic example disconnected")
    need(not four_cycle(graph), "quartic example has a four-cycle")
    # The proof's K is generated here, rather than inferred from parity.
    generators = {group.add[a][a] for a in axes} | {group.total(axes)}
    subgroup, stack = {0}, [0]
    while stack:
        x = stack.pop()
        for s in generators:
            y = group.add[x][s]
            if y not in subgroup:
                subgroup.add(y)
                stack.append(y)
    need(subgroup == omitted, "quartic generated K differs from W")
    cosets = {frozenset(group.add[x][h] for h in subgroup) for x in group.vertices}
    need(len(cosets) == 4, "quartic quotient index")
    need(all(group.add[x][x] in subgroup for x in group.vertices),
         "quartic quotient is not Klein four")
    need(all(sum(y in omitted for y in host[x]) == 2 for x in visible),
         "quartic visible-to-omitted degree")
    return graph


def valid_offsets(group, p, q):
    need(all(x != y for x, y in zip(p, q)), "duplicate layer offsets")
    need(group.total(p + q) == 0, "nonzero sum of layer offsets")


def converse(group, p, q, quotient):
    valid_offsets(group, p, q)
    reps = (0, 2, 3)  # 0, e, e+f; the omitted coset is f.
    mapping = {(h, j): quotient.add[4 * h][reps[j]]
               for h in group.vertices for j in range(3)}
    visible = set(mapping.values())
    need(len(visible) == 3 * group.order, "layer embedding collision")
    expected = {x: set() for x in visible}
    directions = set()
    for j in range(3):
        jj = (j + 1) % 3
        delta = quotient.add[reps[jj]][quotient.neg[reps[j]]]
        first, second = (quotient.add[delta][4 * t] for t in (p[j], q[j]))
        need(first != second and quotient.neg[first] == second,
             "signed generator pair fails")
        directions.update((first, second))
        for h in group.vertices:
            for t in (p[j], q[j]):
                x, y = mapping[(h, j)], mapping[(group.add[h][t], jj)]
                expected[x].add(y)
                expected[y].add(x)
    need(len(directions) == 6, "six directions are not distinct")
    need({s % 4 for s in directions} == {1, 2, 3},
         "generator pairs have incorrect quotient classes")
    need(quotient.vertices - visible == {4 * h + 1 for h in group.vertices},
         "wrong omitted coset")
    host = cayley(quotient, directions)
    actual = induced(host, visible)
    need(actual == expected, "converse has extra or missing visible edges")
    tight(host, visible, 4, 6)
    if connected(expected):
        need(connected(host), "connected input gives disconnected host")
    return connected(expected), four_cycle(expected)


def families():
    counts = {"cases": 0, "connected": 0, "disconnected": 0,
              "with_four_cycle": 0, "without_four_cycle": 0,
              "connected_without_four_cycle": 0}
    # Exhaust all six offsets for orders <=4. Larger cyclic groups use the
    # explicit bounded slice p1=p2=0, with every other offset enumerated.
    for moduli in ((2,), (3,), (4,), (2, 2), (5,), (6,), (7,)):
        group = Group(moduli)
        pairs = [(p, q) for p in group.vertices for q in group.vertices if p != q]
        first = pairs if group.order <= 4 else [(0, q) for q in range(1, group.order)]
        cache = {}
        for pair1, pair2, pair3 in product(first, first, pairs):
            p = (pair1[0], pair2[0], pair3[0])
            q = (pair1[1], pair2[1], pair3[1])
            if group.total(p + q) != 0:
                continue
            a, b = group.add[p[0]][q[0]], group.add[p[1]][q[1]]
            key = (a, b)
            if key not in cache:
                cache[key] = Quotient(group, a, b)
            is_connected, has_square = converse(group, p, q, cache[key])
            counts["cases"] += 1
            counts["connected" if is_connected else "disconnected"] += 1
            counts["with_four_cycle" if has_square else "without_four_cycle"] += 1
            if is_connected and not has_square:
                counts["connected_without_four_cycle"] += 1
    need(all(counts[key] > 0 for key in counts), "systematic coverage category empty")
    return counts


def negative_controls(graph):
    group = Group((3,))
    rejects(lambda: valid_offsets(group, (0, 0, 0), (0, 1, 2)), "duplicate offsets")
    rejects(lambda: valid_offsets(group, (0, 0, 0), (1, 1, 2)), "offset sum")
    wrong = Quotient(group, group.neg[1], group.neg[1])
    rejects(lambda: converse(group, (0, 0, 0), (1, 1, 1), wrong), "relation signs")
    damaged = {x: set(neighbors) for x, neighbors in graph.items()}
    x = next(iter(damaged))
    y = next(iter(damaged[x]))
    damaged[x].remove(y)
    damaged[y].remove(x)
    rejects(lambda: degree(damaged, 4), "removed edge")
    two_triangles = {x: {3 * (x // 3) + j for j in range(3)} - {x} for x in range(6)}
    degree(two_triangles, 2)
    rejects(lambda: need(connected(two_triangles), "disconnected"), "connectedness")
    square = {i: {(i - 1) % 4, (i + 1) % 4} for i in range(4)}
    need(four_cycle(square), "four-cycle detector missed C4")
    need(four_cycle({i: set(range(4)) - {i} for i in range(4)}),
         "four-cycle detector missed a cycle with chords")
    return 7


def main():
    cycle_count = cycles()
    graph = quartic()
    counts = families()
    controls = negative_controls(graph)
    print("PASS: cycles r=1..%d; quartic N=216, n=162, |K|=54, quotient V4; "
          "%s; negative controls=%d"
          % (cycle_count, counts, controls))


if __name__ == "__main__":
    main()
