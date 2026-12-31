"""Exact checks of the tight-cut homotopy formula over F_2. Python 3.10+."""

from collections import Counter, defaultdict
from itertools import combinations


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


def bits(x):
    while x:
        low = x & -x
        yield low
        x ^= low


def union(rows):
    out = 0
    for row in rows:
        out |= row
    return out


def matching_list(vertices, ends):
    def enumerate_at(left):
        if not left:
            yield 0
            return
        first = left & -left
        for e, pair in ends.items():
            if pair & first and not pair & ~left:
                for rest in enumerate_at(left ^ pair):
                    yield e | rest

    return tuple(enumerate_at(vertices))


def homology(cells):
    """Reduced or relative binary chains. Exponent = simplex dimension + 1."""
    dimensions = Counter(cell.bit_count() for cell in cells)
    pivots = {}
    for cell in cells:
        boundary = {cell ^ bit for bit in bits(cell) if cell ^ bit in cells}
        while boundary:
            pivot = max(boundary)
            if pivot not in pivots:
                pivots[pivot] = boundary
                dimensions[cell.bit_count()] -= 1
                dimensions[cell.bit_count() - 1] -= 1
                break
            boundary ^= pivots[pivot]
    require(min(dimensions.values(), default=0) >= 0, dimensions)
    return +dimensions


def all_supports(matchings):
    """Taylor chains split by exact edge union, before any geometric calculation."""
    unions = [0]
    for matching in matchings:
        unions += [s | matching for s in unions]
    buckets = defaultdict(set)
    for family, support in enumerate(unions):
        if family:
            buckets[support].add(family)
    return buckets


def actual(support, families):
    # Faces of the Alexander-dual nerve are sets of matchings missing an edge.
    # Relative to that nerve, the full simplex has just the covering sets left.
    # A relative class on q-element sets gives reduced H_(|support|-q-1) of X.
    return Counter({support.bit_count() - q: v for q, v in homology(families).items()})


def join(a, b):
    answer = Counter()
    for i, u in a.items():
        for j, v in b.items():
            answer[i + j] += u * v
    return answer


def one_shore(vertices, ends):
    reached = vertices & -vertices
    while True:
        more = reached | union(x for x in ends.values() if x & reached)
        if more == reached:
            return reached
        reached = more


def bipartite(vertices, ends):
    # Called only for a connected graph.
    layers = [vertices & -vertices, 0]
    reached = layers[0]
    i = 0
    while vertices & ~reached:
        if any(x & ~layers[i] == 0 for x in ends.values()):
            return False
        hood = union(x for x in ends.values() if x & layers[i])
        layers[1 - i] |= hood & ~layers[i]
        require(reached != layers[0] | layers[1], "disconnected")
        reached = layers[0] | layers[1]
        i = 1 - i
    return all(x & layers[0] and x & layers[1] for x in ends.values())


def full_faces(ends, matchings, restrictions):
    """Intersect odd-cut equality sets and retain proper faces of full support."""
    top = frozenset(matchings)
    full = {top}
    support = union(ends)
    for restriction in restrictions:
        full |= {f & restriction for f in full if union(f & restriction) == support}
    full.remove(top)
    # Enumerate chains by adjoining one new largest element.
    chains = {0}
    previous = []
    for i, face in enumerate(sorted(full, key=len)):
        below = union(1 << j for j, f in enumerate(previous) if f < face)
        chains |= {s | (1 << i) for s in chains if not s & ~below}
        previous.append(face)
    return homology(chains), bool(full)


def predict(vertices, ends, counts):
    """Return the component and brick counts and the join of all D(P_B)."""
    component = one_shore(vertices, ends)
    cut = None
    if component != vertices:
        shore = component
    else:
        if bipartite(vertices, ends):
            return 1, 0, Counter({0: 1}), False
        matchings = matching_list(vertices, ends)
        require(union(matchings) == union(ends), "missing matching support")
        restrictions = set()
        first = vertices & -vertices
        rest = list(bits(vertices ^ first))
        for size in range(3, vertices.bit_count() - 2, 2):
            for shore_rest in combinations(rest, size - 1):
                shore = first | union(shore_rest)
                crossing = union(e for e, x in ends.items() if (x & shore).bit_count() == 1)
                face = frozenset(m for m in matchings if (m & crossing).bit_count() == 1)
                if len(face) == len(matchings):
                    cut = crossing
                    break
                if union(face) == union(ends):
                    restrictions.add(face)
            if cut is not None:
                break
        if cut is None:
            d, extra = full_faces(ends, matchings, restrictions)
            return 1, 1, d, extra
        counts["tight splits"] += 1
    result = []
    for keep in (shore, vertices ^ shore):
        new = {e: x for e, x in ends.items() if not x & ~keep}
        if cut is not None:
            pin = 1 << vertices.bit_length()
            new.update({e: (ends[e] & keep) | pin for e in bits(cut)})
            keep |= pin
        result.append(predict(keep, new, counts))
    (c, b, x, u), (cc, bb, y, v) = result
    return c + cc - int(cut is not None), b + bb, join(x, y), u or v


def examine(order, pairs, counts, *, all_graphs=False):
    vertices = (1 << order) - 1
    ends = {1 << i: (1 << u) | (1 << v) for i, (u, v) in enumerate(pairs)}
    require(all(x.bit_count() == 2 and x & ~vertices == 0 for x in ends.values()), "edges")
    matchings = matching_list(vertices, ends)
    buckets = all_supports(matchings)
    for support, families in buckets.items():
        sub = {e: ends[e] for e in bits(support)}
        c, b, d, extra = predict(vertices, sub, counts)
        target = join(Counter({order - c + b - 1: 1}), d)
        found = actual(support, families)
        require(found == target, (sub, c, b, found, target))
        counts["allowed supports"] += 1
        counts["support families"] += len(families)
        counts["nonempty brick factors"] += int(extra)
        counts["contractible or acyclic supports"] += int(not found)
    if all_graphs:
        for graph in range(1 << len(ends)):
            allowed = union(m for m in matchings if not m & ~graph)
            require((graph in buckets) == bool(allowed and graph == allowed), "support")
            counts["labeled graphs"] += 1
            if graph != allowed and allowed:
                counts["cones from disallowed edges"] += 1
                # Toggle a disallowed edge and verify that the forbidden family is unchanged.
                other = graph ^ ((graph ^ allowed) & -(graph ^ allowed))
                require(all(bool(m & ~graph) == bool(m & ~other) for m in matchings), "cone")
    require(union(ends) in buckets, "example lacks full support")
    return actual(union(ends), buckets[union(ends)])


def main():
    counts = Counter()
    for order in (4, 6):
        examine(order, combinations(range(order), 2), counts, all_graphs=True)
    print("Complete hosts on four and six vertices")
    for key in sorted(counts):
        print(key, counts[key])

    # Extra hosts exercise parallel edges, nontrivial products, and hidden facets.
    extras = Counter()
    cycle = [(j, (j + 1) % 4) for j in range(4)]
    double = cycle + [(0, 1), (0, 1), (1, 2)]
    require(examine(4, double, extras) == {2: 1}, "parallel")
    k4 = list(combinations(range(4), 2))
    require(examine(8, k4 + [(i + 4, j + 4) for i, j in k4], extras) == {7: 1}, "product")
    # Three internally disjoint length-three paths between a common pair of ends.
    theta = [(i, j) for a in (2, 4, 6) for i, j in ((0, a), (a, a + 1), (a + 1, 1))]
    require(examine(8, theta, extras) == {6: 1}, "non-Hamiltonian bipartite")
    petersen = ([(i, (i + 1) % 5) for i in range(5)]
                + [(i + 5, (i + 2) % 5 + 5) for i in range(5)]
                + [(i, i + 5) for i in range(5)])
    require(examine(10, petersen, extras) == {10: 5}, "Petersen")
    print("Additional allowed supports", extras["allowed supports"])


if __name__ == "__main__":
    main()
