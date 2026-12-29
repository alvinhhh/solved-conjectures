"""Check the small-surplus part by direct distances on unlabelled tree shapes."""
from functools import lru_cache
from itertools import combinations_with_replacement


def require(condition, details):
    if not condition:
        raise ArithmeticError(details)


@lru_cache(None)
def branches(h):
    # Root has an incoming edge, hence at most two children.
    if h == 0:
        return ((0, ()),)
    smaller = branches(h - 1)
    return ((0, ()),) + tuple(
        (1 + max(t[0] for t in kids), tuple(t[1] for t in kids))
        for size in (1, 2)
        for kids in combinations_with_replacement(smaller, size)
    )


def centered(d):
    a, odd = divmod(d, 2)
    if odd:
        halves = [tree for height, tree in branches(a) if height == a]
        yield from combinations_with_replacement(halves, 2)
    else:
        for size in (2, 3):
            for kids in combinations_with_replacement(branches(a - 1), size):
                if sum(h == a - 1 for h, _ in kids) >= 2:
                    yield (tuple(tree for _, tree in kids),)


def build(roots):
    adj = []

    def add(tree, parent):
        x = len(adj)
        adj.append([])
        if parent is not None:
            adj[x].append(parent)
            adj[parent].append(x)
        for child in tree:
            add(child, x)

    add(roots[0], None)
    if len(roots) == 2:
        add(roots[1], 0)
    return adj


def ecc(adj, x, parent=None):
    return max((1 + ecc(adj, y, x) for y in adj[x] if y != parent), default=0)


def check(d):
    shapes = placements = feasible = equality = 0
    for roots in centered(d):
        shapes += 1
        graph = build(roots)
        n = len(graph)
        deg = list(map(len, graph))
        b, leaves = deg.count(2), deg.count(1)
        g = [3 + ecc(graph, x) for x in range(n)]
        require(max(g) == d + 3, roots)
        baseline = [int(i > 1) for i in deg]
        free = [x for x in range(n) if deg[x] < 3]
        for e in range((4 - b) // 2 + 1):
            for extra in combinations_with_replacement(free, e):
                hub = baseline.copy()
                for x in extra:
                    hub[x] += 1
                z = [4 - i - h for i, h in zip(deg, hub)]
                if min(z) < 0:
                    continue
                placements += 1
                require(all(i != 1 or s > 0 for i, s in zip(deg, z)), roots)
                # q=11 tests the entire remaining tail since max(g) <= 10
                # and at least one leaf has a support.
                for q in range(8, 12):
                    if any((p >= q if h else p != q) or (s and p < q - 1)
                           for p, h, s in zip(g, hub, z)):
                        continue
                    feasible += 1
                    require(q == d + 3 and 0 in hub, (roots, hub, q))
                    a, odd = divmod(q - 3, 2)
                    full = 2 ** (a + 1) if odd else 3 * 2 ** (a - 1)
                    t = full - 2
                    A, B = 60 * t + 95, 41 * t + 70
                    # Ten times the exact local gap from raw degree counts.
                    mass = 5 * B * (5 * sum(z) + 4 * n + sum(hub))
                    cost = 2 * A * (10 * sum(z) + 5 * n + sum(hub))
                    f = 61 * (leaves - full) + (13 * t + 46) * b + (26 * t + 31) * e
                    case = (roots, hub, q)
                    require(mass - cost == 10 * f, case)
                    require(3 * (full - leaves - b) <= e * full, case)
                    require(3 * f >= 3 * (13 * t - 15) * b + (17 * t - 29) * e, case)
                    require((f == 0) == (b == e == 0 and leaves == full), case)
                    equality += int(f == 0)
    require(equality == int(d >= 5), (d, equality))
    return shapes, placements, feasible, equality


if __name__ == '__main__':
    print('diameter shapes placements feasible equality')
    for diameter in range(1, 8):
        print(diameter, *check(diameter))
