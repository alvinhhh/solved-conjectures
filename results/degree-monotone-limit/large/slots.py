"""Affine slot margins and small extremal tree metrics, using exact integers."""
from collections import deque
from itertools import product


def check(condition, *context):
    if not condition:
        raise ValueError(context)


# Each margin is affine in j, so its intercept and first difference suffice.
# Even b = 2 mod 5, odd b = 3 mod 5. Odd b = 3 is a relaxation.
def margins(odd, j):
    b = (3 if odd else 2) + 5*j
    m = ((4 if odd else 6)*b - 2)//5
    if odd:
        check(5*m == 4*b-2 and m % 2 == 0, b, m)
        return b-m, 3*m//2-(b-1)
    check(5*m == 6*b-2 and m % 2 == 0, b, m)
    return 3*b-2*m, (2*m-b-1)-(b-1), (3*m-1)-3*(b-1)


for parity, expected in [(0, ((2, 0, 2), (3, 2, 3))), (1, ((1, 1), (1, 1)))]:
    base, step = margins(parity, 0), margins(parity, 1)
    slopes = tuple(y-x for x, y in zip(base, step))
    check((base, slopes) == expected, parity, base, slopes)
    print('odd' if parity else 'even', 'intercepts', base, 'slopes', slopes)


def distances(graph, start, deleted=None):
    dist = {start: 0}
    todo = deque([start])
    while todo:
        v = todo.popleft()
        for w in graph[v]:
            if w != deleted and w not in dist:
                dist[w] = dist[v] + 1
                todo.append(w)
    return dist


def metrics(D):
    a, odd = divmod(D, 2)
    graph = {}

    def link(x, y):
        graph.setdefault(x, set()).add(y)
        graph.setdefault(y, set()).add(x)

    if odd:
        link((0,), (1,))
    for depth in range(1+odd, a+1+odd):
        for root in range(3-odd):
            for suffix in product(range(2), repeat=depth-1):
                x = (root,) + suffix
                link(x, x[:-1])
    leaves = {x for x in graph if len(x) == a+odd}
    parents = {x[:-1] for x in leaves}
    centers = {(0,), (1,)} if odd else {()}
    internal = set(graph)-leaves
    check(len(internal) == len(leaves)-2 and len(internal) % 5 == 0, D)
    for x in leaves | parents:
        d = distances(graph, x)
        target = D - int(x in parents)
        check(max(d.values()) == target and sum(d[y] == target for y in leaves) >= 2, D, x)
    for c in internal-parents:
        for p in parents:
            if c and c[0] == p[0]:
                continue
            d = distances(graph, p, c)
            target = D-1 if c not in centers else D-3+odd
            # For a deleted even center the reachable leaves are in p's branch.
            check(max(d.get(y, -1) for y in leaves) == target, D, c, p)
    for c in centers:
        # The choice of the added pendant in the odd case is immaterial by symmetry.
        if odd:
            link('z', next(y for y in leaves if y[0] == c[0]))
        width = D-2+odd
        for x in set(graph)-{c}:
            d = distances(graph, x, c)
            check(max(d.values()) <= width, D, c, x)
            for y in d:
                if d[y] == width:
                    check(x in leaves and y in leaves and c not in graph[y], D, c, x, y)
        if odd:
            graph[graph.pop('z').pop()].remove('z')
    print('D', D, 'leaves', len(leaves), 'internal', len(internal), 'metrics OK')


metrics(6)
metrics(9)


def two_trees(D):
    a, odd = divmod(D, 2)
    L = 2**(a+1) if odd else 3*2**(a-1)
    t = L-2
    m = t//5
    hubs = {}
    supports = {}
    for i in range(2):
        other = 1-i
        for j in range(m):
            # A hub uses three internal positions at its tail and two at its head.
            hubs[i, j] = {(i, 3*j+r) for r in range(3)} | {
                (other, 3*m+2*j+r) for r in range(2)}
        for j in range(3*L):
            for tree in [i, other]:
                supports.setdefault((tree, j), set()).add((i, j))
    all_positions = {(i, j) for i in range(2) for j in range(t)}
    check(len(hubs) == 2*m and all(len(h) == 5 for h in hubs.values()), D)
    check(set.union(*hubs.values()) == all_positions and 10*m == 2*t, D)
    for j in range(3*L):
        check(supports[0, j] == supports[1, j] == {(0, j), (1, j)}, D, j)
    print('D', D, 'two trees', len(hubs), 'hubs', len(supports), 'supports OK')


two_trees(6)
two_trees(9)
