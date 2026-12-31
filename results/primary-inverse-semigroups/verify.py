"""Exhaustive small comparisons with the explicit factor-swap graph."""
from collections import deque
from itertools import permutations, product


def check(truth, *context):
    if not truth:
        raise AssertionError(context)


def audit(name, elements, multiply, invert, one, tests=None):
    # Work in M. If the unit was adjoined, omit it as an endpoint.
    items = list(elements)
    count = len(items)
    if one not in items:
        items.append(one)
    pos = {x: i for i, x in enumerate(items)}
    check(len(pos) == len(items))
    m = range(len(items))
    s = range(count)
    t = [[pos[multiply(a, b)] for b in items] for a in items]
    inverse = [pos[invert(a)] for a in items]
    r = [t[x][inverse[x]] for x in m]
    d = [t[inverse[x]][x] for x in m]
    adj = [set() for a in m]
    cuts = []
    for x in m:
        check(t[r[x]][x] == x and t[x][d[x]] == x)
        check(t[pos[one]][x] == t[x][pos[one]] == x)
        cuts.append({(t[d[x]][z], t[z][r[x]]) for z in m})
        for y in m:
            adj[t[x][y]].add(t[y][x])
            check(inverse[t[x][y]] == t[inverse[y]][inverse[x]])
            check(t[d[x]][d[y]] == t[d[y]][d[x]])
            for z in m:
                check(t[t[x][y]][z] == t[x][t[y][z]])

    def below(e, f):
        return t[e][f] == e

    connected = steps = first = bound = 0
    for a in s:
        dist = {a: 0}
        todo = deque([a])
        while todo:
            v = todo.popleft()
            for w in adj[v]:
                check(w < count)
                if w not in dist:
                    dist[w] = dist[v] + 1
                    todo.append(w)
        for b in s:
            pair = name, items[a], items[b]
            xs = [x for x in m if t[a][x] == t[x][b]]
            aa, bb = a, b
            seen = set()
            lag = None
            while (aa, bb) not in seen:
                seen.add((aa, bb))
                good = [x for x in xs if below(r[aa], r[x]) and below(d[bb], d[x])]
                if len(seen) == 1:
                    primary = any((t[inverse[x]][a], t[b][inverse[x]]) in cuts[x]
                                  for x in good)
                    check(primary == (b in adj[a]), 'cuts', pair)
                    first += bool(good)
                if good:
                    lag = len(seen)
                    break
                aa, bb = t[aa][a], t[bb][b]
            check((lag is not None) == (b in dist), 'component', pair)
            if lag is not None:
                check(dist[b] <= 4 * lag - 2, 'bound', pair)
                bound = max(bound, dist[b])
            if tests:
                check(tests(items[a], items[b]) == (b in adj[a], b in dist),
                      'meet strings', pair)
            connected += b in dist
            steps += b in adj[a]
    print(name, 'order', count, 'pairs', count**2, 'P', steps, 'H1', first,
          'P*', connected, 'diameter', bound)
    return steps, first, connected


def compose(p, q):
    return tuple(p[x] if x >= 0 else -1 for x in q)


def inv(p):
    return tuple(p.index(i) if i in p else -1 for i in range(len(p)))


def partial(n, ranks):
    return [p for p in product(range(-1, n), repeat=n)
            if n - p.count(-1) == len(set(p) - {-1}) in ranks]


def boolean(name, n, group, expected):
    def act(p, mask):
        return sum(1 << p[i] for i in range(n) if mask & (1 << i))

    def mul(a, b):
        return a[0] & act(a[1], b[0]), compose(a[1], b[1])

    def reverse(a):
        return act(inv(a[1]), a[0]), inv(a[1])

    def tests(a, b):
        A, g = a
        B, h = b
        step = closure = False
        for k in group:
            if compose(g, k) != compose(k, h):
                continue
            F = act(k, B)
            left, right = A, F
            for m in range(1, n + 1):
                # A permutation orbit on points has length at most n.
                left &= act(g, left)
                right &= act(inv(g), right)
                if not (left & ~F or right & ~A):
                    step |= m == 1
                    closure = True
        return step, closure

    p, _, q = audit(name, product(range(1 << n), group), mul, reverse,
                    ((1 << n) - 1, tuple(range(n))), tests)
    check((p == q) == expected, name)


if __name__ == "__main__":
    p, f, q = audit("I3", partial(3, range(4)), compose, inv, (0, 1, 2))
    check(p == f < q)
    p, f, q = audit("B2", partial(2, (0, 1)), compose, inv, (0, 1))
    check(p < f == q)
    boolean("C2", 2, list(permutations(range(2))), True)
    boolean("C3", 3, [(0, 1, 2), (1, 2, 0), (2, 0, 1)], False)
    boolean("S3", 3, list(permutations(range(3))), False)
    boolean("V4", 4, [tuple(x ^ y for x in range(4)) for y in range(4)], True)
