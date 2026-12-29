"""Recompute all degrees and verify a path for every missing edge in the specified blocks."""

from collections import Counter
from itertools import combinations


def block():
    g = {}

    def add(u, v):
        if not (u != v and u not in g.get(v, ())):
            raise AssertionError('check.py failed at check 11')
        g.setdefault(u, set()).add(v)
        g.setdefault(v, set()).add(u)

    z = []
    for i in range(20):
        add(('w', i, 0), ('w', i, 1))
        for j in range(2):
            w = ('w', i, j)
            add(w, ('B', (2*i+j) % 8))
            for a in (2*j, 2*j+1):
                h = ('h', i, a)
                add(w, h)
                if a < 3:
                    add(h, ('Y', 3*i+a))
                for b in range(2 + (a == 3)):
                    v = ('z', i, a, b)
                    add(h, v)
                    z.append(v)
    for t in range(30):
        add(('Y', t), ('Y', t+30))

    z.sort(key=lambda v: (v[3], v[2], v[1]))
    if not (len(z) == 180):
        raise AssertionError('check.py failed at check 34')
    for t, v in enumerate(z):
        add(v, ('x', t))
        add(('x', t), z[(t+1) % 180])

    for i in range(10):
        for j in range(5):
            add(('r', i, j), ('r', i, j+1))
        add(('r', i, 0), ('r', (i+1) % 10, 5))
        add(('A', i), ('r', i, 1))
        add(('A', i), ('r', (i+1) % 10, 4))
        add(('D', i), ('r', i, 2))
        add(('D', (i+3) % 10), ('r', i, 3))
        for j in range(3):
            q = ('q', 3*i+j)
            add(('A' if j < 2 else 'D', i), q)
            for k in range(2):
                t = 6*i+2*j+k
                add(q, ('y', t))
                add(('y', t), ('Y', t))
    for i in range(0, 10, 2):
        add(('D', i), ('D', i+1))
    index = {v: i for i, v in enumerate(g)}
    return [{index[v] for v in g[u]} for u in g]


def valid(adj, labels, p, length):
    if not (len(p) == len(set(p)) == length):
        raise AssertionError('check.py failed at check 61')
    for x, y in zip(p, p[1:]):
        if not (y in adj[x] and labels[x] <= labels[y]):
            raise AssertionError('check.py failed at check 63')


def find(adj, labels, length, end=None, changed=()):
    # With an indicated end, enumerate paths backwards from that end.
    def walk(p):
        if len(p) == length:
            return p if end is None else p[::-1]
        x = p[-1]
        for y in sorted(adj[x]):
            if y in p:
                continue
            if end is None and labels[y] < labels[x]:
                continue
            if end is not None and labels[y] > labels[x]:
                continue
            answer = walk(p+(y,))
            if answer:
                return answer
        return None

    if end is not None:
        starts = (end,)
    elif changed:
        # Any new order-eight path has to meet a changed vertex.
        starts = list(changed)
        seen = set(changed)
        for x in starts:
            for y in sorted(adj[x]):
                if y not in seen and labels[y] <= labels[x]:
                    seen.add(y)
                    starts.append(y)
    else:
        starts = range(len(adj))
    for start in starts:
        answer = walk((start,))
        if answer:
            return answer
    return None


def check(adj, order=718, size=1025):
    n = len(adj)
    original = list(map(len, adj))
    for i in range(n):
        if not (i not in adj[i] and all(i in adj[j] for j in adj[i])):
            raise AssertionError('check.py failed at check 108')
    seen = {0}
    queue = [0]
    for i in queue:
        for j in adj[i] - seen:
            seen.add(j)
            queue.append(j)
    if not (n == len(seen) == order):
        raise AssertionError('check.py failed at check 115')
    if order == 718:
        if not (Counter(original) == {2: 260, 3: 310, 4: 140, 5: 8}):
            raise AssertionError('check.py failed at check 117')
    if not (sum(original) == 2*size):
        raise AssertionError('check.py failed at check 118')
    print('connected', n, 'edges', sum(original)//2, 'degrees', Counter(original))
    if not (not find(adj, original, 8)):
        raise AssertionError('check.py failed at check 120')
    valid(adj, original, find(adj, original, 7), 7)
    print('maximum original order', 7)
    certs = []
    for i in range(n):
        labels = original[:]
        labels[i] += 1
        p = find(adj, labels, 7, i)
        if p is not None:
            if not (p[-1] == i):
                raise AssertionError('check.py failed at check 129')
            valid(adj, labels, p, 7)
        else:
            p = find(adj, labels, 8, changed=(i,))
            if not (p is not None):
                raise AssertionError(i)
            valid(adj, labels, p, 8)
        certs.append(p)
    print('ready', len(certs), 'by certificate order', Counter(map(len, certs)))

    kinds, fresh = Counter(), 0
    for i, j in combinations(range(n), 2):
        if j in adj[i]:
            continue
        adj[i].add(j)
        adj[j].add(i)
        labels = list(map(len, adj))
        if not (labels[i] == original[i]+1 and labels[j] == original[j]+1):
            raise AssertionError('check.py failed at check 145')
        # A saved witness is just a candidate. Check it again in the new graph.
        for x, y in ((i, j), (j, i)):
            p = certs[x]
            if y in p:
                continue
            if len(p) == 8:
                break
            if labels[x] <= labels[y]:
                p = p+(y,)
                break
        else:
            fresh += 1
            p = find(adj, labels, 8, changed=(i, j))
        if not (p is not None):
            raise AssertionError((i, j))
        valid(adj, labels, p, 8)
        adj[i].remove(j)
        adj[j].remove(i)
        kinds[tuple(sorted((original[i], original[j])))] += 1
    if not (sum(kinds.values()) == n*(n-1)//2-size):
        raise AssertionError('check.py failed at check 164')
    if not (list(map(len, adj)) == original):
        raise AssertionError('check.py failed at check 165')
    print('nonedges', sum(kinds.values()), 'fresh searches', fresh)
    print('by original endpoint degrees', dict(sorted(kinds.items())))


if __name__ == '__main__':
    check(block())
