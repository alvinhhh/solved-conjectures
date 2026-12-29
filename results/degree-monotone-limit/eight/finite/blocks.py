"""Small witnesses for the finite upper estimate, built by vertex names."""
from collections import Counter
from itertools import combinations, pairwise


def build(groups, rows, a_ends=None, offset=3, extra=None):
    graph = {}

    def add(u, v):
        if not (u != v and u not in graph.get(v, set())):
            raise AssertionError('blocks.py failed at check 10')
        graph.setdefault(u, set()).add(v)
        graph.setdefault(v, set()).add(u)

    if a_ends is None:
        a_ends = [(i, (i-1) % rows) for i in range(rows)]
    for i, (a, c) in enumerate(a_ends):
        r = [('r', i, j) for j in range(6)]
        for u, v in pairwise(r):
            add(u, v)
        add(r[0], ('r', (i+1) % rows, 5))
        add(r[1], ('A', a))
        add(r[4], ('A', c))
        if extra == 'V':
            add(r[2], ('D', i//2))
            add(r[3], ('A', (i-2) % rows))
            if i == 0:
                add(('D', 0), ('D', 1))
        elif groups:
            add(r[2], ('D', i))
            add(r[3], ('D', (i+offset) % rows))
            if i % 2:
                add(('D', i), ('D', i-1))
        else:
            add(r[2], ('A', (i+1) % rows))
            add(r[3], ('A', (i+2) % rows))
    if not groups:
        return graph

    ycount = 0
    # U interleaves each A with the corresponding D, as in the large block.
    order = ([(h, i) for i in range(rows) for h in ('A', 'D')]
             if extra == 'U' else sorted(graph))
    for hub in order:
        if hub[0] in ('A', 'D'):
            for _ in range(4-len(graph[hub])):
                q = ('q', ycount//2)
                add(hub, q)
                for _ in range(2):
                    low = ('y', ycount)
                    add(q, low)
                    add(low, ('Y', ycount))
                    ycount += 1
    if extra:
        for _ in range(1 if extra == 'U' else 2):
            low = ('y', ycount)
            add(('Y', ycount), low)
            add(('Y', ycount+1), low)
            ycount += 2
    if not (3*groups <= ycount <= 4*groups and ycount % 2 == 0):
        raise AssertionError('blocks.py failed at check 59')
    hubs = [('h', i, a) for i in range(groups) for a in range(4)]
    for i in range(groups):
        add(('w', i, 0), ('w', i, 1))
        for j in (0, 1):
            add(('w', i, j), ('B', (2*i+j) % (2*groups//5)))
        for a in range(4):
            add(('h', i, a), ('w', i, a//2))
    assigned = [h for h in hubs if h[2] < 3] + [h for h in hubs if h[2] == 3]
    if extra:
        assigned = sorted(assigned[:ycount])
    for t, h in enumerate(assigned[:ycount]):
        add(h, ('Y', t))
        if t < ycount//2:
            add(('Y', t), ('Y', t+ycount//2))
    active = []
    for k in range(3):
        for a in range(4):
            for i in range(groups):
                h = ('h', i, a)
                if len(graph[h]) < 4:
                    z = ('z', i, a, k)
                    add(h, z)
                    active.append(z)
    for t, z in enumerate(active):
        add(z, ('x', t))
        add(active[t-1], ('x', t))
    return graph


def verify(graph, detail=False):
    vertices = sorted(graph)
    ids = {v: i for i, v in enumerate(vertices)}
    adj = [{ids[v] for v in graph[u]} for u in vertices]
    n = len(adj)
    labels = list(map(len, adj))
    m = sum(labels)//2
    if not (all(u not in adj[u] and all(u in adj[v] for v in adj[u])
               for u in range(n))):
        raise AssertionError('blocks.py failed at check 96')
    print('block', n, m, 718*m-1025*n, dict(Counter(labels)), flush=True)

    def follow(path, target, back=False):
        if len(path) == target:
            return path[::-1] if back else path
        u = path[-1]
        for v in adj[u]:
            if v not in path and (labels[u] >= labels[v] if back else labels[u] <= labels[v]):
                p = follow(path+(v,), target, back)
                if p:
                    return p

    def complete(u, v=None):
        # Test all simple paths through either lifted vertex. Each such path
        # starts at a vertex reachable along a reversed increasing walk.
        starts = [u] if v is None else [u, v]
        seen = set(starts)
        for a in starts:
            for b in adj[a]:
                if labels[b] <= labels[a] and b not in seen:
                    seen.add(b)
                    starts.append(b)
        for a in starts:
            p = follow((a,), 8)
            if p:
                return p

    def validate(p):
        if not (len(set(p)) == len(p)):
            raise AssertionError('blocks.py failed at check 126')
        if not (all(b in adj[a] and labels[a] <= labels[b] for a, b in pairwise(p))):
            raise AssertionError('blocks.py failed at check 127')

    for u in range(n):
        p = follow((u,), 8)
        if not (not p):
            raise AssertionError([vertices[v] for v in p])

    certs = []
    for u in range(n):
        labels[u] += 1
        p = follow((u,), 7, True) or complete(u)
        if not p:
            print('unready', vertices[u])
            return False
        validate(p)
        if not (len(p) == 8 or (len(p) == 7 and p[-1] == u)):
            raise AssertionError('blocks.py failed at check 141')
        certs.append(p)
        labels[u] -= 1
    failures, tested = Counter(), 0
    for u, v in combinations(range(n), 2):
        if v in adj[u]:
            continue
        tested += 1
        adj[u].add(v)
        adj[v].add(u)
        labels[u], labels[v] = len(adj[u]), len(adj[v])
        for a, b in ((u, v), (v, u)):
            p = certs[a]
            if b not in p:
                if len(p) == 8:
                    break
                if labels[a] <= labels[b]:
                    p = p+(b,)
                    break
        else:
            p = complete(u, v)
        if p:
            if not (len(p) == 8):
                raise AssertionError('blocks.py failed at check 163')
            validate(p)
        else:
            kind = vertices[u][0], vertices[v][0]
            if detail and failures[kind] < 4:
                print('failed', vertices[u], vertices[v])
            failures[kind] += 1
        adj[u].remove(v)
        adj[v].remove(u)
        labels[u], labels[v] = len(adj[u]), len(adj[v])
    if not (tested == n*(n-1)//2-m and labels == list(map(len, adj))):
        raise AssertionError('blocks.py failed at check 173')
    print('ready', len(certs), 'insertions', tested, 'failures', dict(failures), flush=True)
    return not failures


def short_block(kind, rows=4):
    # All three additional graphs use the same row paths.
    rows = 6 if kind == 6 else rows
    graph = {}

    def add(a, b):
        if not (a != b and b not in graph.get(a, set())):
            raise AssertionError('blocks.py failed at check 184')
        graph.setdefault(a, set()).add(b)
        graph.setdefault(b, set()).add(a)

    for i in range(rows):
        v = [('r', i, j) for j in range(6)]
        for a, b in pairwise(v):
            add(a, b)
        add(v[0], ('r', (i+1) % rows, 5))
        if kind == 6:
            add(v[1], ('A', i % 3))
            add(v[4], ('A', (i-1) % 3))
            add(v[2], ('D', i))
            add(v[3], ('D', (i+3) % 6))
            if i % 2:
                add(('D', i), ('D', i-1))
            add(('D', i), ('v', 3*(i//2)+1+i % 2))
        else:
            add(v[1], ('A', i))
            add(v[4], ('A', (i-1) % rows))
            add(v[2], ('A', (i+1) % rows))
            add(v[3], ('D', i % 2) if i < 4 else ('A', i))
    if kind != 6:
        add(('D', 0), ('D', 1))
    if kind == 4:
        for i in range(5):
            add(('v', i), ('v', i+1))
        for i in range(4):
            add(('v', i+1), ('A', i))
        for i in (0, 1):
            add(('v', 5*i), ('D', i))
    if kind == 5:
        for i in range(8):
            add(('v', i), ('v', (i+1) % 8))
        for i in (0, 1):
            add(('v', 4*i+1), ('D', i))
            add(('v', 4*i+2), ('A', 2*i))
            add(('v', 4*i+3), ('A', 2*i+1))
    if kind == 6:
        for i in range(9):
            add(('v', i), ('v', (i+1) % 9))
    return graph


def residues(costs):
    unreachable = 10**6
    order = [0]
    for k in range(1, 1436):
        order.append(min([unreachable] + [order[k-e]+n for e, n in costs if e <= k]))
    maxima = [0]*5
    exact = 0
    for r in range(718):
        e = r if order[r] < unreachable else r+718
        n = order[e]
        if not (n < unreachable and (e + 1025*n) % 718 == 0):
            raise AssertionError('blocks.py failed at check 238')
        maxima[e % 5] = max(maxima[e % 5], n)
        exact += e == r
        u = (r-[0, 286, 572, 478, 239][r % 5])//5
        if not ((e == r) == (u == 0 or u >= 3)):
            raise AssertionError('blocks.py failed at check 242')
    print('residues at ceiling', exact, 'largest orders', maxima)
    if not (exact == 395 and maxima == [787, 785, 783, 732, 786]):
        raise AssertionError('blocks.py failed at check 244')
    by_order = [0]
    for n in range(1, 807):
        by_order.append(min([unreachable] + [by_order[n-k]+(e+1025*k)//718
                      for e, k in costs+[(0, 718)] if k <= n]))
        if n >= 70:
            if not ((1025*n+717)//718 <= by_order[n] <= (1025*n+717)//718+1):
                raise AssertionError('blocks.py failed at check 250')


def combined(costs):
    order = [0]
    for j in range(1, 1436):
        order.append(min([10**6] + [order[j-e]+n for e,n in costs if e <= j]))
    exact = [0]*5
    for a in range(718):
        u = (a-[0, 286, 307, 338, 239][a % 5])//5
        if not ((order[a] < 10**6) == (u == 0 or u >= 3)):
            raise AssertionError('blocks.py failed at check 260')
        if u == 0 or u >= 3:
            exact[a % 5] += 1
        if not (min(order[a], order[a+718]) <= 787):
            raise AssertionError('blocks.py failed at check 263')
    if not (max(v for v in order[:718] if v < 10**6) == 1102):
        raise AssertionError('blocks.py failed at check 264')
    if not (exact == [142, 85, 81, 74, 94]):
        raise AssertionError('blocks.py failed at check 265')
    print('with U and V', sum(exact), 'exact classes, maximum order 1102')


if __name__ == '__main__':
    costs = []
    for graph in [build(0, i) for i in (3, 4, 5)] + [
            short_block(4), short_block(5), short_block(4, 5), short_block(5, 5),
            short_block(6),
            build(5, 4, [(0, 2), (1, 0), (2, 1), (0, 1)]),
            build(10, 6), build(15, 8)]:
        if not (verify(graph)):
            raise AssertionError('blocks.py failed at check 276')
        n = len(graph)
        m = sum(map(len, graph.values()))//2
        costs.append((718*m-1025*n, n))
    if not (costs == [(15, 21), (20, 28), (25, 35), (436, 36), (540, 38),
                     (441, 43), (545, 45), (654, 54), (239, 191), (572, 370), (286, 544)]):
        raise AssertionError('blocks.py failed at check 280')
    residues(costs)
    for graph,expected in [(build(5, 4, extra='V'), (338, 186)),
                           (build(20, 10, extra='U'), (307, 717))]:
        if not (verify(graph)):
            raise AssertionError('blocks.py failed at check 285')
        n, m = len(graph), sum(map(len, graph.values()))//2
        if not ((718*m-1025*n, n) == expected):
            raise AssertionError('blocks.py failed at check 287')
        costs.append(expected)
    combined(costs)
