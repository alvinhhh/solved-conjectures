"""Construct the seven small blocks and verify every insertion directly."""
from collections import Counter
from itertools import combinations

# Each tuple is (number of ordinary pairs, stars, second tips, matched hubs,
# row excess over matched hubs, unmatched hub deficit, extra paired inputs).
CASES = {
    139: (199, (1, 2, 0, 4, 0, 1, 1)),
    158: (226, (1, 2, 2, 2, 4, 0, 1)),
    165: (236, (3, 1, 0, 4, 0, 1, 1)),
    172: (246, (3, 1, 0, 4, 1, 1, 1)),
    163: (233, (3, 1, 2, 2, 1, 0, 1)),
    170: (243, (3, 1, 2, 2, 2, 0, 1)),
    177: (253, (3, 1, 2, 2, 3, 0, 1)),
}


def check(test, context):
    if not test:
        raise ValueError(context)


def build(params):
    m, s, p, j, v, b, f = params
    r = j + v
    a = r - b
    k, rem = divmod(2*m + 4*s, 5)
    check(rem == 0 and k > 0, 'top count')
    g = {}

    def link(i, x):
        check(i != x and x not in g.get(i, ()), (i, x))
        g.setdefault(x, set()).add(i)
        g.setdefault(i, set()).add(x)

    def hub(i):
        return ('B', i % k)

    ends, inputs, free = {}, [], []
    for i in range(m):
        link(('w', i, 0), ('w', i, 1))
        for col in (0, 1):
            node = ('w', i, col)
            link(node, hub(2*i + col))
            for h in (2*col, 2*col+1):
                tip = ('h', i, h)
                link(node, tip)
                if h < 3 or i < f:
                    port = ('Y', len(inputs))
                    inputs.append(port)
                    link(port, tip)
                ends[i, h] = tip
    half = len(inputs)//2
    check(2*half == len(inputs), 'pairs')
    for t in range(half):
        link(inputs[t], inputs[t+half])

    for i in range(s):
        center = ('C', i)
        label = 2*m + 4*i
        link(center, hub(label))
        for col in range(3):
            arm = ('W', i, col)
            link(arm, center)
            link(arm, hub(label+1+col))
            for h in (col, col+3):
                if h >= 3 and 3*i + col >= p:
                    port = ('U', i, col)
                    link(arm, port)
                    inputs.extend([port, port])
                else:
                    tip = ('h', m+i, h)
                    ends[m+i, h] = tip
                    link(arm, tip)

    zlist = []
    for l in range(3):
        for h in range(6):
            for i in range(m+s):
                if (i, h) in ends and len(g[ends[i, h]]) < 4:
                    z = ('z', i, h, l)
                    zlist.append(z)
                    link(z, ends[i, h])
    for t, z in enumerate(zlist):
        link(z, ('x', t))
        link(z, ('x', (t+1) % len(zlist)))

    for i in range(r):
        for h in range(5):
            link(('r', i, h), ('r', i, h+1))
        link(('r', i, 5), ('r', (i-1) % r, 0))
        link(('r', i, 1), ('A', i % a))
        link(('r', i, 4), ('A', (i-1) % r % a))
    for t in range(0, j, 2):
        link(('D', t), ('D', t+1))

    if j == 2:
        by_d = ([(0, 2), (1, 3), (0, 3), (2, 2)] if r == 3
                else [(i, 2) for i in range(4)])
        for i in range(r):
            for col in [2, 3]:
                if (i, col) in by_d:
                    label = ('D', by_d.index((i, col))//2)
                else:
                    label = ('A', (i-2) % r)
                link(label, ('r', i, col))
    else:
        for i in range(r):
            for col in (2, 3):
                if i < j:
                    label = ('D', (i + 3*(col-2)) % j)
                else:
                    label = ('A', max(q for q in range(a) if len(g['A', q]) < 4))
                link(label, ('r', i, col))
    for typ, count in (('A', a), ('D', j)):
        for i in range(count):
            free.extend([(typ, i)]*(4-len(g[typ, i])))
    check(len(inputs) == 2*len(free), 'slots')
    for t, port in enumerate(inputs):
        low = ('y', t)
        q = ('q', t//2)
        if t%2 == 0:
            link(q, free[t//2])
        link(low, port)
        link(low, q)
    return g


def verify(n, edges, spec):
    g = build(spec)
    vertices = sorted(g)
    code = {x:i for i, x in enumerate(vertices)}
    a = [{code[y] for y in g[x]} for x in vertices]
    d = list(map(len, a))
    check(len(a) == n and sum(d) == 2*edges, (n, edges))
    check(all(d[i] == (5 if x[0] == 'B' else
                      4 if x[0] in ['w','W','h','A','D','C'] else
                      2 if x[0] in ['x','y'] or (x[0]=='r' and x[2] in [0,5]) else 3)
              for i, x in enumerate(vertices)), ('degree', n))
    seen = {0}
    todo = [0]
    while todo:
        v = todo.pop()
        for w in a[v] - seen:
            seen.add(w)
            todo.append(w)
    check(len(seen) == n, 'connectivity')

    def extend(path, count, forward):
        if len(path) == count:
            return path
        v = path[-1] if forward else path[0]
        for w in sorted(a[v]):
            if w in path or (d[w] < d[v] if forward else d[v] < d[w]):
                continue
            test_path = path + (w,) if forward else (w,) + path
            q = extend(test_path, count, forward)
            if q is not None:
                return q
        return None

    def witness(v, prefix):
        if len(prefix) == 8:
            return prefix
        result = extend(prefix, 8, True)
        if result is not None:
            return result
        for w in sorted(a[v]):
            if w not in prefix and d[w] <= d[v]:
                result = witness(w, (w,)+prefix)
                if result is not None:
                    return result
        return None

    def validate(path, length):
        check(path is not None and len(path) == length == len(set(path)), path)
        for x, y in zip(path, path[1:]):
            check(y in a[x] and d[x] <= d[y], ('illegal step', x, y))

    certificates = []
    for v in range(n):
        check(extend((v,), 8, True) is None, ('initial path', n, v))
        d[v] += 1
        p = extend((v,), 7, False)
        if p is None:
            p = witness(v, (v,))
            validate(p, 8)
        else:
            validate(p, 7)
            check(p[-1] == v, 'seven-path endpoint')
        certificates.append(p)
        d[v] -= 1

    missing = replaced = 0
    for i, j in combinations(range(n), 2):
        if j in a[i]:
            continue
        a[i].add(j)
        a[j].add(i)
        d[i], d[j] = len(a[i]), len(a[j])
        u, v = sorted((i, j), key=lambda x: (d[x], x))
        p = certificates[u]
        if v in p:
            p = witness(u, (u,)) or witness(v, (v,))
            replaced += 1
        elif len(p) == 7:
            p += (v,)
        validate(p, 8)
        missing += 1
        a[j].remove(i)
        a[i].remove(j)
        d[i], d[j] = len(a[i]), len(a[j])
    check(missing == n*(n-1)//2 - edges, ('coverage', n))
    print(n, edges, 718*edges-1025*n, sorted(Counter(d).items()), missing, replaced)
    return missing


if __name__ == '__main__':
    print('order, size, excess, degree counts, insertions, new witnesses')
    total = sum(verify(n, *item) for n, item in sorted(CASES.items()))
    print('Total verified insertions', total)
