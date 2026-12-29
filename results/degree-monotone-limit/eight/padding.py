"""Additional ready blocks and the integer calculations for the finite estimate."""

from check import check


def padding(groups=0, rows=4, compact=False):
    g = {}

    def add(u, v):
        if not (u != v and u not in g.get(v, ())):
            raise AssertionError('padding.py failed at check 10')
        g.setdefault(u, set()).add(v)
        g.setdefault(v, set()).add(u)

    def row(i, j):
        return ('r', i % rows, j)

    for i in range(rows):
        for j in range(5):
            add(row(i, j), row(i, j+1))
        add(row(i, 0), row(i+1, 5))

    if not groups:
        if not (rows in (3, 4, 5)):
            raise AssertionError('padding.py failed at check 23')
        for i in range(rows):
            for j, offset in enumerate((0, 1, min(2, rows-2), -1), start=1):
                add(row(i, j), ('A', (i+offset) % rows))
    else:
        if not ((groups, rows) in ((5, 4), (15, 8), (20, 10))):
            raise AssertionError('padding.py failed at check 28')
        if not (not compact or groups == 5):
            raise AssertionError('padding.py failed at check 29')
        full = 2 if groups == 20 else groups//5
        count = 3*groups+full
        z = []
        t = 0
        for i in range(groups):
            add(('w', i, 0), ('w', i, 1))
            for j in range(2):
                w = ('w', i, j)
                add(w, ('B', (2*i+j) % (2*groups//5)))
                for a in (2*j, 2*j+1):
                    h = ('h', i, a)
                    add(w, h)
                    linked = (i < full or a < 3)
                    if linked:
                        add(h, ('Y', t))
                        t += 1
                    for b in range(3-int(linked)):
                        v = ('z', i, a, b)
                        add(h, v)
                        z.append(v)
        if not (t == count):
            raise AssertionError('padding.py failed at check 50')
        for t in range(count//2):
            add(('Y', t), ('Y', t+count//2))
        z.sort(key=lambda v: (v[3], v[2], v[1]))
        for t, v in enumerate(z):
            add(v, ('x', t))
            add(('x', t), z[(t+1) % len(z)])
        for i in range(rows):
            if compact:
                add(('A', i), row(i, 1))
                add(('A', i), row(i+1, 4))
                add(('A', i), row(i+2, 3))
                add(('D', i//2), row(i, 2))
                continue
            if i != 3 or rows != 4:
                add(('A', i), row(i, 1))
                add(('A', i), row(i+1, 4))
            else:
                add(('A', 0), row(3, 1))
                add(('A', 1), row(0, 4))
            add(('D', i), row(i, 2))
            add(('D', (i+(2 if rows == 4 else 3)) % rows), row(i, 3))
        for i in range(0, 2 if compact else rows, 2):
            add(('D', i), ('D', i+1))
        if compact:
            hosts = [('A', i) for i in range(4)]+[('D', 0), ('D', 1)]
        elif groups == 5:
            hosts = [('A', i) for i in (0, 1, 2, 2)]+[('D', i) for i in range(4)]
        else:
            hosts = [(h, i) for i in range(rows) for h in ('A', 'A', 'D')]
        for t in range(2*len(hosts), count, 2):
            add(('Y', t), ('y', t))
            add(('Y', t+1), ('y', t))
        for j, h in enumerate(hosts):
            add(h, ('q', j))
            for t in (2*j, 2*j+1):
                add(('q', j), ('y', t))
                add(('y', t), ('Y', t))
    index = {v: i for i, v in enumerate(g)}
    return [{index[v] for v in g[u]} for u in g]


def residues():
    # Entry by excess modulo five. Each tuple specifies order and size.
    choices = [(0, 0), (544, 777), (717, 1024), (186, 266), (191, 273)]
    exact = 0
    largest = 0
    for r in range(718):
        for d in (r, r+718):
            n0, e0 = choices[d % 5]
            extra = d-(718*e0-1025*n0)
            if not (extra % 5 == 0):
                raise AssertionError('padding.py failed at check 101')
            j = extra//5
            if j == 0 or j >= 3:
                n = n0+7*j
                e = e0+10*j
                if not (718*e-1025*n == d):
                    raise AssertionError('padding.py failed at check 106')
                largest = max(largest, n)
                exact += (d == r)
                break
        else:
            raise AssertionError(r)
    if not (largest == 1641 and exact == 476):
        raise AssertionError('padding.py failed at check 112')
    print('exact residues certified', exact, 'largest padding order', largest)


if __name__ == '__main__':
    for m in range(3, 6):
        check(padding(0, m), 7*m, 10*m)
    check(padding(5, 4, True), 186, 266)
    check(padding(5, 4), 191, 273)
    check(padding(15, 8), 544, 777)
    check(padding(20, 10), 717, 1024)
    residues()
