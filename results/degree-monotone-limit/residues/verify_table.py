"""Independent forward path checks on the finite tables as printed in PROOF.md."""
from itertools import combinations
from pathlib import Path


def cells(line):
    return [x.strip().strip('`') for x in line.strip().strip('|').split('|')]


def parse(text):
    lines = text.splitlines()
    header = next(i for i, line in enumerate(lines) if 'Hub edges | Cycles' in line)
    blocks = []
    for line in lines[header+2:]:
        if not line.startswith('|'):
            break
        blocks.append(cells(line))
    paths = {}
    for i, line in enumerate(lines):
        if 'First hub | Internal vertices' in line:
            for path in lines[i+2:]:
                if not path.strip().startswith('|'):
                    break
                g, a, word, b = cells(path)
                paths[int(g)] = (a, word, b)
    if not (len(blocks) == 24 and set(paths) == {14, 28, 34}):
        raise AssertionError('verify_table.py failed at check 26')
    return blocks, paths


def decode(record, paths):
    g, n, m, row_words, pi, edges, cycles = record
    g, n, m = int(g), int(n), int(m)
    adj = {}

    def add(x, y):
        if not (x != y and y not in adj.get(x, set())):
            raise AssertionError('verify_table.py failed at check 36')
        adj.setdefault(x, set()).add(y)
        adj.setdefault(y, set()).add(x)

    def line(seq):
        for u, v in zip(seq, seq[1:]):
            add(u, v)

    k = len(row_words.split())
    for i, abc in enumerate(row_words.split()):
        line([(i, j) for j in range(5)])
        for j, hub in enumerate(abc):
            add((i, j+1), hub)
        add((i, 0), (int(pi[i]) if pi else (i+1) % k, 4))
    for pair in edges.split():
        add(*pair)
    for i, word in enumerate(cycles.split()):
        for j, h in enumerate(word):
            node = (i, j, 'cycle')
            add(node, (i, (j-1) % len(word), 'cycle'))
            if h != '.':
                add(node, h)
    if g in (13, 20, 25):
        for h in ('ACW' if g == 20 else 'ABC'):
            add(h, 't')
    if g in paths:
        a, word, b = paths[g]
        line([a] + list(range(len(word))) + [b])
        for j, h in enumerate(word):
            if h != '.':
                add(j, h)
    if g == 38:
        line('AdeB')
        line('CfgD')
        for v in 'defg':
            add('E', v)
    if not (len(adj) == n and sum(map(len, adj.values())) == 2*m and 23*m-32*n == g):
        raise AssertionError('verify_table.py failed at check 72')
    vs = sorted(adj, key=lambda x: len(adj[x]))
    return g, vs, [{vs.index(y) for y in adj[x]} for x in vs]


def audit(record, paths):
    g, vs, adj = decode(record, paths)
    n = len(adj)

    def certify(a=None, b=None):
        # Rebuild the directed monotone adjacency from the unchanged base graph.
        d = [len(e)+(v == a or v == b) for v, e in enumerate(adj)]
        out = [sum(1 << w for w in e if d[v] <= d[w]) for v, e in enumerate(adj)]
        if b is not None:
            if d[a] <= d[b]:
                out[a] |= 1 << b
            if d[b] <= d[a]:
                out[b] |= 1 << a
        # At six vertices, accept a readiness endpoint or any unused successor.
        stack = [(v, 1 << v) for v in range(n-1, -1, -1)]
        while stack:
            v, used = stack.pop()
            step = out[v] & ~used
            if used.bit_count() == 6:
                if step or (b is None and v == a):
                    return True
            else:
                while step:
                    bit = step & -step
                    stack.append((bit.bit_length()-1, used | bit))
                    step ^= bit
        return False

    if not (not certify()):
        raise AssertionError(g)
    unready = [vs[x] for x in range(n) if not certify(x)]
    if not (unready == (['E'] if g == 38 else [])):
        raise AssertionError((g, unready))
    count = 0
    for x, y in combinations(range(n), 2):
        if y in adj[x]:
            continue
        if not (certify(x, y)):
            raise AssertionError((g, x, y))
        count += 1
    return n, count


def sums(text, stats):
    lines = text.splitlines()
    checked = set()
    up = {2, 4, 5, 9, 10, 15, 17, 20}
    for i, line in enumerate(lines):
        if not line.startswith(r'| \(r\) |'):
            continue
        header, blocks, orders = [cells(lines[i+j])[1:] for j in (0, 2, 3)]
        if not (len(header) == len(blocks) == len(orders)):
            raise AssertionError('verify_table.py failed at check 125')
        for r, block, order in zip(header, blocks, orders):
            r, order = int(r), int(order)
            gs = [] if block == 'none' else list(map(int, block.split(',')))
            if not (38 not in gs):
                raise AssertionError('verify_table.py failed at check 129')
            if not (sum(stats[g][0] for g in gs) == order):
                raise AssertionError('verify_table.py failed at check 130')
            if not (order % 23 == 5*r % 23):
                raise AssertionError('verify_table.py failed at check 131')
            if not (sum(gs) == r + 23*(order % 23 in up)):
                raise AssertionError('verify_table.py failed at check 132')
            if not (order <= 45 or (order, r) in {(52, 15), (62, 17)}):
                raise AssertionError('verify_table.py failed at check 133')
            checked.add(r)
    if not (checked == set(range(23))):
        raise AssertionError('verify_table.py failed at check 135')
    for g, order in [(38, 29), (40, 39)]:
        if not (stats[g][0] == order and g == 23 + (-32*order) % 23):
            raise AssertionError('verify_table.py failed at check 137')


if __name__ == '__main__':
    text = Path(__file__).with_name('PROOF.md').read_text()
    records, paths = parse(text)
    stats = {int(row[0]): audit(row, paths) for row in records}
    if not (len(stats) == 24):
        raise AssertionError('verify_table.py failed at check 144')
    if not (sum(n for n, count in stats.values()) == 835):
        raise AssertionError('verify_table.py failed at check 145')
    if not (sum(count for n, count in stats.values()) == 14050):
        raise AssertionError('verify_table.py failed at check 146')
    sums(text, stats)
    print('Forward path checks passed for the 24 printed graphs and all 23 residues.')
