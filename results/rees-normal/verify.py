"""Small independent Rees zero-matrix tests. Standard Python 3.10+."""
from itertools import product, permutations


def check(test, *why):
    if not test:
        raise ValueError(why)


def bits(x):
    while x:
        low = x & -x
        yield low.bit_length()-1
        x ^= low


def mask(it):
    m = 0
    for x in it:
        m |= 1 << x
    return m


def choices(parts):
    out = [0]
    for p in parts:
        out += [x | p for x in out]
    return out


def group(degree):
    perms = list(permutations(range(degree)))
    g = range(len(perms))
    mul = [[perms.index(tuple(a[i] for i in b)) for b in perms] for a in perms]
    inv = [row.index(0) for row in mul]
    normals = []
    for word in range(1, 1 << len(g), 2):
        h = set(bits(word))
        if all(mul[x][y] in h for x in h for y in h) and all(
                mul[mul[a][x]][inv[a]] in h for x in h for a in g):
            normals.append(h)
    return g, mul, inv, normals


def matrix_table(index, p, g, mul):
    values = [None] + list(product(index, g, index))
    ids = {x: i for i, x in enumerate(values)}
    table = [[0]*len(ids) for _ in values]
    for x, y in product(range(1, len(ids)), repeat=2):
        i, a, l = values[x]
        j, b, m = values[y]
        u = p[l, j]
        if u is not None:
            table[x][y] = ids[i, mul[mul[a][u]][b], m]
    return values, ids, table


def equations(t):
    """Symmetric closure for primary. Natural and c use direct witnesses."""
    r = range(len(t))
    primary, natural, avoid = [{x} for x in r], [{x} for x in r], [{x} for x in r]

    def join(part, x, y):
        if part[x] is not part[y]:
            c = part[x] | part[y]
            for i in c:
                part[i] = c

    directed = [set() for x in r]
    for a, b in product(r, repeat=2):
        join(primary, t[a][b], t[b][a])
    # The adjoined identity adds only diagonal records.
    for x, g in product(r, repeat=2):
        u = t[x][g]
        if not u:
            continue
        left_survives = all(not t[m][x] or t[t[m][x]][g] for m in r)
        for y in r:
            if t[g][y] != u:
                continue
            if left_survives:
                directed[x].add(y)
            for h in r:
                if t[y][h] == t[h][x] and t[t[h][x]][g] == y and t[u][h] == x:
                    join(natural, x, y)
    for i in r:
        for j in directed[i]:
            if i in directed[j]:
                join(avoid, i, j)
    check(avoid == natural, 'c and N')
    return [set(map(mask, part)) for part in (primary, natural)]


def closed(t, classes):
    accepted = set()
    for w in choices(classes):
        if w == 0:
            continue
        b = list(bits(w))
        if all(w >> t[i][j] & 1 for i in b for j in b):
            accepted.add(w)
    return accepted


def normalization(index, p, mul, inv):
    """Solve for column and row factors along a spanning forest."""
    left, right, comp = {}, {}, {}
    count = 0
    for root in index:
        if root in left:
            continue
        count += 1
        left[root] = 0
        queue = [(0, root)]
        while queue:
            kind, w = queue.pop()
            comp[kind, w] = count-1
            for j in index:
                if kind == 0:
                    entry = p[j, w]
                    if entry is not None and j not in right:
                        right[j] = mul[entry][inv[left[w]]]
                        queue.append((1, j))
                else:
                    entry = p[w, j]
                    if entry is not None and j not in left:
                        left[j] = mul[inv[right[w]]][entry]
                        queue.append((0, j))
    required = {mul[mul[inv[right[l]]][v]][inv[left[i]]]
                for (l, i), v in p.items() if v is not None}
    return left, right, comp, range(count), required


def supported_list(index, p, ids, data):
    g, mul, inv, normals = data
    left, right, comp, cs, required = normalization(index, p, mul, inv)
    has_hole = None in p.values()
    answers = set()
    for h in normals:
        if not required <= h:
            continue
        coset = [min(mul[x][b] for b in h) for x in g]
        quotient = set(coset)
        identity = coset[0]
        entries = {(c, d, z): 0 for c in cs for d in cs for z in quotient}
        for cell, pos in ids.items():
            if cell is None:
                continue
            i, a, l = cell
            z = coset[mul[mul[left[i]][a]][right[l]]]
            entries[comp[0, i], comp[1, l], z] |= 1 << pos
        fixed = {(c, c, identity) for c in cs}
        possible = [key for key in entries if key[0] != key[1]]
        for w in range(1 << len(possible)):
            picked = fixed | {possible[i] for i in bits(w)}
            if any((c, e, coset[mul[x][y]]) not in picked
                   for c, d, x in picked for f, e, y in picked if d == f):
                continue
            base = sum(entries[k] for k in picked)
            check(base | 1 not in answers, 'repeated array')
            answers.add(base | 1)
            if not has_hole:
                answers.add(base)
    return answers


def nil_list(nilpotents, t):
    """Enumerate seeds. Nonzero repeated products must all remain unsupported."""
    out = set()
    for seeds in choices([1 << i for i in bits(nilpotents & ~1)]):
        reached = seeds
        layer = set(bits(seeds))
        roots = tuple(layer)
        for step in range(len(t)+1):
            if not layer:
                check(reached | 1 not in out, 'redundant generators')
                out.add(reached | 1)
                break
            layer = {t[x][y] for x in layer for y in roots} - {0}
            new = mask(layer)
            if new & (~nilpotents | seeds):
                break
            reached |= new
        # A directed cycle would already give a supported product.
    return out


def test(index, p, data):
    g, mul, inv, normals = data
    values, ids, t = matrix_table(index, p, g, mul)
    pparts, nparts = equations(t)
    direct = closed(t, pparts)
    rows = [frozenset(i for i in index if p[l, i] is not None) for l in index]
    cols = {i for l, i in p if p[l, i] is not None}
    nil = mask(i for i in range(len(t)) if t[i][i] == 0)
    full = (1 << len(t))-1
    chain = all(x <= y or y <= x for x in rows for y in rows)
    internal = any(row and row != cols for row in rows)
    if not cols:
        predicted = set(range(1, full+1, 2))
    elif internal:
        predicted = {full, nil} if chain else {full}
    else:
        # Every supported cell has the same set of group labels.
        predicted = {nil}
        k = next(iter(cols))
        m = next(l for l in index if rows[l])
        for h in normals:
            ok = True
            for (l, i), a in p.items():
                if a is not None and mul[mul[inv[p[l, k]]][a]][
                        mul[inv[p[m, i]]][p[m, k]]] not in h:
                    ok = False
            if ok:
                base = mask(pos for (i, a, l), pos in list(ids.items())[1:]
                            if p[l, i] is not None and mul[p[l, i]][a] in h)
                predicted.update((base, base | nil))
    check(predicted == direct, 'primary', p, predicted ^ direct)
    if chain:
        proper = len(set(rows) - {frozenset(index)})
        layer = set(bits(nil))
        for _ in range(proper):
            check(layer != {0}, 'early zero')
            layer = {t[x][y] for x in layer for y in bits(nil)}
        check(layer == {0}, 'late zero')
    regular = all(rows) and len(cols) == len(index)
    count = 0
    if regular:
        actual = closed(t, nparts)
        predicted_n = nil_list(nil, t) | supported_list(index, p, ids, data)
        check(actual == predicted_n, 'natural', p, predicted_n ^ actual)
        count = len(actual)
    return len(direct), int(regular), count


def run(n, degree, cases):
    data = group(degree)
    totals = [0, 0, 0]
    matrices = 0
    for entries in cases:
        p = dict(zip(product(range(n), repeat=2), entries, strict=True))
        results = test(range(n), p, data)
        for k, v in enumerate(results):
            totals[k] += v
        matrices += 1
    print(f'{n}x{n} S{degree}: {matrices} matrices, {totals[0]} primary, '
          f'{totals[1]} regular matrices, {totals[2]} natural', flush=True)


if __name__ == '__main__':
    run(2, 2, product((None, 0, 1), repeat=4))
    run(3, 1, product((None, 0), repeat=9))
    run(2, 3, [(0, None, None, 0), (1, 2, 4, None), (2, 4, 5, 1), (0, 0, 0, 0)])
    print('PASS. Counts are summed over matrices. Only regular matrices enter the N counts.')
