"""Independent small-degree comparisons for planar conjugacy.

Python 3.10+ with the standard library. A rectangle is (top, bottom, mates).
Each vertex is its own mate at a singleton. The two rows are numbered
left to right, top first. Multiplication traces connected components.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb


def check(p, *context):
    if not p:
        raise ValueError(context)


def cat(n):
    return comb(2*n, n)//(n+1)


def completions(n, partial):
    if not partial:
        return cat(n//2) if n % 2 == 0 else 0
    return sum(comb(n, 2*i)*cat(i) for i in range(n//2+1))


def matchings(row, partial):
    if not row:
        yield ()
        return
    x = row[0]
    if partial:
        for rest in matchings(row[1:], partial):
            yield ((x, x),) + rest
    for j in range(1, len(row), 1 if partial else 2):
        for a in matchings(row[1:j], partial):
            for b in matchings(row[j+1:], partial):
                yield ((x, row[j]),) + a + b


def rect(a, b, edges):
    mates = [-1]*(a+b)
    for i, j in edges:
        check(mates[i] == mates[j] == -1)
        mates[i] = j
        mates[j] = i
    check(-1 not in mates)
    return a, b, tuple(mates)


def diagrams(n, partial=False):
    row = tuple(range(n)) + tuple(reversed(range(n, 2*n)))
    ds = [rect(n, n, pairs) for pairs in matchings(row, partial)]
    check(len(set(ds)) == len(ds) == completions(2*n, partial))
    return ds


def identity(n):
    return rect(n, n, ((i, n+i) for i in range(n)))


def rank(x):
    a, _, m = x
    return sum(j >= a for j in m[:a])


def stack(x, y):
    a, b, m = x
    r, c, h = y
    check(r == b)
    # Outer degrees are at most one and internal degrees at most two.
    live = set(range(a+b+c))
    out = [-1]*(a+c)
    circles = 0
    while live:
        todo = [live.pop()]
        tips = []
        while todo:
            i = todo.pop()
            if i < a:
                tips.append(i)
            if i >= a+b:
                tips.append(i-b)
            if i < a+b and m[i] in live:
                live.remove(m[i])
                todo.append(m[i])
            if i >= a and a+h[i-a] in live:
                live.remove(a+h[i-a])
                todo.append(a+h[i-a])
        if tips:
            check(len(tips) <= 2)
            i, j = tips[0], tips[-1]
            out[i], out[j] = j, i
        else:
            circles += 1
    check(-1 not in out)
    return (a, c, tuple(out)), circles


def table(ds):
    index = {x: i for i, x in enumerate(ds)}
    def mul(x, y):
        z, loops = stack(x, y)
        return index[z], loops
    return [[mul(x, y) for y in ds] for x in ds]


def selections(n, face):
    for mask in range(1 << len(face)):
        blocks = frozenset(e for j, e in enumerate(face) if mask >> j & 1)
        exposed = tuple(i for i in range(n) if all(i not in e for e in blocks))
        if all(not (i < p < j) for i, j in blocks for p in exposed):
            yield blocks, exposed


@cache
def half(n, blocks, exposed, upper):
    k = len(exposed)
    if upper:
        return rect(n, k, list(blocks)+[(p, n+i) for i, p in enumerate(exposed)])
    return rect(k, n, [(k+i, k+j) for i, j in blocks] +
                [(i, k+p) for i, p in enumerate(exposed)])


def cuts(x):
    n, _, w = x
    top = [(i, j) for i, j in enumerate(w[:n]) if i <= j < n]
    bot = [(i-n, j-n) for i, j in enumerate(w) if n <= i <= j]
    for (u, p), (v, q) in product(selections(n, top), selections(n, bot)):
        a, b = half(n, u, p, True), half(n, v, q, False)
        kept = p + tuple(n+i for i in q)
        pos = {v: j for j, v in enumerate(kept)}
        middle = len(p), len(q), tuple(pos[w[i]] for i in kept)
        s, i = stack(b, a)
        yield (u, v), middle, s, i


@cache
def merge(a, b):
    for i, j in a-b:
        for k, h in b:
            if (i in (k,h) or j in (k,h) or i < k < j < h or k < i < h < j):
                return None
    return a | b


def primitive_count(n, patterns, partial):
    # Group inclusion-exclusion terms with identical boundary constraints.
    blank = frozenset()
    counts = {(blank, blank): 1}
    for a, b in sorted(patterns, key=lambda z: len(z[0])):
        new = Counter(counts)
        for (u, v), k in counts.items():
            p = merge(a, u)
            q = merge(b, v)
            if p is not None and q is not None:
                new[p, q] -= k
        counts = {z: k for z, k in new.items() if k}
    def size(face):
        return sum(1 + (i != j) for i, j in face)
    return sum(k * completions(2*n-size(a)-size(b), partial)
               for (a, b), k in counts.items())


def core_and_records(ds, kind):
    n = ds[0][0]
    patterns = set()
    records = defaultdict(list)
    cores = []
    for d, x in enumerate(ds):
        possible = set()
        for pattern, r, s, i in cuts(x):
            if kind == "K":
                records[r, s].append((d, i))
            if (s[0] != s[1] or s != identity(s[0]) or (kind == "K" and i)):
                continue
            possible.add(r)
            if r[0] < n:
                patterns.add(pattern)
        k = min(r[0] for r in possible)
        reduced = [r for r in possible if r[0] == k]
        check(len(reduced) == 1, "ambiguous", kind, x, reduced)
        cores.append(reduced[0])
    prim = sum(r[0] == n for r in cores)
    check(prim == primitive_count(n, patterns, kind == "M"), "primitive", kind, n)
    return cores, prim, records


def check_natural(table, cores, kind):
    # Work in the scalar-zero slice. In K the two recovery equations
    # force zero exponents for both conjugators and no circles there.
    N = len(table)
    indices = range(N)
    k = kind == "K"
    fixes = [[] for _ in indices]
    for e in indices:
        for x in indices:
            a, i = table[e][x]
            b, j = table[x][e]
            if a == b == x and not (k and (i or j)):
                fixes[e].append(x)
    actual = [set() for _ in indices]
    for g in indices:
        for h in indices:
            e, t = table[g][h]
            if k and t:
                continue
            for x in fixes[e]:
                u, i = table[h][x]
                y, j = table[u][g]
                check(not k or i+j == 0)
                # Also test the literal four equations for this witness.
                def m(a, b):
                    z, l = table[a][b]
                    return z, l if k else 0
                check(m(x,g) == m(g,y) and m(y,h) == m(h,x))
                v, l = m(g,y)
                check(l == 0 and m(v,h) == (x,0))
                actual[x].add(y)
    for x in indices:
        check(actual[x] == {y for y in indices if cores[x] == cores[y]},
              "natural", kind, x)


def check_reversal(table, records):
    expected = Counter()
    for f in range(len(table)):
        for g in range(len(table)):
            d, j = table[f][g]
            z, i = table[g][f]
            expected[d,z,j,i] += 1
    actual = Counter()
    for (r, s), pairs in records.items():
        for d, i in pairs:
            for z, j in records.get((s, r), ()):
                actual[d,z,j,i] += 1
    check(actual == expected, "reversal multiplicities")
    return expected


def profiles(n, ds, tab):
    result = []
    for x in range(len(ds)):
        z, ranks, exps = ds.index(identity(n)), [n], [0]
        for _ in range(n+3):
            z, j = tab[z][x]
            ranks.append(rank(ds[z]))
            exps.append(exps[-1]+j)
        check(tab[z][x][0] == z, "stability", n, x)
        t = exps[-1]-exps[-2]
        result.append((ranks[-1],t,tuple(ranks),tuple(exps)))
    return result


def expected_profiles(n):
    # Independent enumeration of the permitted multiplicities.
    size = n+4
    def recur(rem, j, a, b):
        if j == n//2+1:
            if n and not rem and not b[max(i for i in range(j) if a[i])]:
                return
            r = tuple(rem + 2*sum(max(0,h-k)*a[h] for h in range(j))
                      for k in range(size))
            e = tuple(sum(max(0,k-h)*b[h] for h in range(j))
                      for k in range(size))
            yield rem, sum(b), r, e
            return
        for v in range(rem//(2*j)+1):
            for w in range(v+1):
                yield from recur(rem-2*j*v, j+1, a+[v], b+[w])
    return set(recur(n, 1, [0], [0]))


def check_intertwiners(tab, data):
    for x, row in enumerate(tab):
        for y in range(len(tab)):
            shifts = {tab[g][y][1]-i for g, (v, i) in enumerate(row)
                      if v == tab[g][y][0]}
            check(shifts == {data[y][1]-data[x][1]}, "intertwiner", x, y)


def diameter(nodes, graph):
    greatest = 0
    for x in nodes:
        seen = {x}
        front = {x}
        dist = 0
        while front:
            more = set()
            for u in front:
                more.update(graph[u])
            front = more - seen
            if front:
                dist += 1
                seen.update(front)
        check(seen == nodes, "component", x)
        greatest = max(greatest, dist)
    return greatest


def check_distances(n, edges, data):
    # Each scalar-free matching has at most one representative per drift.
    classes = 0
    for t in range(n+2):
        graph = defaultdict(set)
        for x,y,j,i in edges:
            check(data[x][0] == data[y][0] and data[x][1]+j == data[y][1]+i)
            if data[x][1]+j <= t:
                graph[x].add(y)
        for s in range(n%2, n+1, 2):
            nodes = {u for u, (v,h,_,_) in enumerate(data) if v == s and h <= t}
            if not nodes:
                check(s == 0 and t == 0 and n > 0)
                continue
            actual = diameter(nodes, graph)
            d = (n-s)//2
            if d == 0 or (s == 0 and d == 1):
                want = 0
            elif s:
                want = 2*d-1+(t == 1)
            else:
                want = d+(d-2)//t
            check(actual == want, "diameter", n, s, t, actual, want)
            classes += 1
    return classes


def check_thresholds(n, edges, data):
    # Group the ordered reversals independently of how their factors split.
    costs = {}
    graph = defaultdict(set)
    for x, y, i, j in edges:
        c = data[x][1]+i
        check(c == data[y][1]+j)
        costs[x,y] = min(costs.get((x,y), c), c)
        graph[x].add(y)
    thresholds = []
    for s in range(n%2, n+1, 2):
        nodes = {x for x, p in enumerate(data) if p[0] == s}
        actual = max(costs[x,y] for x in nodes for y in graph[x])
        check(actual == n-s-(n > 0 and s == 0), "threshold", n, s, actual)
        d = (n-s)//2
        bound = 0 if not d or (s == 0 and n == 2) else 2*d-1 if s else d
        check(diameter(nodes, graph) == bound, "Jones diameter", n, s)
        thresholds.append(actual)
    return thresholds


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            k = row.bit_length() - 1
            if k not in pivots:
                pivots[k] = row
                break
            row ^= pivots[k]
    return len(pivots)


def check_cocenter(n, edges, data):
    # Compare commutator quotient and ordinary annular trace ranks
    # at both circle values in the field with two elements.
    for a in (0, 1):
        rows = ((a**i << x) ^ (a**j << y) for x,y,i,j in edges)
        dim = len(data) - binary_rank(rows)
        check(dim == n//2+1, "cocenter", n, a, dim)
        ordinary = binary_rank((a**t << s) for s,t,_,_ in data)
        check(ordinary == dim-(n > 0 and n % 2 == 0 and a == 0),
              "ordinary trace", n, a)
        corrected = binary_rank((a**(t-(s == 0 and n > 0)) << s)
                                for s,t,_,_ in data)
        check(corrected == dim, "rescaled trace", n, a)


def main():
    prim = defaultdict(list)
    print("model n diagrams primitive classes profiles diameters edge_thresholds")
    for kind, cap in [("K", 6), ("J", 6), ("M", 3)]:
        for n in range(cap+1):
            ds = diagrams(n, kind == "M")
            tab = table(ds)
            cores, p, records = core_and_records(ds, kind)
            prim[kind].append(p)
            skip_zero = n > 0 and kind == "K" and n % 2 == 0
            step = 1 if kind == "M" else 2
            want = sum(prim[kind][n::-step]) - skip_zero*prim[kind][0]
            check(len(set(cores)) == want, kind, n)
            check_natural(tab, cores, kind)
            profiles_n = distances = thresholds = "-"
            if kind == "K":
                edges = check_reversal(tab, records)
                data = profiles(n, ds, tab)
                check(set(data) == expected_profiles(n), "profile", n)
                check_intertwiners(tab, data)
                profiles_n = len(set(data))
                distances = check_distances(n, edges, data)
                thresholds = check_thresholds(n, edges, data)
                check_cocenter(n, edges, data)
            print(kind, n, len(ds), p, want, profiles_n, distances, thresholds)
            merge.cache_clear()
            half.cache_clear()
    x = rect(9,9,[(0,7),(1,6),(2,5),(3,4),(8,11),(9,10),(12,17),(13,16),(14,15)])
    sizes = {s[0] for _,_,s,i in cuts(x) if not i and s == identity(s[0])}
    check(1 in sizes and 7 not in sizes, "nine points", sizes)
    print("nine-strand return sizes", sorted(sizes))


if __name__ == "__main__":
    main()
