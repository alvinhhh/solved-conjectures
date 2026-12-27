"""Small exact controls for the two order reductions. Run with python3 -B -O hardness.py."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod


def check(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def graph(n, edges):
    g = [set() for _ in range(n)]
    for u, v in edges:
        g[u].add(v)
        g[v].add(u)
    return g


def supported(g, p=()):
    if len(p) == len(g):
        yield p
    else:
        u = len(p)
        for v in sorted(g[u] | {u}):
            if v not in p:
                yield from supported(g, p + (v,))


def ring(c):
    return zip(c, c[1:] + c[:1])


def compressed(g, a):
    # For each directed long cycle count full extensions, including other cycles.
    n = len(g)
    M = 64 * (n * max(a))**5
    f = [(M + x - 1) // x for x in a]
    counts = Counter()
    for p in supported(g):
        ways = prod(f[v] for v in range(n) if p[v] == v)
        unseen = set(range(n))
        while unseen:
            c = [min(unseen)]
            while p[c[-1]] != c[0]:
                c.append(p[c[-1]])
            unseen.difference_update(c)
            if len(c) >= 4:
                counts[tuple(c)] += ways
    check(all(counts[c[:1] + c[:0:-1]] == w for c, w in counts.items()), "reversal")

    def score(order):
        # Each four-set has exactly one possible ring in this order, even with chords.
        T = sum(prod(a[v] for v in c) for c in combinations(order, 4)
                if all(v in g[u] for u, v in ring(c)))
        r = {v: i for i, v in enumerate(order)}
        z = sum(w * sum(1 if r[u] < r[v] else -1 for u, v in ring(c))**2
                for c, w in counts.items())
        U = Fraction(M**4 * z, 8 * prod(f))
        check(4 * abs(U - T) < 1, (order, U, T))
        return U, T
    return score


def projection():
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2)]
    g = graph(5, edges)
    f = (2, 1, 3, 1, 2)
    full = list(supported(graph(9, edges + [(0, 5), (2, 6), (2, 7), (4, 8)])))
    fibers = Counter(tuple(x if x < 5 else v for v, x in enumerate(p[:5])) for p in full)
    expected = {p: prod(f[v] for v in range(5) if p[v] == v) for p in supported(g)}
    check(fibers == expected and len(set(fibers.values())) > 1, "projection")
    score = compressed(g, (2, 3, 5, 7, 11))
    values = set()
    for tail in permutations(range(1, 5)):
        o = (0,) + tail
        U, T = score(o)
        check(score(o[::-1]) == (U, T), "order reversal")
        values.add(T)
        # Direct second moments on the nine-vertex graph vs projected circulations.
        z = sum(w * sum((o.index(v) < o.index(x)) - (o.index(v) > o.index(x))
                        for v, x in enumerate(p))**2 for p, w in fibers.items())
        for order in (o + (5, 6, 7, 8), (8, 7) + o[:2] + (5, 6) + o[2:]):
            exc = [sum(order.index(v) < order.index(x) for v, x in enumerate(p)) for p in full]
            moved = [sum(v != x for v, x in enumerate(p)) for p in full]
            check(2 * sum(exc) == sum(moved) and
                  4 * sum(x*x for x in exc) - sum(x*x for x in moved) == z, "moments")
    check(values == {0, 770}, values)
    print("Projection and moments OK, 24 core orders, two leaf placements each")


def chord_control():
    score = compressed(graph(4, combinations(range(4), 2)), (1,)*4)
    for tail in permutations((1, 2, 3)):
        U, T = score((0,) + tail)
        check(U == T == 1 and abs(U/2 - T) > Fraction(1, 4), "missing reverse cycle")
    print("Chord and one-direction negative controls OK")


def cone(m):
    J = [(i, (i+1) % 3) for i in range(m)]
    edges = [(u, v) for i, (x, y) in enumerate(J)
             for u, v in zip((x, 3+2*i, 4+2*i), (3+2*i, 4+2*i, y))]
    h = 3 + 2*m
    g = graph(h+1, edges + [(h, u) for u in range(h)])
    score = compressed(g, [1]*(h+1))

    def costs(o):
        choices = []
        for v in range(3):
            d = sum(1 if o.index(v) < o.index(w) else -1 for w in g[v] - {h})
            choices.append((0, 1) if d == 0 else (int(d > 0),))
        return [sum(b[u] == b[v] for u, v in J) for b in product(*choices)]

    rows = []
    for bits in product((0, 1), repeat=len(edges)):
        arcs = [e if b else e[::-1] for e, b in zip(edges, bits)]
        o = ()
        remaining = set(range(h))
        while remaining:
            sources = remaining - {v for u, v in arcs if u in remaining}
            if not sources:
                break
            o += tuple(sorted(sources))
            remaining -= sources
        if remaining:
            continue
        U, T = score((h,) + o)
        loss = costs(o)
        check(T == sum(v == x for _, v in arcs for x, _ in arcs) and max(loss) <= T, "path charges")
        rows.append((U, T, loss))
    best = min(u for u, _, _ in rows)
    check(min(t for _, t, _ in rows) == m-2 and
          all(t == m-2 and set(loss) == {m-2} for u, t, loss in rows if u == best), "cut")
    if m == 3:
        check(any(t == 1 and len(loss) > 1 for _, t, loss in rows), "missing tie")
    else:
        bad = (3, 0, 4, 6, 2, 5, h, 1)
        good = bad[7:] + bad[:6]
        check(score(bad) == (best, 0) and costs(good) == [0] and 2 in costs(bad),
              "missed wrong rotation")
    print("Cone OK,", m, "edges,", len(rows), "acyclic orientations, min T =", m-2)


def partition(items, yes):
    g = graph(8, product(range(2), range(2, 8)))
    score = compressed(g, (1, 1) + items)
    rows = []
    for mask in range(64):
        left = tuple(i+2 for i in range(6) if mask >> i & 1)
        right = tuple(v for v in range(2, 8) if v not in left)
        U, T = score((0,) + left + (1,) + right)
        s = sum(items[v-2] for v in left)
        check(T == 441 - (s-21)**2, "arc formula")
        rows.append((U, T, s))
    best = max(u for u, _, _ in rows)
    check({s == 21 for u, _, s in rows if u == best} == {yes}, "gap decoder")
    print("Partition OK, 64 assignments, max T =", max(t for _, t, _ in rows), "YES" if yes else "NO")


def longer_arcs():
    # Four hubs, twelve unit items. Same one-gap deficit, different two-gap deficits.
    for gaps, deficit in [((3, 3, 3, 3), 0), ((2, 4, 3, 3), 3), ((2, 3, 4, 3), 4)]:
        order = "".join("H" + "I"*x for x in gaps)
        T = sum("".join(c) in ("HIHI", "IHIH") for c in combinations(order, 4))
        double_loss = sum((sum((gaps*2)[i:i+j]) - 3*j)**2
                          for i in range(4) for j in range(1, 4))
        check(180 - T == deficit and double_loss == 2*deficit, "long arcs")
    print("Four-hub arc controls OK")


if __name__ == "__main__":
    projection()
    chord_control()
    cone(2)
    cone(3)
    partition((6, 7, 8)*2, True)
    partition((6, 8)*3, False)
    longer_arcs()
