"""Exact, small checks for the chain construction. Python 3.10+, standard library."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product


def check(ok, context):
    if not ok:
        raise ArithmeticError(context)


def bits(x):
    while x:
        v = x & -x
        yield v
        x ^= v


def union(values):
    u = 0
    for v in values:
        u |= v
    return u


def chain(k, s):
    n = 7 * k + s + 1
    incident = [0] * (4 * k)
    ends = {}
    representatives = []

    def path(x, y, length):
        internal = list(range(len(incident), len(incident) + length - 1))
        incident.extend([0] * len(internal))
        route = [x] + internal + [y]
        first = 1 << len(ends)
        for v, w in zip(route, route[1:]):
            edge = 1 << len(ends)
            incident[v] |= edge
            incident[w] |= edge
            ends[edge] = (1 << v) | (1 << w)
        return first

    for i in range(k):
        for j, d in product(range(2), repeat=2):
            e = path(4 * i + j, 4 * i + 2 + d, 3)
            if j == 0:
                representatives.append(e)
        if i:
            for j in range(2):
                path(4 * i - 2 + j, 4 * i + j, 2)
    path(0, 1, 3 + 2 * s)
    path(4 * k - 2, 4 * k - 1, 3)
    check(len(incident) == 2 * n and len(ends) == 2 * n + 2 * k, "sizes")
    check(len(set(ends.values())) == len(ends), "simple")
    neighbors = {e: union(incident[v.bit_length() - 1] for v in bits(pair)) ^ e
                 for e, pair in ends.items()}
    check(max(x.bit_count() for x in neighbors.values()) == 3, "degree")
    for hood in neighbors.values():
        for u, v, w in combinations(bits(hood), 3):
            check(neighbors[u] & (v | w) or neighbors[v] & w, "claw")
    reached = 1
    while True:
        more = reached | union(neighbors[e] for e in bits(reached))
        if more == reached:
            break
        reached = more
    check(reached.bit_count() == len(ends), "connectivity")

    @lru_cache(None)
    def perfect(mask):
        if not mask:
            return (0,)
        # Expose forced path choices before branching on another terminal.
        choices = None
        for bit in bits(mask):
            current = [e for e in bits(incident[bit.bit_length() - 1])
                       if mask & ends[e] == ends[e]]
            if not current:
                return ()
            if choices is None or len(current) < len(choices):
                choices = current
        out = []
        for e in choices:
            out.extend(e | m for m in perfect(mask ^ ends[e]))
        return tuple(out)

    matchings = perfect((1 << (2 * n)) - 1)
    perfect.cache_clear()
    check(all(m.bit_count() == n for m in matchings), "matching size")
    return ends.keys(), representatives, matchings


def ranks(facets, k):
    """Find all rational reduced Betti numbers of the nerve on the matchings."""
    faces = {0}
    for facet in facets:
        u = facet
        while u:
            faces.add(u)
            u = (u - 1) & facet
    size = Counter(x.bit_count() for x in faces)
    pivots = {}
    rank = Counter()
    for x in sorted(faces - {0}):
        c = {x ^ v: Fraction((-1) ** i) for i, v in enumerate(bits(x))}
        while c:
            key = max(c)
            if key not in pivots:
                scale = c[key]
                pivots[key] = {f: v / scale for f, v in c.items()}
                rank[x.bit_count()] += 1
                break
            coeff = c[key]
            for f, v in pivots[key].items():
                c[f] = c.get(f, 0) - coeff * v
                if not c[f]:
                    del c[f]
    for d in range(max(size) + 1):
        check(size[d] - rank[d] - rank[d + 1] == int(d == k + 1), (d, k))
    check(max(size) >= k + 1, k)
    return len(faces)
def row_queries(rows, chosen=0):
    """Produce a deletion/link collapse sequence on a product of two row families."""
    if not rows:
        yield chosen
        return
    row, *tail = rows[0]
    if tail:
        # For each accepted vertex in order, previous ones were rejected.
        for v in bits(row):
            yield from row_queries([tail] + rows[1:], chosen | v)
    # Either every vertex was rejected, or this last row was forced empty.
    yield from row_queries(rows[1:], chosen)


def replay(k, sets, rows):
    """Check uniqueness of the maximal coface at each step, including the empty face."""
    faces = {t for t in range(1 << (2 * k)) if all(t & m != m for m in sets)}
    steps = 0
    for small in row_queries(rows):
        check(small in faces and small.bit_count() <= k - 2, ("cost", small, sets))
        cofaces = {t for t in faces if t & small == small}
        check(union(cofaces) in cofaces, ("coface", small, sets))
        faces -= cofaces
        steps += 1
    check(not faces, ("unremoved", sets))
    return steps


def examine(k, s, count):
    edges, reps, matches = chain(k, s)
    count["graphs"] += 1
    count["perfect matchings"] += len(matches)
    full = (1 << len(matches)) - 1
    support = {e: sum(1 << i for i, m in enumerate(matches) if m & e) for e in edges}
    special = [support[e] for e in reps]
    check(all(any(x & u == x for x in special) for u in support.values()), "omission")
    # Recover the two phases from the observed representative patterns.
    words = [sum(1 << j for j, e in enumerate(reps) if e & m) for m in matches]
    phases = []
    for parity in (0, 1):
        rows = [3 << (2 * i) for i in range(parity, k, 2)]
        expected = {sum(t) for t in product(*(list(bits(r)) for r in rows))}
        phases.append((rows, expected))
    check(len(set(words)) == len(matches), "repeated word")
    check(set(words) == phases[0][1] | phases[1][1], "phase structure")
    if s == 0 and k <= 5:
        count["nerves over rationals"] += 1
        count["nerve faces"] += ranks({full ^ u for u in support.values()}, k)
    # Deleting edge e removes the matching indices in its support. Linking it
    # leaves their indices alone. Enumerate all distinct residual systems.
    outcomes = {full}
    for u in {support[e] for e in edges if e not in reps}:
        outcomes |= {t & ~u for t in outcomes}
    count["residual systems"] += len(outcomes)
    for t in outcomes:
        surviving = {words[v.bit_length() - 1] for v in bits(t)}
        remaining = []
        for rows, expected in phases:
            within = surviving & expected
            if not within:
                continue
            active = [r & union(within) for r in rows]
            check({sum(t) for t in product(*(list(bits(r)) for r in active))} == within,
                  ("nonproduct", k, s, rows, t))
            remaining.append(active)
        if k <= 4:
            count["trees replayed"] += 1
            count["elementary collapses"] += replay(k, surviving, remaining)


def main():
    counts = Counter()
    for k in range(2, 7):
        for s in (0, 1, 6):
            examine(k, s, counts)
    for name in sorted(counts):
        print(name, counts[name])


if __name__ == "__main__":
    main()
