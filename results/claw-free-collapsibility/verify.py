"""Small independent checks of the filtration and the degree-three family.

Run with Python 3.10 or newer. Only the standard library is used.
"""

from collections import Counter
from itertools import combinations, product
from math import comb


def check(test, detail):
    if not test:
        raise ArithmeticError(detail)


def bits(mask):
    while mask:
        low = mask & -mask
        yield low
        mask ^= low


def join(masks):
    result = 0
    for mask in masks:
        result |= mask
    return result


def independent(mask, neighbors):
    return all(not mask & neighbors[v] for v in bits(mask))


def claw_free(neighbors):
    return all(not independent(x | y | z, neighbors)
               for row in neighbors.values()
               for x, y, z in combinations(bits(row), 3))


def branch(faces, double):
    """Generate the free faces only. Replay against the full complex below."""
    if not faces:
        return
    if double:
        pivot = double & -double
        double ^= pivot
    else:
        support = join(faces)
        if support in faces:
            yield 0
            return
        pivot = next((a for a, b in combinations(bits(support), 2)
                      if a | b not in faces), None)
        check(pivot is not None, ("missing pair", faces))
    link = {s ^ pivot for s in faces if s & pivot}
    for s in branch(link, double):
        yield s | pivot
    yield from branch({s for s in faces if not s & pivot}, double)


def replay_order(g, n, count):
    independent_sets = [u for u in range(1 << len(g)) if independent(u, g)]
    bad = [u for u in independent_sets if u.bit_count() == n]
    faces = {t for t in range(1 << len(g)) if all(t & a != a for a in bad)}
    order = sorted((u for u in independent_sets if u.bit_count() < n),
                   key=lambda u: (u.bit_count(), u), reverse=True)
    for a in order:
        check(a in faces, ("missing star", g, n, a))
        link = {t ^ a for t in faces if t & a == a}
        support = join(link)
        doubles = sum(x for x in g if (g[x] & a).bit_count() == 2)
        singles = sum(x for x in g if (g[x] & a).bit_count() == 1)
        check(not support & ~(singles | doubles), ("unsupported", a, link))
        # Every minimal nonface on the surviving ground has ≤2 single contacts.
        nonfaces = [s for s in range(1 << len(g)) if not s & ~support and s not in link]
        for s in nonfaces:
            if all(s ^ x in link for x in bits(s)):
                check((s & singles).bit_count() <= 2, ("obstruction", a, s, link))
                count["minimal_nonfaces"] += 1
        cap = a.bit_count() + sum(g[x].bit_count() for x in bits(a)) // 2
        deletion = {t for t in faces if t & a != a}
        for extra in branch(link, doubles):
            free = extra | a
            check(free in faces and free.bit_count() <= cap, ("cost", g, n, a, free, cap))
            cofaces = {t for t in faces if t & free == free}
            check(join(cofaces) in cofaces, ("not free", g, n, a, free))
            faces -= cofaces
            count["steps"] += 1
        check(faces == deletion, ("star", g, n, a))
        count["stars"] += 1
    check(not faces, ("residual", g, n))
    count["filtrations"] += 1


def all_small(count):
    for size in range(6):
        pairs = list(combinations(bits((1 << size) - 1), 2))
        for code in range(1 << len(pairs)):
            g = {1 << i: 0 for i in range(size)}
            for k, (x, y) in enumerate(pairs):
                if code >> k & 1:
                    g[x] |= y
                    g[y] |= x
            if claw_free(g):
                count["graphs"] += 1
                for n in range(1, size + 2):
                    replay_order(g, n, count)


def subdivisions(lengths):
    edge = []
    new = 4
    for (x, y), r in zip(combinations(range(4), 2), lengths, strict=True):
        path = [x, *range(new, new + 2 * r), y]
        edge.extend(zip(path, path[1:]))
        new += 2 * r
    inc = [0] * new
    endpoints = {}
    for i, (a, b) in enumerate(edge):
        endpoints[1 << i] = (1 << a) | (1 << b)
        inc[a] |= 1 << i
        inc[b] |= 1 << i
    g = {1 << i: (inc[a] | inc[b]) ^ (1 << i) for i, (a, b) in enumerate(edge)}
    return g, inc, endpoints


def perfect(uncovered, inc, endpoints):
    if not uncovered:
        yield 0
        return
    a = (uncovered & -uncovered).bit_length() - 1
    for e in bits(inc[a]):
        pair = endpoints[e]
        if pair & uncovered == pair:
            for rest in perfect(uncovered ^ pair, inc, endpoints):
                yield rest | e


def check_odd(lengths, count):
    g, inc, endpoints = subdivisions(lengths)
    n = 2 + sum(lengths)
    check(len(g) == 2 * n + 2 and len(inc) == 2 * n, lengths)
    check(max(row.bit_count() for row in g.values()) == 3 and claw_free(g), lengths)
    matches = list(perfect((1 << len(inc)) - 1, inc, endpoints))
    check(len(matches) == len(set(matches)) == 3, ("matchings", lengths))
    check(all(m.bit_count() == n and independent(m, g) for m in matches), lengths)
    signature = {e: sum(1 << i for i, m in enumerate(matches) if m & e) for e in g}
    check(set(signature.values()) == set(range(1, 7)), ("classes", lengths))
    marked = [next(e for e in g if signature[e] == 1 << i) for i in range(3)]
    color = {e: s & -s for e, s in signature.items()}
    pairs = {x | y for x, y in combinations(g, 2) if signature[x] | signature[y] == 7}
    check(all(x | y not in pairs for x, y in combinations(marked, 2)), lengths)
    # A free codimension-three face is certified by a unique hitting subpair.
    for pair in pairs:
        x, y = bits(pair)
        check(any(z not in (x, y) and x | z not in pairs and y | z not in pairs for z in g),
              ("coface", lengths, pair))
    count["pair_collapses"] += len(pairs)
    if n == 8:
        # Check the lower certificate directly on this graph, including repeats.
        def value(x, y, z):
            return int(color[x] | color[y] | color[z] == 7)

        check(value(*marked), lengths)
        for a, b, c in combinations(g, 3):
            if value(a, b, c):
                check(all((a | b | c) & m for m in matches), (a, b, c))
        for a, b, c, d in product(g, repeat=4):
            check(value(a, b, c) ^ value(a, b, d) ^ value(a, c, d) ^ value(b, c, d) == 0,
                  (a, b, c, d))
            count["parity_tuples"] += 1
    count["subdivisions"] += 1


def length_vectors(total, slots):
    if slots == 1:
        yield (total,)
        return
    for part in range(1, total - slots + 2):
        for tail in length_vectors(total - part, slots - 1):
            yield (part, *tail)


def main():
    count = Counter()
    all_small(count)
    for n in range(8, 13):
        for lengths in length_vectors(n - 2, 6):
            check_odd(lengths, count)
    check(count["subdivisions"] == comb(10, 6), count)
    for key in sorted(count):
        print(key, count[key])


if __name__ == "__main__":
    main()
