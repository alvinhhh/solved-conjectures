"""Exact local tests and constructed spectral pairs for the order-32 proof."""

from collections import Counter
from itertools import combinations, product
from random import Random


def check(value, *details):
    if not value:
        raise ArithmeticError(details)


def dot(x, y):
    return (x & y).bit_count() & 1


def span(rows):
    space = {0}
    for r in rows:
        if r not in space:
            space |= {x ^ r for x in space}
    return frozenset(space)


def basis(rows):
    result = []
    seen = {0}
    for x in rows:
        if x not in seen:
            result.append(x)
            seen |= {v ^ x for v in seen}
    return result


def walsh(points, dimension=8):
    f = [0] * (1 << dimension)
    for x in points:
        f[x] += 1
    for i in range(dimension):
        bit = 1 << i
        for j in range(0, len(f), 2 * bit):
            for k in range(j, j + bit):
                a, b = f[k], f[k + bit]
                f[k], f[k + bit] = a + b, a - b
    return f


def projection(points, first):
    # Stay in the original space. Each lift is the union of two disjoint
    # translates, and all Walsh coefficients are recomputed from the points.
    k = span(first)
    thick = {x ^ v for x in points for v in k}
    check(len(thick) == len(points) * len(k))
    steps = 0
    while len(thick) < 256:
        n = len(thick)
        w = walsh(thick)
        check(set(w[1:]) <= {0, n // 2, -n // 2})
        support = [s for s in range(1, 256) if w[s]]
        check(len(support) == 4 * (256 // n - 1))
        m = [sum(dot(s, v) for s in support) for v in range(256)]
        check(not any(x % 2 for x in m))
        check(max(m) == 2 * (256 // n))
        direction = m.index(max(m))
        grown = thick | {x ^ direction for x in thick}
        check(len(grown) == 2 * n)
        check(all(256 * sum((x ^ v) in thick for x in thick) % (n*n) == 0
                  for v in range(256)))
        k = span((*k, direction))
        thick = grown
        steps += 1
    check(len(k) == 8 and len({x ^ v for v in k for x in points}) == 256)
    return steps


def row_types():
    patterns = set()
    checked = 0
    for row in product((-8, -4, 0, 4, 8), repeat=4):
        sums = {abs(sum(a*b for a, b in zip(row, signs)))
                for signs in product((-1, 1), repeat=4)}
        if sums <= {0, 8}:
            patterns.add(tuple(sorted(abs(x) for x in row)))
            checked += 1
    check(patterns == {(0, 0, 0, 0), (0, 0, 0, 8), (0, 0, 4, 4)})
    check(checked == 33)
    return checked


def holes():
    # Four simultaneous sign constraints. The radical of the polar
    # of a flat indicator recovers the common kernel of the normals.
    triples = tuple(combinations(range(5), 3))
    index = {x: k for k, x in enumerate(triples)}
    checked = rank_three = 0
    radicals = {}
    for normals in combinations(range(1, 32), 4):
        checked += 1
        size = len(span(normals))
        check(size in (8, 16))
        if size != 8:
            continue
        rank_three += 1
        flat = tuple(x for x in range(32) if not any(dot(x, s) for s in normals))
        check(len(flat) == 4)
        if flat in radicals:
            check(radicals[flat] == span(normals))
            continue
        radicals[flat] = span(normals)
        polar = None
        for offset in range(32):
            if any(offset ^ x < offset for x in flat):
                continue
            f = [int((x ^ offset) in flat) for x in range(32)]
            for j in range(5):
                for x in range(32):
                    if x >> j & 1:
                        f[x] ^= f[x ^ (1 << j)]
            check(all(not b or x.bit_count() <= 3 for x, b in enumerate(f)))
            this = tuple(f[(1 << i) | (1 << j) | (1 << k)] for i, j, k in triples)
            check(any(this) and (polar is None or polar == this))
            polar = this
        rows = [sum(polar[index[tuple(sorted((i, j, k)))]] << k
                    for k in range(5) if k not in (i, j))
                for i, j in combinations(range(5), 2)]
        check(span(rows) == span(normals))
    check((checked, rank_three, len(radicals)) == (31465, 5425, 155))
    return checked, rank_three, len(radicals)


def diagonals():
    # Given a nonempty product support, explicitly list every normal
    # taking the value one on it.
    count = 0
    for n, m in product(range(1, 32), repeat=2):
        active = tuple(h for h in range(32) if dot(h, n) and dot(h, m))
        check(len(active) == (16 if n == m else 8))
        normals = {v for v in range(32) if all(dot(h, v) for h in active)}
        check(normals == {n, m})
        count += 1
    return count


def four_plane(a, b, u, w, swap):
    # Project A along ell and restrict B modulo u. For the reversed
    # orientation the kernel of the point map is u instead.
    cut = [x for x in a if dot(x, u) == (w[u] > 0)]
    check(len(cut) == 4)
    c, d = cut[0] ^ cut[1], cut[0] ^ cut[2]
    check(cut[3] == cut[0] ^ c ^ d)
    ell, = [v for v in range(256) if dot(u, v) and
            all(dot(x, v) == dot(x, c)*dot(x, d) for x in b)]
    pi = [x ^ (ell if dot(u, x) else 0) for x in a]
    check(len(set(pi)) == 32)
    wp = walsh(pi)
    check(all(wp[x ^ y] == 0 for x, y in combinations(b, 2)))
    if swap:
        other, normal, kernel = a, ell, u
    else:
        other, normal, kernel = b, u, ell
    values = walsh(other)
    frequencies = {s for s in range(1, 256) if not dot(s, normal) and values[s]}
    r, t = next((r, t) for r, t in combinations(frequencies, 2) if r ^ t in frequencies)
    return span((r, t, kernel))


def majority(w):
    nz = [s for s in range(1, 256) if w[s]]
    for a, b in combinations(nz, 2):
        if a ^ b < b or not w[a ^ b]:
            continue
        if abs(w[a])+abs(w[b])+abs(w[a ^ b]) <= 32:
            continue
        for j, k in product((-1, 1), repeat=2):
            if j*w[a]+k*w[b]+j*k*w[a ^ b] > 32:
                return a, b
    return ()


def test_pair(a, b, counts, extra):
    check(len(set(a)) == len(set(b)) == 32)
    check(len(span(a)) == len(span(b)) == 256 and 0 in a and 0 in b)
    wa, wb = walsh(a), walsh(b)
    for x, w in ((a, wb), (b, wa)):
        check(all(w[s ^ t] == 0 for s, t in combinations(x, 2)))
        check(all(v % 8 == 0 for v in w))
    # Test the two reductions even when a different one also works.
    odd = [s for s in range(1, 256) if (wa[s] // 8) % 2]
    if not odd:
        check(projection(a, ()) == 3)
        extra['divisible'] += 1
    elif len(odd) == 32 and len(span(s ^ odd[0] for s in odd)) == 32:
        v = next(v for v in range(1, 256) if wb[v] and all(dot(s, v) for s in odd))
        check(projection(a, (v,)) == 2)
        extra['flat'] += 1
    for x, y, w, swap in ((a, b, wa, False), (b, a, wb, True)):
        four = [v for v in range(1, 256) if abs(w[v]) == 24]
        if four:
            k = four_plane(x, y, four[0], w, swap)
            check(len(k) == 8 and len({i ^ v for i in a for v in k}) == 256)
            counts['four'] += 1
            return
    odd = [s for s in range(1, 256) if abs(wa[s]) == 8]
    m = sum(abs(x) == 16 for x in wb)
    mult = Counter(s ^ t for s, t in combinations(b, 2))
    check(sum(mult.values()) == 496)
    check(sum(k*k for k in mult.values()) == 1216 + 48*m)
    check(6*len(mult) >= 1264 - 48*m)
    heavy = majority(wb)
    if heavy:
        first = span(heavy)
        check(len({x ^ v for v in first for x in a}) == 128)
        supported = [s for s in range(1, 256) if wa[s]
                     and not any(dot(s, v) for v in first)]
        v = next(v for v in range(1, 256) if all(dot(v, s) for s in supported))
        k = span((*first, v))
        check(len(k) == 8 and len({x ^ t for x in a for t in k}) == 256)
        counts['majority'] += 1
    else:
        check(m in (0, 1, 2, 4))
        check(m == 4 or len(odd) <= 40)
        if odd:
            check(len(span(x ^ odd[0] for x in odd)) == len(odd) == 32)
            v = next(v for v in range(1, 256) if wb[v] and all(dot(v, x) for x in odd))
            check(projection(a, (v,)) == 2)
            counts['flat'] += 1
        else:
            check(projection(a, ()) == 3)
            counts['divisible'] += 1


def examples():
    rng = Random(202610)
    cases = Counter()
    extra = Counter()
    given = set()
    for variant in range(2):
        if variant == 0:
            a = [x | ((x >> 1 & 7) << 5 if x & 1 else 0) for x in range(32)]
        else:
            a = [x | (int(x & 6 == 6) << 5) | (int(x & 5 == 5) << 6) |
                 (int(x & 3 == 3) << 7) for x in range(32)]
        for _ in range(36):
            if variant == 0:
                # Two permutations give one family of spectral partners.
                p, q = [0] + rng.sample(range(1, 8), 7), rng.sample(range(8), 8)
                b = [y | (((p, q)[y >> 4][y >> 1 & 7] ^ (y >> 1 & 7)) << 5)
                     for y in range(32)]
            else:
                # A rank-one slope chosen independently on four cosets.
                slopes = rng.sample(range(1, 7), 4)
                offsets = [0] + rng.sample(range(8), 3)
                b = []
                for y in range(32):
                    n = slopes[y >> 3]
                    b.append(y | ((offsets[y >> 3] ^ (dot(n, y)*n)) << 5))
            if len(basis(b)) < 8:
                continue
            for left, right in ((a, b), (b, a)):
                key = tuple(sorted(left)), tuple(sorted(right))
                if key not in given:
                    test_pair(left, right, cases, extra)
                    given.add(key)
    # The first two coefficients below have disjoint quadratic pairs.
    # The rank-four combinations form a coset of two coefficient vectors.
    a = [x | (int(x & 3 == 3) << 5) | (int(x & 12 == 12) << 6) |
         (int(x & 5 == 5) << 7) for x in range(32)]
    b = [y | ((int(y & 1 != 0) << 6) if y & 16 else
              ((int(y & 8 != 0) << 5) | (int(y & 2 != 0) << 7))) for y in range(32)]
    for left, right in ((a, b), (b, a)):
        key = tuple(sorted(left)), tuple(sorted(right))
        check(key not in given)
        test_pair(left, right, cases, extra)
        given.add(key)
    check(len(given) == sum(cases.values()) and len(cases) >= 2, len(given), cases)
    check(all(extra[key] for key in ('divisible', 'flat')), extra)
    return len(given), sorted(cases.items()), sorted(extra.items())


if __name__ == '__main__':
    print('valid signed rows', row_types())
    print('normal quadruples, rank three, distinct polar radicals', holes())
    print('nonzero diagonal products', diagonals())
    print('constructed ordered pairs and complementary subspaces', examples())
