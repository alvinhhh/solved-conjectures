"""Integer checks for the centered five-site window. No external packages."""
from itertools import combinations
from math import gcd


def require(condition, diagnostic):
    if not condition:
        raise ArithmeticError(diagnostic)


def band_histograms(m):
    """Fill rows; forget a column only when every future move would miss it."""
    states = {(0, (0, 0, 0, 0, 0))}
    for i in range(m):
        following = set()
        limit = (1 << max(0, i - 1)) - 1
        for occupied, h in states:
            for j in range(max(0, i - 2), min(m, i + 3)):
                if occupied & (1 << j):
                    continue
                used = occupied | (1 << j)
                if (used & limit) != limit:
                    continue
                v = list(h)
                v[j - i + 2] += 1
                following.add((used, tuple(v)))
        states = following
    return {h for taken, h in states if taken == (1 << m) - 1}


def balanced(m):
    for a in range(m + 1):
        for b in range(m - a + 1):
            for e in range(m - a - b + 1):
                d = 2 * a + b - 2 * e
                c = m - a - b - d - e
                if min(c, d) >= 0 and (m % 4 != 2 or b + c + d):
                    yield a, b, c, d, e


def histogram(p):
    n = len(p)
    require(sorted(p) == list(range(n)), ("bad permutation", p))
    delta = [x - i for i, x in enumerate(p)]
    require(all(abs(x) <= 2 for x in delta), ("outside band", p))
    return tuple(delta.count(z) for z in range(-2, 3))


def build(h):
    a, b, c, d, e = h
    blocks = [(0,)] * c + [(1, 0)] * min(b, d)
    blocks.extend([(1, 2, 0)] * max(0, a - e))
    blocks.extend([(2, 0, 1)] * max(0, e - a))
    if min(a, e) % 2:
        absorb = {(0,): (2, 1, 0), (1, 0): (2, 0, 3, 1),
                  (1, 2, 0): (1, 3, 0, 4, 2), (2, 0, 1): (2, 0, 4, 1, 3)}
        blocks.append(absorb[blocks.pop()])
    blocks.extend([(2, 3, 0, 1)] * (min(a, e) // 2))
    p = []
    for block in blocks:
        start = len(p)
        p.extend(start + j for j in block)
    return p


def endpoints(m):
    result = set()
    for long in (False, True):
        deleted = long and m % 4 == 2
        candidates = [(0, 0), (0, m // 3), (m // 2 - deleted, 0)]
        low = 2 if deleted else m % 2
        high = m // 3 - (m // 3 - m) % 2
        if low <= high:
            candidates.extend(((m - 3 * q) // 2, q) for q in (low, high))
        for p, q in candidates:
            r, s = (0, p) if long else (p, 0)
            h = (s + q, r, m - 2 * p - 3 * q, r + 2 * q, s)
            result.update((h, h[::-1]))
    if m % 4 == 2:
        result.add((m // 2 - 1, 1, 0, 1, m // 2 - 1))
    return result


def sub(u, v):
    return tuple(x - y for x, y in zip(u, v))


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def cross(u, v):
    a, b, c = u
    d, e, f = v
    return b * f - c * e, c * d - a * f, a * e - b * d


def certify_vertices(m, histograms, candidates):
    """Check a proposed hull by all supporting planes and independent incident normals."""
    require(candidates <= histograms, (m, "unattainable vertex"))
    if m < 3:
        require(histograms == candidates and len(candidates) == m, (m, "point or segment"))
        return 0
    # The two equalities determine the omitted c,d from a,b,e.
    pts = {(a, b, e) for a, b, _, _, e in histograms}
    corners = {(a, b, e) for a, b, _, _, e in candidates}
    require(len(pts) == len(histograms), "projection")
    facets = set()
    for u, v, w in combinations(sorted(corners), 3):
        n = cross(sub(u, v), sub(u, w))
        g = gcd(*n)
        if not g:
            continue
        n = tuple(x // g for x in n)
        b = dot(n, u)
        values = [dot(n, x) for x in corners]
        if min(values) == max(values):
            raise ArithmeticError((m, "expected affine dimension 3"))
        if min(values) == b:
            n, b = tuple(-x for x in n), -b
        elif max(values) != b:
            continue
        facets.add((n, b))
    for n, b in facets:
        require(max(dot(n, x) for x in pts) == b, (m, n, b, "outside hull"))
    for point in corners:
        normals = [n for n, b in facets if dot(n, point) == b]
        require(any(dot(a, cross(b, c)) for a, b, c in combinations(normals, 3)),
                (m, point, "not extreme"))
    return len(facets)


def count(m):
    if m <= 10:
        return (1, 2, 5, 5, 9, 6, 9, 9, 9, 10)[m - 1]
    return 5 + 4 * (m % 2) + 4 * (m % 3 != 0) + 3 * (m % 4 == 2)


def main():
    total = planes = 0
    for m in range(1, 33):
        h = set(balanced(m))
        require(band_histograms(m) == h, (m, "histogram criterion"))
        for x in h:
            require(histogram(build(x)) == x, (m, x, "construction"))
        v = endpoints(m)
        require(len(v) == count(m), (m, "vertex count"))
        planes += certify_vertices(m, h, v)
        total += len(h)
    for m in range(33, 10001):
        require(len(endpoints(m)) == count(m), (m, "count formula"))
    print(f"m=1..32: {total} histograms constructed, band DP matched, {planes} facet checks")
    print("All vertices certified for m=1..32. Endpoint counts matched through m=10000.")


if __name__ == "__main__":
    main()
