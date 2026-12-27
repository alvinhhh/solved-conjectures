"""Small, dependency-free cross-checks for the three-color and defect results."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from sys import argv


def sizes(n, low=1):
    """Nondecreasing part sizes."""
    if not n:
        yield ()
    for a in range(low, n + 1):
        for b in sizes(n - a, a):
            yield (a,) + b


def profiles(n):
    """All vertex colorings up to permutation of color names."""
    arr = [0] * n

    def gen(i, k):
        if i == n:
            yield tuple(arr), k
            return
        for j in range(k + 1):
            arr[i] = j
            yield from gen(i + 1, max(j + 1, k))

    yield from gen(1, 1)


def brute(ns, plist):
    """Maximize directly over profiles for 2, 3 and unboundedly many colors.

    At fixed colors, put the conformists on the highest agreement scores in
    each part. Exchanging an inverted pair cannot decrease either payoff.
    Levels below -2 need not be kept, by the explicit balanced split.
    """
    n = sum(ns)
    win = [{} for _ in range(3)]
    for p, k in plist:
        colors = Counter(p)
        pos = 0
        opts = []
        for nj in ns:
            row = p[pos:pos + nj]
            pos += nj
            counts = Counter(row)
            scores = sorted((2 * (colors[c] - counts[c]) - (n - nj) for c in row),
                            reverse=True)
            opts.append([(i, min(scores[i - 1] if i else n,
                                 -scores[i] if i < nj else n))
                         for i in range(nj + 1)
                         if (not i or scores[i - 1] >= -2)
                         and (i == nj or scores[i] <= 2)])
        for choices in product(*opts):
            types = tuple(c for c, v in choices)
            u = min(v for c, v in choices)
            for level in range(0 if k <= 2 else 1 if k == 3 else 2, 3):
                if u > win[level].get(types, -n):
                    win[level][types] = u
    return win


@lru_cache(maxsize=4096)
def boxes(X, a, c, t):
    """All surviving patterns of one part, represented by coordinate extrema."""
    q = len(X)
    d = sum(X) - a
    cells = []
    for x in X:
        A = min(a, x - (d + t + 1) // 2)
        B = max(1, x - (d - t) // 2)
        cells.append([(label, lo, hi)
                      for label, lo, hi in [('0', 0, 0), ('C', 1, A),
                                            ('R', B, a), ('F', B, A)]
                      if lo <= hi])
    result = set()
    for pattern in product(*cells):
        labels, low, high = zip(*pattern)
        low, high = list(low), list(high)
        ok = True
        for label, limit in [('C', c), ('R', a - c)]:
            subset = [i for i in range(q) if labels[i] == label]
            if len(subset) == q and limit < a:
                ok = False
            elif len(subset) == 1:
                i = subset[0]
                high[i] = min(high[i], limit)
            elif len(subset) == q - 1:
                i, = set(range(q)) - set(subset)
                low[i] = max(low[i], a - limit)
        if not ok or any(l > h for l, h in zip(low, high)):
            continue
        if sum(low) <= a <= sum(high):
            L = tuple(max(l, a - sum(high) + h) for l, h in zip(low, high))
            H = tuple(min(h, a - sum(low) + l) for l, h in zip(low, high))
            result.add((L, H))
    return result


def totals(n, q, upper):
    if q == 1:
        if n <= upper:
            yield (n,)
        return
    for x in range(min(n, upper), (n + q - 1) // q - 1, -1):
        for rest in totals(n - x, q - 1, x):
            yield (x,) + rest


def interval_test(ns, cs, q, t):
    """Test (2) directly by summing extrema, for small instances only."""
    n = sum(ns)
    for X in totals(n, q, n):
        states = {((0,) * q, (0,) * q)}
        rem = n
        for a, c in zip(ns, cs):
            rem -= a
            nxt = set()
            for L, H in boxes(X, a, c, t):
                for lo, hi in states:
                    ll = tuple(x + y for x, y in zip(lo, L))
                    hh = tuple(x + y for x, y in zip(hi, H))
                    if all(l <= x <= h + rem for l, x, h in zip(ll, X, hh)):
                        nxt.add((ll, hh))
            states = nxt
            if not states:
                break
        if states:
            return True
    return False


def binary_test(ns, cs, t):
    n = sum(ns)
    for x in range(n // 2, n + 1):
        reach = {0}
        for a, c in zip(ns, cs):
            allowed = set()
            for v in range(a + 1):
                z = 2 * x - n + a - 2 * v
                if abs(z) <= -t or (v == c and z >= t) or (v == a - c and z <= -t):
                    allowed.add(v)
            reach = {u + v for u in reach for v in allowed if u + v <= x}
        if x in reach:
            return True
    return False


def check_defect():
    cases = 0
    for m in range(4, 25, 2):
        for r in range(3, m + 1):
            if m % r:
                continue
            k = m // 2 + m // r
            for s in range(1, 25):
                h = s - s // r
                rows = []
                for i in range(m):
                    row = [0] * k
                    row[i // 2] = h
                    row[m // 2 + i // r] = s - h
                    rows.append(row)
                defect = max(sum(col) - v for col in zip(*rows) for v in col if v)
                if not (defect == h == ((3 * m - 2 * k) * s + 2 * m - 1) // (2 * m)):
                    raise AssertionError('check.py failed at check 167')
                cases += 1
    print('Balanced constructions checked:', cases, flush=True)


def check_reduction():
    """Compare numerical matching with all unrestricted groupings into triples.

    The strict capacity inequalities separately rule out any split row, or
    any group of four rows. The target check uses the vertex payoff directly.
    """
    p = 3
    data = list(combinations_with_replacement(range(1, 5), p))
    counts = Counter()
    for x, y, z in product(data, repeat=3):
        total = sum(x + y + z)
        if total % p:
            continue
        target = total // p
        match = any(all(a + b + c == target for a, b, c in zip(x, yy, zz))
                    for yy in permutations(y) for zz in permutations(z))
        M = 2 * max(x + y + z + (target,)) + 1
        L = 16 * p * M
        rows = (tuple(L + 2 * a for a in x) + tuple(L + M + b for b in y)
                + tuple(L + 3 * M + c for c in z))
        H = 5 * L + 8 * M + 2 * target
        n = sum(rows)
        t = n - H
        if not (t > 0 and 4 * p * max(rows) < (4 * p + 1) * min(rows)):
            raise AssertionError('check.py failed at check 195')
        if not (3 * p * max(rows) - n < max(rows) and H < 5 * max(rows)):
            raise AssertionError('check.py failed at check 196')
        if not (2 * n > p * H + (p - 1) * max(rows)):
            raise AssertionError('check.py failed at check 197')
        if not (H + max(rows) < 8 * min(rows)):
            raise AssertionError('check.py failed at check 198')

        def partition(rest):
            if not rest:
                return True
            for i, j in combinations(range(1, len(rest)), 2):
                group = rest[0], rest[i], rest[j]
                if min(n - a - 2 * (sum(group) - a) for a in group) < t:
                    continue
                if partition(tuple(v for k, v in enumerate(rest) if k not in (0, i, j))):
                    return True
            return False

        if not (match == partition(rows)):
            raise AssertionError((x, y, z, target))
        counts[match] += 1
    if not (counts[False] and counts[True]):
        raise AssertionError('check.py failed at check 213')
    print('Matching reductions checked:', counts[True], 'yes,', counts[False], 'no.', flush=True)


def check_examples():
    # Positive threshold, one active color with an exceptional part. The
    # attempted two groups (outside the first part and inside it) would fail.
    sizes = (13, 16, 7, 7)
    counts = ((1, 6, 6), (15, 0, 1), (2, 3, 2), (0, 4, 3))
    if not (tuple(map(sum, counts)) == sizes):
        raise AssertionError('check.py failed at check 222')
    n = sum(sizes)
    active = sum(row[0] for row in counts)
    if not (active - counts[1][0] == 3 < 4):
        raise AssertionError('check.py failed at check 225')
    if not (n - sizes[1] - 2 * (sum(sizes[2:]) - sum(row[0] for row in counts[2:])) < 4):
        raise AssertionError('check.py failed at check 226')
    payoffs = []
    for i, row in enumerate(counts):
        for j, v in enumerate(row):
            if v:
                matches = sum(other[j] for other in counts) - v
                score = 2 * matches - (n - sizes[i])
                payoffs.append(score if (i, j) == (0, 0) else -score)
    if not (min(payoffs) == 4):
        raise AssertionError('check.py failed at check 234')

    # At the boundary of Theorem 4, S=4.
    boundary = ((4, 0, 0), (4, 0, 0), (0, 2, 2), (0, 2, 2), (0, 1, 1), (0, 1, 1))
    if not (min(20 - sum(row) - 2 * (sum(rr[j] for rr in boundary) - v)
               for row in boundary for j, v in enumerate(row) if v) == 8):
        raise AssertionError('check.py failed at check 238')

    # Check the triangular convolution recurrence directly against its kernel.
    def P(i, j):
        return int(0 <= i <= 8 and 0 <= j <= 8 and (3 * i + 7 * j) % 5 < 2)

    for d in range(9):
        for j in range(9):
            q = 0
            for i in range(9):
                q += sum(P(i, j - v) - P(i - d - 1 + v, j - v) for v in range(d + 1))
                if not (q == sum(P(i - u, j - v) for u in range(d + 1)
                                for v in range(d + 1 - u))):
                    raise AssertionError('check.py failed at check 250')


def main():
    check_examples()
    check_reduction()
    check_defect()
    sharp = ((1, 3, 4), (0, 0, 3))
    for q, u in [(2, -1), (3, 0)]:
        if not (interval_test(*sharp, q, u)):
            raise AssertionError('check.py failed at check 260')
        if not (not interval_test(*sharp, q, u + 1)):
            raise AssertionError('check.py failed at check 261')
    ntests = nhybrid = 0
    for n in range(3, 10 if '--full' in argv else 8):
        plist = list(profiles(n))
        cnt = 0
        for ns in sizes(n):
            if len(ns) < 3:
                continue
            wins = brute(ns, plist)
            for cs in product(*(range(a + 1) for a in ns)):
                two, three, full = (w[cs] for w in wins)
                if any(cs):
                    if not (three == full):
                        raise AssertionError((ns, cs, three, full))
                    nhybrid += 1
                    cnt += 1
                else:
                    if not (two >= 0):
                        raise AssertionError('check.py failed at check 277')
                if n <= 7:
                    for q, optimum in [(2, two), (3, three)]:
                        for t in {-1, 0, 1, optimum, optimum + 1} - {-2}:
                            if not (interval_test(ns, cs, q, t) == (t <= optimum)):
                                raise AssertionError((ns, cs, q, t))
                            if q == 2:
                                if not (binary_test(ns, cs, t) == (t <= optimum)):
                                    raise AssertionError('check.py failed at check 283')
                            ntests += 1
        print('n =', n, 'unlabeled colorings =', len(plist),
              'instances with conformists =', cnt, flush=True)
    print('Passed:', nhybrid, 'compression comparisons,', ntests, 'interval comparisons.')


if __name__ == '__main__':
    main()
