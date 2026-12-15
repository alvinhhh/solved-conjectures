"""Exact finite checks for the fixed-priority word criterion and transient bounds."""

from collections import Counter, defaultdict
from itertools import product
from math import gcd, prod


def check(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def times(x, matrix):
    return tuple(dot(x, col) for col in zip(*matrix))


def minor(m, i, j):
    return [row[:j]+row[j+1:] for k, row in enumerate(m) if k != i]


def det(m):
    if not m:
        return 1
    return sum((-1)**j * a * det(minor(m, 0, j))
               for j, a in enumerate(m[0]) if a)


def words(content):
    if not any(content):
        yield ()
    for v, num in enumerate(content):
        if num:
            rest = list(content)
            rest[v] -= 1
            for w in words(rest):
                yield (v,)+w


def cyclic(w):
    return min(w[i:]+w[:i] for i in range(len(w)))


def feasible(w, a, d, top):
    """Compute the rooted box by prefix changes and enumerate its chip totals."""
    prefix = [tuple(0 for _ in a)]
    for v in w:
        prefix.append(tuple(x+y-(d[v] if i == v else 0)
                            for i, (x, y) in enumerate(zip(prefix[-1], a[v]))))
    check(prefix[0] == prefix[-1], w)
    low = tuple(row[i]-min(z[i] for z in prefix) for i, row in enumerate(a))
    widths = tuple(d[i]-low[i]-max(prefix[t][i] for t, v in enumerate(w) if v > i)
                   for i in range(len(a)-1))
    if min(widths) <= 0:
        return Counter(), 0
    counts = Counter()
    for slack in product(*(range(k) for k in widths)):
        counts.update(range(sum(low)+sum(slack), top+1))
    return counts, prod(widths)


def chips(n, total):
    if n == 1:
        yield (total,)
        return
    for i in range(total+1):
        for z in chips(n-1, total-i):
            yield (i,)+z


def run(start, a, d):
    """Follow the literal first-legal rule until stability or first repeat."""
    c, times_seen, word = start, {}, []
    while c not in times_seen:
        times_seen[c] = len(word)
        for v in range(len(a)):
            if c[v] >= d[v]:
                next_state = [x+y for x, y in zip(c, a[v])]
                next_state[v] -= d[v]
                c = tuple(next_state)
                word.append(v)
                break
        else:
            return len(word), ()
    t = times_seen[c]
    return t, tuple(word[t:])


def audit(a):
    n = len(a)
    d = tuple(map(sum, a))
    lap = [[(d[i] if i == j else 0)-x for j, x in enumerate(row)]
           for i, row in enumerate(a)]
    trees = [det(minor(lap, i, i)) for i in range(n)]
    if min(trees) < 1:
        return Counter()
    count = gcd(*trees)
    rho = tuple(t//count for t in trees)
    ell, period = sum(rho), rho[-1]
    m = minor(lap, n-1, n-1)
    scale = det(m)
    adj = [[(-1)**(i+j)*det(minor(m, j, i)) for j in range(n-1)]
           for i in range(n-1)]
    g = tuple(map(sum, adj))
    b, u = a[-1][:-1], tuple(v-1 for v in d[:-1])
    q = times(b, adj)
    check(tuple(x*period for x in q) == tuple(y*scale for y in rho[:-1]), a)
    top = sum(d)-n+3
    stats = Counter(graphs=1)
    expected, weights = defaultdict(Counter), 0
    for w in words(rho):
        if w != cyclic(w):
            continue
        stats['necklaces'] += 1
        histogram, weight = feasible(w, a, d, top)
        weights += weight
        for total, mult in histogram.items():
            expected[total][w] += mult
    check(weights == count, a, weights, count)

    # Each stable row gives a lattice class. Maximize the potential in that
    # class by direct finite enumeration, independently of the word test.
    rep = {}
    for y in product(*(range(v) for v in d[:-1])):
        key = tuple(x % scale for x in times(y, adj))
        if key not in rep or dot(y, g) > dot(rep[key], g):
            rep[key] = y
    check(len(rep) == scale, a)
    remaining = set(rep)
    thresholds = []
    while remaining:
        key = first = min(remaining)
        levels = []
        while key in remaining:
            remaining.remove(key)
            levels.append(sum(rep[key])+d[-1])
            key = tuple((i+j) % scale for i, j in zip(key, q))
        check(key == first and len(levels) == period, a)
        thresholds.append(max(levels))
    check(len(thresholds) == count, a)

    for total in range(top+1):
        actual = Counter()
        for c in chips(n, total):
            stats['starts'] += 1
            steps, word = run(c, a, d)
            x = c[:-1]
            slack = times(tuple(v-w for v, w in zip(u, x)), adj)
            end = period+max([0]+[(i+j-1)//j for i, j in zip(slack, q)])
            check(steps*scale <= end*(scale+dot(b, g))+dot(x, g), a, c, steps)
            if total > top-3:
                check(word and (steps+ell)*scale >= dot(x, g)-dot(u, g), a, c)
            if not steps and word:
                check(len(word) == ell, a, c)
                if word == cyclic(word):
                    actual[word] += 1
                    stats['cycles'] += 1
        check(actual == expected[total], a, total, actual, expected[total])
        check(sum(actual.values()) == sum(t <= total for t in thresholds), a, total)
    return stats


def main():
    results = Counter()
    for x, y, r, s in product(range(1, 5), range(1, 5), range(3), range(3)):
        results.update(audit(((r, x), (y, s))))
    for mask in product(range(2), repeat=9):
        results.update(audit(tuple(mask[3*i:3*i+3] for i in range(3))))
    for a in [
        ((0,2,1),(1,0,1),(1,0,0)),
        ((1,2,0),(0,0,1),(3,1,1)),
        ((0,1,1,0),(0,1,1,0),(0,0,0,1),(1,0,1,0)),
        ((1,1,0,1),(2,0,0,0),(0,0,1,1),(0,0,1,0)),
    ]:
        results.update(audit(a))
    print(', '.join(f'{v} {k}' for k, v in sorted(results.items())), 'passed')


if __name__ == '__main__':
    main()
