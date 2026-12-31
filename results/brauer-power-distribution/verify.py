"""Exact checks for the Brauer counts and folded walk identity, Python 3.10+.

The small-degree census only joins matchings. The larger degrees use
formula (1), checked against (2), (7), (9), and the printed B_8 table.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product, zip_longest
from math import comb, factorial, lcm, prod


def check(condition, *error):
    if not condition:
        raise ValueError(error)


def matchings(remaining, mate):
    if not remaining:
        yield tuple(mate)
        return
    a = remaining[0]
    for i, b in enumerate(remaining[1:], 1):
        mate[a], mate[b] = b, a
        yield from matchings(remaining[1:i]+remaining[i+1:], mate)


def stack(x, y):
    """Join the two edge sets and count inner circles as redundant joins."""
    n = len(x)//2
    parent = list(range(3*n))

    def find(a):
        while parent[a] != a:
            a = parent[a]
        return a

    circles = 0
    for offset, mate in ((0, x), (n, y)):
        for l, r in enumerate(mate):
            if l < r:
                a, b = find(l+offset), find(r+offset)
                if a == b:
                    circles += 1
                parent[a] = b
    seen = {}
    out = [-1]*(2*n)
    for i in range(2*n):
        a = find(i if i < n else n+i)
        if a in seen:
            j = seen.pop(a)
            out[i], out[j] = j, i
        else:
            seen[a] = i
    check(not seen and -1 not in out, x, y)
    return tuple(out), circles


def measure(x):
    n = len(x)//2
    power = tuple(range(n, 2*n))+tuple(range(n))
    h, b = [], []
    previous = None
    for j in range(n+1):
        nxt, gain = stack(power, x)
        top = {i for i in range(n) if power[i] >= n}
        later = {i for i in range(n) if nxt[i] >= n}
        check(later <= top and (len(top)-len(later)) % 2 == 0, x, j)
        if previous is not None:
            b.append(gain-previous)
        if later == top:
            perm = {i: power[nxt[i]] for i in top}
            check(set(perm.values()) == top)
            lengths = []
            while top:
                i = min(top)
                size = 0
                while i in top:
                    top.remove(i)
                    i = perm[i]
                    size += 1
                lengths.append(size)
            return tuple(sorted(lengths)), tuple(h), tuple(b)
        h.append((len(top)-len(later))//2)
        power, previous = nxt, gain
    raise ValueError(x)


def partitions(n, bound=1):
    if n == 0:
        yield ()
    for k in range(bound, n+1):
        for rest in partitions(n-k, k):
            yield (k,)+rest


@cache
def lift(r, a, b):
    """Coefficient from (1), by differentiation and the product rule."""
    if b < 0 or b > a:
        return F(0)
    if not a:
        return F(1)
    return ((r+a-1)*lift(r, a-1, b)+lift(r, a-1, b-1)/2)/a


def predicted(n):
    counts = Counter()
    for s in range(n % 2, n+1, 2):
        for p in partitions((n-s)//2):
            h = p[::-1]
            a = tuple(x-y for x, y in zip(h, h[1:]+(0,)))
            ranks = [n-2*sum(h[:i+1]) for i in range(len(h))]
            for b in product(*(range(x+1) for x in a)):
                if not s and n and not b[-1]:
                    continue
                mass = prod((lift(*row) for row in zip(ranks, a, b)), start=F(factorial(n)))
                for lam in partitions(s):
                    z = prod(l**m*factorial(m) for l, m in Counter(lam).items())
                    count = mass/z
                    check(count.denominator == 1 and count > 0, n, lam, h, b)
                    counts[lam, h, b] = int(count)
    check(sum(counts.values()) == prod(range(1, 2*n, 2)), n)
    return counts


def folded(n, steps=(), y=0):
    """Returns with steps +1,-1, plus horizontal steps at zero."""
    if n == 0:
        if not y:
            yield steps
        return
    if y < n:
        yield from folded(n-1, steps+(1,), y+1)
    step = -1 if y else 0
    yield from folded(n-1, steps+(step,), y+step)


def walk_profile(path):
    values = [0]
    for step in path:
        values.append(values[-1]+step)
    flats, drops = path.count(0), []
    while len(path) > flats:
        # Dynamic program for maximum truncated variation along vertices.
        best = [0]
        for j, v in enumerate(values[1:], 1):
            best.append(max(best[k]+max(0, abs(v-values[k])-len(drops))
                            for k in range(j)))
        check(best[-1] == len(path)-flats, values, drops, best[-1])
        removed = {i for i in range(len(path)-1) if path[i:i+2] == (1, -1)}
        check(removed)
        drops.append(len(removed))
        path = tuple(a for i, a in enumerate(path) if i not in removed and i-1 not in removed)
    check(len(drops) == max(values))
    return flats, tuple(drops)


def bridge(n, series):
    # F^2=Q/(1-yzQ)^2. A walk with s horizontal steps occurs s+1 times.
    actual = Counter()
    for k in range(n+1):
        for (s, p), a in series[k].items():
            for (t, q), b in series[n-k].items():
                h = tuple(i+j for i, j in zip_longest(p, q, fillvalue=0))
                actual[s+t, h] += a*b
    want = Counter(walk_profile(path) for path in folded(n))
    check(sum(want.values()) == comb(n, n//2))
    check(actual == {key: (key[0]+1)*v for key, v in want.items()}, n, "bridge")


def convolution(a, b):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(len(a))]


def cumulative(tables):
    # ((1-z Q_i) G_i)^2 = Q_i^v, testing circle markers v=0,1,2,3.
    unit = [1]+[0]*(len(tables)-1)
    q = unit
    for i in range(len(tables)//2+1):
        if i:
            old = q
            q = [1]
            for j in range(1, len(tables)):
                q.append(sum(old[k]*q[j-2-k] for k in range(j-1)))
        target = unit
        for v in range(4):
            g = [F(sum(count*v**sum(b) for (lam, h, b), count in table.items()
                       if len(h) <= i), factorial(n)) for n, table in enumerate(tables)]
            left = convolution(g, [1]+[-x for x in q[:-1]])
            check(convolution(left, left) == target, "cumulative", i, v)
            target = convolution(target, q)


# Index and period frequencies as printed in rStation paper 158, section 9.
REFERENCE = {
    1: {1: 164480, 2: 347473, 3: 196672, 4: 195720, 5: 53760, 6: 98000,
        7: 5760, 8: 5040, 10: 4032, 12: 3360, 15: 2688},
    2: {1: 337680, 2: 294840, 3: 60480, 4: 45360},
    3: {1: 141120, 2: 50400},
    4: {1: 20160},
}


def main():
    tables, series = [], []
    for n in range(13):
        table = predicted(n)
        tables.append(table)
        if n <= 6:
            direct = Counter(measure(x) for x in matchings(tuple(range(2*n)), [0]*(2*n)))
            check(table == direct, n, table-direct, direct-table)
            print("degree", n, "direct", sum(direct.values()), "profiles", len(direct))
        joint, rank, by_period = Counter(), Counter(), Counter()
        for (lam, h, b), count in table.items():
            joint[sum(lam), h] += F(count, factorial(n))
            rank[sum(lam)] += count
            by_period[max(1, len(h)), lcm(*lam)] += count
        series.append(joint)
        bridge(n, series)
        if n == 8:
            check(by_period == {(i, p): k for i, row in REFERENCE.items()
                                for p, k in row.items()}, by_period)
        for s in range(n % 2, n+1, 2):
            k = (n-s)//2
            factor = prod(F(2*n+1-2*j, 2*(j+1)) for j in range(k))
            check(rank[s] == factorial(n)*F(2*s+1, 2*n+1)*factor, n, s)
    cumulative(tables)
    print("B8 index-period table matches")
    print("through degree 12: total, cumulative, rank, marked walks and pruning checks passed")


if __name__ == "__main__":
    main()
