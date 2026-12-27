"""Exact seven-draw certificate. Python 3.10+."""
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations
import json
from math import lcm
from operator import or_
from pathlib import Path

from collections import Counter
from functools import cache
from itertools import groupby, permutations, product


def require(condition, detail="certificate check failed"):
    if not condition:
        raise ArithmeticError(detail)


T = [t for t in range(128) if t.bit_count() == 3]
POINTS = [1 << i for i in range(7)]
members = {t: tuple(j for j in POINTS if t & j) for t in T}


def anchors(p):
    return [a for a in T if all(t == a or not t & a for t in p)]


def cells(p):
    C = [127]
    for t in p:
        C = [v for c in C for v in (c & t, c & ~t) if v]
    return C


def prof(C, z):
    return tuple((c & z).bit_count() for c in C)


@cache
def ties(lengths):
    """All permutations within tied groups, acting on binary row masks."""
    groups = []
    s = 0
    for d in lengths:
        groups.append(permutations(range(s, s+d)))
        s += d
    maps = []
    for p in product(*groups):
        order = sum(p, ())
        v = bytearray(1 << s)
        for b, a in enumerate(order):
            for x in range(1 << a, 1 << s, 2 << a):
                for y in range(x, x+(1 << a)):
                    v[y] |= 1 << b
        maps.append(bytes(v))
    return maps


def canonical(q):
    d = {j: sum(bool(t & j) for t in q) for j in POINTS}
    u = sorted(((tuple(sorted(d[j] for j in members[t])),
                 tuple(sorted((t & x).bit_count() for x in q))), t) for t in q)
    lengths = tuple(len(list(g)) for _, g in groupby(u, key=lambda a: a[0]))
    v = [sum(1 << i for i, (_, t) in enumerate(u) if j & t) for j in POINTS]
    return min(tuple(sorted(p[x] for x in v)) for p in ties(lengths))


@cache
def reps(n):
    if n == 0:
        return [()]
    R = {}
    for q in reps(n-1):
        C = cells(q)
        for z in {prof(C, x): x for x in T}.values():
            p = q+(z,)
            R.setdefault(canonical(p), p)
    return list(R.values())


def signature(p):
    return tuple(sorted(sum(1 << i for i, t in enumerate(p) if t & j) for j in POINTS))


@cache
def prefix_orders():
    out = {}
    for i, p in enumerate(reps(5)):
        for a in permutations(range(5)):
            k = signature(tuple(p[j] for j in a))
            if k not in out:
                out[k] = (i, Counter())
            require(out[k][0] == i)
            restore = tuple(a.index(j) for j in range(5))
            out[k][1][restore] += 1
    return out


@lru_cache(maxsize=1024)
def align(p):
    k = signature(p)
    i, orders = prefix_orders()[k]
    counter = Counter()
    for a in orders:
        counter[tuple(cells(tuple(p[j] for j in a)))] += 1
    require(sum(counter.values()) == len(orders) and 120 % len(orders) == 0)
    return i, list(counter.items())


def bases():
    B = {}
    for i, p in enumerate(reps(5)):
        C = cells(p)
        A = anchors(p)
        good = {prof(C, z) for a in A for z in T if z == a or not z & a}
        for j in [-1]+[h for h, c in enumerate(C) if c.bit_count() > 1]:
            J = {prof(C, z) for z in T if j < 0 or 0 < (C[j] & z).bit_count() < C[j].bit_count()}
            G = sorted(J & good)
            if j >= 0 and any(a & C[j] and C[j] & ~a for a in A):
                G = []
            if G or J-good:
                B[i, j] = G, sorted(J-good)
    return B


class Q:
    """Degree at most four in t, reduced using t^5 = 1769040 - 81t - 30t^3."""
    def __init__(self, a, b=0, c=0, d=0, e=0):
        self.v = a, b, c, d, e

    def __add__(self, y):
        if not isinstance(y, Q):
            y = Q(y)
        return Q(*(a+b for a, b in zip(self.v, y.v)))

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-1)*y

    def __mul__(self, y):
        if not isinstance(y, Q):
            return Q(*(a*y for a in self.v))
        h = [0]*9
        for i, a in enumerate(self.v):
            for j, b in enumerate(y.v):
                h[i+j] += a*b
        for j in range(8, 4, -1):
            h[j-5] += 1769040*h[j]
            h[j-4] -= 81*h[j]
            h[j-2] -= 30*h[j]
        return Q(*h[:5])

    __rmul__ = __mul__

    def __pow__(self, n):
        require(n >= 0)
        return self * self**(n-1) if n else Q(1)

    def zero(self):
        return not any(self.v)

    def positive(self):
        return sum(c*(lo if c >= 0 else hi)**j * den**(4-j)
                   for j, c in enumerate(self.v)) > 0


def quintic(x):
    return x**5 + 30*x**3*den**2 + 81*x*den**4 - 1769040*den**5


den = 10**80
lo, hi = 17*den, 18*den
while hi-lo > 1:
    mid = (lo+hi)//2
    if quintic(mid) < 0:
        lo = mid
    else:
        hi = mid

t = Q(0, 1)
R = t-3  # 6r
S = 270000  # divisible by 10000 and 432
raw = json.loads(Path(__file__).with_name('draw7.json').read_text())
value = raw.pop('L')
D = lcm(*(Fraction(a).denominator for a in value.split()),
        *(Fraction(a).denominator for G, _ in raw.values() for s in G for a in s.split()))


def decode(s):
    return Q(*(int(D*Fraction(v)) for v in s.split()))


L = decode(value)


def det(A):
    if not A:
        return Q(1)
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in A[1:]])
               for j, x in enumerate(A[0]))


def features(i, j, good):
    if j >= 0:
        require(len(good) == 1)
        return [[S]]
    p = reps(5)[i]
    C = cells(p)
    A = anchors(p)
    if len(A) == 5:
        return [[-(S//24)*R], [(S//432)*R*R-S//3], [S]]
    if len(A) == 2:
        return [[-S//3, -(S//18)*R], [S, 0], [-(S//18)*R, -S//3], [0, S]]
    require(len(A) == 1)
    a = A[0]
    counts = [sum(prof(C, z) == b for z in T if not z & a) for b in good]
    u = counts.index(max(counts))
    require(S % (6*counts[u]) == 0)
    h = S//(6*counts[u])
    weights = [6*c for c in counts]
    weights[good.index(prof(C, a))] = R
    return [[-h*weights[y] if x == u else S*int(x == y)
             for y in range(len(good)) if y != u] for x in range(len(good))]


def blocks():
    result = [[] for _ in reps(5)]
    B = bases()
    for key, (entries, nums) in raw.items():
        i, j = map(int, key.split(';'))
        good, rest = B[i, j]
        if entries:
            base = features(i, j, good)
            d = len(base[0])
            F = dict(zip(good, base, strict=True))
            H = [[None]*d for _ in range(d)]
            require(len(entries) == d*(d+1)//2)
            for a in range(d):
                for b in range(a+1):
                    H[a][b] = H[b][a] = decode(entries[a*(a+1)//2+b])
                require(det([row[:a+1] for row in H[:a+1]]).positive())
        else:
            H, d, F = [[D]], 1, {}
        require(len(nums) == d*len(rest) and all(type(x) is int for x in nums))
        for a, h in enumerate(rest):
            F[h] = [v*(S//10000) for v in nums[d*a:d*a+d]]
        result[i].append((j, H, F))
    return result


@lru_cache(maxsize=4096)
def kernel(i, a, b, h):
    value = 0
    for j, H, F in data[i]:
        if a not in F or b not in F:
            continue
        m = 1 if j == -1 else sizes[i][j]*h[j] - a[j]*b[j]
        value += m*sum(x*y*w for x, row in zip(F[a], H) for y, w in zip(F[b], row))
    return value


def kernel_sum(q):
    # 2520 times the symmetrized kernel, additionally scaled by D*S^2.
    total = 0
    for a, b in combinations(range(7), 2):
        p = tuple(z for j, z in enumerate(q) if j not in (a, b))
        i, matches = align(p)
        for C, w in matches:
            total += w*kernel(i, prof(C, q[a]), prof(C, q[b]), prof(C, q[a] & q[b]))
    return total


def check():
    require(S % 432 == S % 10000 == 0)
    require(0 < lo < hi and quintic(lo) < 0 < quintic(hi))
    require(((D+(-1)*L)*(R+24)**7 -
            D*(4*(R+6)**7-3*R**7+(4**7-4)*6**7)).zero())
    global data, sizes
    sizes = [tuple(c.bit_count() for c in cells(p)) for p in reps(5)]
    data = blocks()
    counts = [0, 0]
    for q in reps(7):
        good = bool(anchors(q))
        covered = reduce(or_, q) == 127
        slack = (L-D*int(covered))*(2520*S*S) - kernel_sum(q)
        if good:
            require(slack.zero(), q)
        else:
            require((1000*slack-2520*D*S*S).positive(), q)
        counts[good] += 1
    require([len(reps(n)) for n in range(1, 8)] == [1, 4, 14, 62, 272, 1307, 6178])
    require(counts == [6144, 34])
    print("6178 orbits checked. 34 compatible with zero gap, 6144 with gap > 1/1000.")


if __name__ == '__main__':
    check()
