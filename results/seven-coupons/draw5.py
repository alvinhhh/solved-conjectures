"""Exact five-draw certificate, Python 3.10+ standard library."""
from fractions import Fraction
from functools import cache, reduce
from itertools import combinations, permutations
import json
from math import lcm
from operator import or_
from pathlib import Path


def require(condition, detail="certificate check failed"):
    if not condition:
        raise ArithmeticError(detail)


# Arithmetic on a + b*t + c*t^2, where t^3 = 168 - 4*t - 3*t^2.
class Q:
    def __init__(self, a, b=0, c=0):
        self.a, self.b, self.c = a, b, c

    def __add__(self, y):
        if not isinstance(y, Q):
            y = Q(y)
        return Q(self.a+y.a, self.b+y.b, self.c+y.c)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-1)*y

    def __mul__(self, y):
        a, b, c = self.a, self.b, self.c
        if not isinstance(y, Q):
            return Q(a*y, b*y, c*y)
        d, e, f = y.a, y.b, y.c
        h = c*f
        g = b*f + c*e - 3*h
        return Q(a*d + 168*g, a*e + b*d + 168*h - 4*g, a*f + b*e + c*d - 4*h - 3*g)

    __rmul__ = __mul__

    def zero(self):
        return self.a == self.b == self.c == 0

    def positive(self):
        # A lower bound, with the two nonconstant terms bounded separately.
        return (self.a*den**2 + self.b*den*(lo if self.b >= 0 else hi)
                + self.c*(lo if self.c >= 0 else hi)**2) > 0


den, lo = 10**12, 4479488465387
hi = lo + 1
t = Q(0, 1)
triples = [i for i in range(128) if i.bit_count() == 3]
prefixes = [(7, y, z) for y, z in [
    (7, 7), (70, 70), (70, 69), (100, 100), (70, 38), (100, 70), (100, 98),
    (112, 112), (100, 84), (112, 100), (100, 82), (112, 104), (100, 28), (112, 76)]]
raw = json.loads(Path(__file__).with_name('draw5.json').read_text())
D = lcm(*(Fraction(a).denominator for G, _ in raw.values() for s in G for a in s.split()))
S = 6000  # all feature vectors scaled by S, all Gram matrices by D
L = Q(41485437, -4224720, -449037)*(D//17850625)


def det(A):
    if not A:
        return Q(1)
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in A[1:]])
               for j, x in enumerate(A[0]))


def cells(p):
    C = [127]
    for x in p:
        C = [v for c in C for v in (c & x, c & ~x)]
    return tuple(C)


def profile(C, z):
    return tuple((c & z).bit_count() for c in C)


def anchors(p):
    return [m for m in triples if all(x == m or not (x & m) for x in p)]


# Special feature rows for the scalar blocks, lexicographically ordered
# among the profiles extending the prefix compatibly. Entries are scaled by S.
special = {
    0: [[-750*t], [125*t*t-2000], [S]],
    1: [[S, 0, 0], [-1500*t, -3000, -3000], [0, S, 0], [0, 0, S]],
    2: [[S, 0, 0, 0], [-3000*t, -S, -S, -S], [0, S, 0, 0], [0, 0, S, 0], [0, 0, 0, S]],
    7: [[-2000, -1000*t], [S, 0], [-1000*t, -2000], [0, S]],
    11: [[S, 0, 0], [-2*S, -S, -3000*t], [0, S, 0], [0, 0, S]]
}


def blocks():
    result = [[] for p in prefixes]
    for key, (entries, nums) in raw.items():
        i, j = map(int, key.split(','))
        p = prefixes[i]
        C = tuple(c for c in cells(p) if c)
        profiles = {profile(C, z) for z in triples
                    if j == -1 or 0 < (C[j] & z).bit_count() < C[j].bit_count()}
        good = sorted({profile(C, z) for z in triples for m in anchors(p)
                       if z == m or not (z & m)} & profiles)
        if entries:
            base = special[i] if j == -1 else [[S]]
            d = len(base[0])
            F = dict(zip(good, base, strict=True))
            H = [[None]*d for _ in range(d)]
            require(len(entries) == d*(d+1)//2)
            for a in range(d):
                for b in range(a+1):
                    s = entries[a*(a+1)//2 + b]
                    H[a][b] = H[b][a] = Q(*(int(D*Fraction(v)) for v in s.split()))
                require(det([row[:a+1] for row in H[:a+1]]).positive())
        else:
            H, d, F = [[Q(D)]], 1, {}
        rest = sorted(profiles - set(good))
        require(len(nums) == d*len(rest))
        for a, h in enumerate(rest):
            F[h] = [v*(S//1000) for v in nums[d*a:d*a+d]]
        result[i].append((j, H, F))
    return result


@cache
def kernel(i, a, b, h):
    value = Q(0)
    for j, H, F in data[i]:
        if a not in F or b not in F:
            continue
        m = 1 if j == -1 else sizes[i][j]*h[j] - a[j]*b[j]
        value += m*sum(x*y*w for x, row in zip(F[a], H) for y, w in zip(F[b], row))
    return value


def signature(p):
    return tuple(c.bit_count() for c in cells(p))


indices = {signature(p): i for i, p in enumerate(prefixes)}
sizes = [tuple(x for x in signature(p) if x) for p in prefixes]


@cache
def align(p):
    matches = []
    for u in permutations(p):
        if signature(u) in indices:
            matches.append((indices[signature(u)], tuple(c for c in cells(u) if c)))
    require(matches and len({i for i, _ in matches}) == 1)
    return matches


def kernel_sum(q):
    # 60 times the symmetrized kernel, additionally scaled by D*S^2.
    total = Q(0)
    for a, b in combinations(range(5), 2):
        p = tuple(z for j, z in enumerate(q) if j not in (a, b))
        matches = align(p)
        require(6 % len(matches) == 0)
        for i, C in matches:
            total += (6//len(matches))*kernel(i, profile(C, q[a]), profile(C, q[b]),
                                              profile(C, q[a] & q[b]))
    return total


def representatives():
    # Extend representatives by every possible draw. Two lists coincide
    # up to labels and order iff their sorted row multisets agree after
    # permuting columns. Each row is the incidence mask of one coupon.
    R = [()]
    for n in range(1, 6):
        maps = [tuple(sum(((v >> j) & 1) << i for i, j in enumerate(p))
                      for v in range(1 << n)) for p in permutations(range(n))]
        seen = set()
        next_R = []
        for q in R:
            for z in triples:
                p = q + (z,)
                rows = tuple(sorted(sum(((x >> j) & 1) << i for i, x in enumerate(p))
                                    for j in range(7)))
                if rows in seen:
                    continue
                next_R.append(p)
                seen.update(tuple(sorted(m[v] for v in rows)) for m in maps)
        R = next_R
        require(len(R) == [1, 4, 14, 62, 272][n-1])
    return R


def check():
    def cubic(x):
        return x**3 + 3*x*x*den + 4*x*den**2 - 168*den**3
    require(0 < lo < hi and cubic(lo) < 0 < cubic(hi))
    require(D % 17850625 == 0)
    require((L*(t+8)*(t+8)*(t+8)*(t+8)*(t+8) -
            D*(480*t*t*t+4800*t*t+20160*t)).zero())
    global data
    data = blocks()
    counts = [0, 0]
    for q in representatives():
        good = bool(anchors(q))
        covered = reduce(or_, q) == 127
        slack = (L-D*int(covered))*(60*S*S) - kernel_sum(q)
        if good:
            require(slack.zero(), q)
        else:
            require((100*slack-60*D*S*S).positive(), q)
        counts[good] += 1
    require(counts == [257, 15])
    print("272 orbits checked. 15 compatible with zero gap, 257 with gap > 1/100.")


if __name__ == '__main__':
    check()
