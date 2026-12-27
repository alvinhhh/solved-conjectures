"""Six-draw certificate. Requires Python 3.10+, draw6.json."""
from fractions import Fraction
from functools import cache, reduce
from itertools import combinations
import json
from math import lcm
from operator import or_
from pathlib import Path

from itertools import permutations, product, groupby


def require(condition, detail="certificate check failed"):
    if not condition:
        raise ArithmeticError(detail)


T = [i for i in range(128) if i.bit_count() == 3]


def anchors(p):
    return [m for m in T if all(t == m or not t & m for t in p)]


def parts(p):
    C = [127]
    for t in p:
        C = [v for c in C for v in (c & t, c & ~t)]
    return C


def prof(C, z):
    return tuple((c & z).bit_count() for c in C)


def key(p):
    return tuple(c.bit_count() for c in parts(p))


@cache
def ties(lengths):
    """Incidence-mask maps for permutations within equal-color column groups."""
    groups = []
    s = 0
    for d in lengths:
        groups.append(tuple(permutations(range(s, s+d))))
        s += d
    maps = []
    for p in product(*groups):
        order = sum(p, ())
        maps.append(tuple(sum(((x >> a) & 1) << b for b, a in enumerate(order))
                          for x in range(1 << s)))
    return maps


def canonical(q):
    degrees = [sum((t >> j) & 1 for t in q) for j in range(7)]
    # Color each column by the three sorted degrees of its coupons.
    u = sorted((tuple(sorted(degrees[j] for j in range(7) if (t >> j) & 1)), t)
               for t in q)
    lengths = tuple(len(list(g)) for _, g in groupby(u, key=lambda p: p[0]))
    v = [sum(((t >> j) & 1) << i for i, (_, t) in enumerate(u)) for j in range(7)]
    return min(tuple(sorted(p[x] for x in v)) for p in ties(lengths))


@cache
def reps(n):
    if n == 0:
        return [()]
    R = {}
    for q in reps(n-1):
        C = parts(q)
        # One draw per profile suffices by within-cell permutations.
        for z in {prof(C, x): x for x in T}.values():
            p = q+(z,)
            R.setdefault(canonical(p), p)
    return list(R.values())


@cache
def mapping():
    """Map each ordered signature to its orbit and orders restoring the representative."""
    out = {}
    for i, p in enumerate(reps(4)):
        for a in permutations(range(4)):
            k = key(tuple(p[j] for j in a))
            if k not in out:
                out[k] = (i, [])
            require(out[k][0] == i)
            out[k][1].append(tuple(a.index(j) for j in range(4)))
    return out


@cache
def align(q):
    i, orders = mapping()[key(q)]
    return i, [tuple(c for c in parts(tuple(q[j] for j in a)) if c) for a in orders]


def bases():
    B = {}
    for i, p in enumerate(reps(4)):
        C = [c for c in parts(p) if c]
        A = anchors(p)
        good = {prof(C, z) for a in A for z in T if z == a or not z & a}
        for j in [-1]+[h for h, c in enumerate(C) if c.bit_count() > 1]:
            J = {prof(C, z) for z in T if j < 0 or 0 < (C[j] & z).bit_count() < C[j].bit_count()}
            G = sorted(J & good)
            if j >= 0 and any(a & C[j] and C[j] & ~a for a in A):
                G = []
            if G or J-good:
                B[i, j] = (G, sorted(J-good))
    return B



# Elements of Z[r] represented by degree at most 3.
class Q:
    def __init__(self, a, b=0, c=0, d=0):
        self.v = a, b, c, d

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
        a, b, c, d = self.v
        w, x, y, z = y.v
        h = [a*w, a*x+b*w, a*y+b*x+c*w, a*z+b*y+c*x+d*w,
             b*z+c*y+d*x, c*z+d*y, d*z]
        for j in (6, 5, 4):
            h[j-4] += 68*h[j]
            h[j-3] -= h[j]
            h[j-2] -= 2*h[j]
            h[j-1] -= 2*h[j]
        return Q(*h[:4])

    __rmul__ = __mul__

    def zero(self):
        return not any(self.v)

    def positive(self):
        return sum(c*(lo if c >= 0 else hi)**j * den**(3-j)
                   for j, c in enumerate(self.v)) > 0


def quartic(x):
    return x**4 + 2*x**3*den + 2*x*x*den**2 + x*den**3 - 68*den**4


den = 10**60
lo, hi = 2*den, 3*den
while hi-lo > 1:
    mid = (lo+hi)//2
    if quartic(mid) < 0:
        lo = mid
    else:
        hi = mid
r = Q(0, 1)
S = 1200000
raw = json.loads(Path(__file__).with_name('draw6.json').read_text())
D = lcm(1319329792, *(Fraction(a).denominator for G, _ in raw.values() for s in G for a in s.split()))
L = Q(-2040580685235, 643128768450, -133122298050, 100022233605)*(D//1319329792)


def det(A):
    if not A:
        return Q(1)
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in A[1:]])
               for j, x in enumerate(A[0]))


def features(i, j, good):
    if j >= 0:
        require(len(good) == 1)
        return [[S]]
    p = reps(4)[i]
    C = [c for c in parts(p) if c]
    A = anchors(p)
    if len(A) == 5:
        return [[-(S//4)*r], [(S//12)*r*r-S//3], [S]]
    if len(A) == 2:
        return [[-S//3, -(S//3)*r], [S, 0], [-(S//3)*r, -S//3], [0, S]]
    require(len(A) == 1)
    a = A[0]
    counts = [sum(prof(C, t) == b for t in T if not t & a) for b in good]
    u = counts.index(max(counts))
    require(S % counts[u] == 0)
    h = S//counts[u]
    counts[good.index(prof(C, a))] = r
    return [[-h*counts[y] if x == u else S*int(x == y)
             for y in range(len(good)) if y != u] for x in range(len(good))]


def blocks():
    result = [[] for _ in reps(4)]
    B = bases()
    for key, (entries, nums) in raw.items():
        i, j = map(int, key.split(','))
        good, rest = B[i, j]
        if entries:
            base = features(i, j, good)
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
        require(len(nums) == d*len(rest))
        for a, h in enumerate(rest):
            F[h] = [v*(S//100000) for v in nums[d*a:d*a+d]]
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


def kernel_sum(q):
    # 360 times the symmetrized kernel, additionally scaled by D*S^2.
    total = Q(0)
    for a, b in combinations(range(6), 2):
        p = tuple(z for j, z in enumerate(q) if j not in (a, b))
        i, matches = align(p)
        require(24 % len(matches) == 0)
        for C in matches:
            total += (24//len(matches))*kernel(i, prof(C, q[a]), prof(C, q[b]),
                                                prof(C, q[a] & q[b]))
    return total


def check():
    require(0 < lo < hi and quartic(lo) < 0 < quartic(hi))
    require((L*(r+4)*(r+4)*(r+4)*(r+4)*(r+4)*(r+4) -
            D*(180*r*r*r*r+1200*r*r*r+3780*r*r+6120*r)).zero())
    global data, sizes
    sizes = [tuple(c.bit_count() for c in parts(p) if c) for p in reps(4)]
    data = blocks()
    counts = [0, 0]
    for q in reps(6):
        good = bool(anchors(q))
        covered = reduce(or_, q) == 127
        slack = (L-D*int(covered))*(360*S*S) - kernel_sum(q)
        if good:
            require(slack.zero(), q)
        else:
            require((200*slack-360*D*S*S).positive(), q)
        counts[good] += 1
    require([len(reps(n)) for n in range(1, 7)] == [1, 4, 14, 62, 272, 1307])
    require(counts == [1283, 24])
    print("1307 orbits checked. 24 compatible with zero gap, 1283 with gap > 1/200.")


if __name__ == '__main__':
    check()
