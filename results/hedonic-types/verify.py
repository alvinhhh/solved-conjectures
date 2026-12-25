#!/usr/bin/env python3
"""Exact checks for price-of-stability constructions in simple symmetric
fractional hedonic games (utility = neighbours in own coalition / coalition size).

Python 3.10+ with standard library and integer or Fraction arithmetic.
These are finite checks of selected claims, not proofs of the general results.
Every check goes through check(), so results are identical under `python -O`.
Exit status 0 iff every check (including every negative control) behaves as expected.

Graphs are given by twin classes (size, clique?, class adjacency).  A partition is a
multiset of count vectors, i.e. all partitions are enumerated up to class symmetry,
and Nash stability is tested from the definition, one deviating vertex at a time.
Two reductions are used on the larger instances and are themselves compared with the
unreduced enumeration on small instances:
  whole: a clique class (true twins) is never split;
  prune: no block contains a vertex with zero utility (no graph here has isolated vertices).
"""
import sys
from fractions import Fraction as F

FAILS = []
def check(name, ok):
    print(("ok    " if ok else "FAIL  ") + name)
    if not ok:
        FAILS.append(name)

class Graph:
    def __init__(self, sizes, clique, edges):
        self.n, self.c, k = tuple(sizes), tuple(clique), len(sizes)
        self.adj = [[0] * k for _ in range(k)]
        for i, j in edges:
            self.adj[i][j] = self.adj[j][i] = 1
        self.nb = [[j for j in range(k) if self.adj[i][j]] for i in range(k)]
    def deg(self, i, b, inside):
        """Neighbours in block b of a class-i vertex (inside: the vertex is counted in b)."""
        d = sum(b[j] for j in self.nb[i])
        return d + b[i] - inside if self.c[i] else d
    def edges2(self, b):
        return sum(b[i] * self.deg(i, b, 1) for i in range(len(b)))   # twice the edge count
    def welfare(self, P):
        return sum(F(self.edges2(b), sum(b)) for b in P)

def stable(g, P):
    """Nash stability from the definition (a move to a new singleton never gains strictly)."""
    for bi, b in enumerate(P):
        nb = sum(b)
        for i in range(len(b)):
            if b[i]:
                u = g.deg(i, b, 1)
                for di, d in enumerate(P):
                    if di != bi and g.deg(i, d, 0) * nb > u * (sum(d) + 1):
                        return False
    return True

def partitions(g, whole=False, prune=False):
    k = len(g.n)
    early = [not g.c[i] and all(j < i for j in g.nb[i]) for i in range(k)]
    def vectors(rem, i, v):            # count vectors <= rem, built class by class
        if i == k:
            yield tuple(v)
            return
        r = rem[i]
        cs = (0, r) if (whole and g.c[i] and r) else range(r + 1)
        if prune and r and early[i]:   # independent class, all neighbour classes already decided
            here = any(v[j] for j in g.nb[i])
            if all(rem[j] == v[j] for j in g.nb[i]):
                cs = (r,) if here else ()      # no neighbour is left for a later block
            elif not here:
                cs = (0,)                      # no neighbour in this block
        for c in cs:
            v.append(c)
            yield from vectors(rem, i + 1, v)
            v.pop()
    def rec(rem, mx):                  # blocks in non-increasing lexicographic order
        if not any(rem):
            yield ()
            return
        for v in vectors(rem, 0, []):
            if v > mx or not any(v):
                continue
            if prune and any(v[i] and not g.deg(i, v, 1) for i in range(k)):
                continue
            left = tuple(p - q for p, q in zip(rem, v))
            if prune and any(left[i] and (left[i] == 1 or not g.c[i]) and not any(left[j] for j in g.nb[i])
                             for i in range(k)):
                continue               # some remaining vertex could only get utility zero
            for rest in rec(left, v):
                yield (v,) + rest
    return rec(g.n, g.n)

def stables(g, **kw):
    return [P for P in partitions(g, **kw) if stable(g, P)]

# ---------- graphs ----------
def four_type(w, x, y, a):            # classes 0 W clique, 1 X clique, 2 Y indep, 3 A indep
    return Graph((w, x, y, a), (1, 1, 0, 0), [(0, 1), (1, 3), (2, 3)])

# ---------- 0. the reductions agree with unreduced enumeration ----------
def agree(g):
    return sorted(stables(g)) == sorted(stables(g, whole=True, prune=True))
check("reductions = full enumeration, four-type (w,x,y,a)=(2,2,1,3),(2,2,2,3),(1,2,2,4)",
      all(agree(four_type(*t)) for t in [(2, 2, 1, 3), (2, 2, 2, 3), (1, 2, 2, 4)]))
check("pruning matches full stability enumeration on small cover and path cases",
      all(agree(g) for g in (
          Graph((1, 3, 2), (0, 1, 0), [(0, 1), (0, 2)]),
          Graph((1, 1, 2, 2, 2), (0, 0, 0, 0, 1), [(0, 1), (0, 2), (0, 3), (1, 3), (1, 4)]),
          Graph((1, 1, 2, 2, 1, 1), (0,)*6, [(0, 1), (0, 2), (1, 2), (1, 3), (0, 4), (0, 5), (4, 5)]))))
g = four_type(2, 2, 1, 3)
check("control: full enumeration is strictly larger than the pruned set",
      len(list(partitions(g))) > len(list(partitions(g, whole=True, prune=True))) > 1)

# ---------- 1. four-type graphs: direct stability ----------
def four_type_report(w, x, y, a):
    g = four_type(w, x, y, a)
    st = stables(g, whole=True, prune=True)
    sep = [P for P in st if not any(b[0] and b[1] for b in P)]
    return g, st, sep

inst = []     # (k, w, x, y, a) with a = k(s+1)+1, gap (k+2)y < s, clique threat a+s < (y+1)(w+1)
below = []   # the same families with w one below the clique threat threshold
MORE = "--more" in sys.argv                      # optional larger family y=4 (about 1 s extra)
print("extended instances (--more): " + ("on" if MORE else "off"))
for y, k in [(1, 1), (1, 2), (2, 1), (3, 1)] + [(4, 1)] * MORE:
    s = (k + 2) * y + 1
    x = s - y
    a = k * (s + 1) + 1
    w0 = (a + s) // (y + 1)                      # least w with clique threat
    inst += [(k, w, x, y, a) for w in (w0, w0 + 2)]
    below.append((w0 - 1, x, y, a))
diluted = 0
ok_sep = ok_size = ok_grand = True
for k, w, x, y, a in inst:
    s = x + y
    good = (k + 2) * y < s and a + s < (y + 1) * (w + 1) and a == k * (s + 1) + 1
    g, st, sep = four_type_report(w, x, y, a)
    ok_grand &= good and (g.n,) in st
    ok_sep &= not sep

    if y * (a + w + 1) <= s * w:                 # general form of dilution bound: N_C + 1 >= x(a+w+1)/s >= a+1
        diluted += 1
        for P in st:
            C = next(b for b in P if b[1])
            ok_size &= C[0] == w and w + C[3] >= a and g.welfare(P) <= F(w * (w - 1), sum(C)) + 2 * s
check("four-type: %d instances with clique threat, gap, a=k(s+1)+1: parameters and grand coalition sanity check" % len(inst), ok_grand)
check("four-type: no stable partition separates W from X", ok_sep)
check("four-type: on %d instances with dilution bound: w+u >= a and sw <= w(w-1)/|C| + 2s for all stable P"
      % diluted, ok_size and diluted > 0)
_, _, inside = four_type_report(7, 5, 2, 9)
_, _, outside = four_type_report(7, 5, 2, 14)
check("control: w=7,x=5,y=2, clique threat holds, a=9 forces W with X while a=14 permits separation",
      14 + 7 < 3 * (7 + 1) and not inside and bool(outside))
check("control: clique threat violated by one (w = threshold - 1) gives a stable W|X separation, each family",
      all(four_type_report(*t)[2] for t in below))

# ---------- 2. parameter arithmetic ----------
def nd4(m, da=0):
    y, k, x, w = m, m * m, m ** 3 + 2 * m, m ** 4
    s = x + y
    a = k * (s + 1) + 1 + da
    n = w + x + y + a
    threat = a + s < (y + 1) * (w + 1)
    gap = (k + 2) * y < s
    dilution = a + w + 1 <= (m * m + 3) * w
    window = all(-(-Q * a // (s + 1)) > Q * (a + 1) // s for Q in range(1, y + 1))  # no integer O
    form = (s == (k + 3) * m and n == m**5 + m**4 + 4 * m**3 + m * m + 3 * m + 1 + da and n <= 2 * m**5
            and threat == (4 * m**3 + m * m + 2 * m < m**4) and x * (m * m + 3) == s * (m * m + 2)
            and dilution == (y * (a + w + 1) <= s * w))
    stable_sw = F(w * (w - 1), a + 1) + 2 * s            # |C| > a
    ratio = (stable_sw < 3 * m**3 + 6 * m and w + x - 2 > m**4
             and F(w + x - 2) / stable_sw > F(m, 4))
    return threat, gap, dilution, window, form, ratio
check("nd4, m=5..120: sizes, n<=2m^5, size estimates, integrality window, PoS > m/4",
      all(all(nd4(m)) for m in range(5, 121)))
check("control: m=4 violates clique threat; a-1 opens the integrality window",
      not nd4(4)[0] and all(not nd4(m, -1)[3] for m in (5, 6, 7)))
g = four_type(5 ** 4, 5 ** 3 + 10, 5, 25 * (140 + 1) + 1)
check("nd4, m=5: partition {W},{X},singletons has welfare w+x-2; 2|E|/n < 3m^3+6m",
      g.welfare(((625, 0, 0, 0), (0, 135, 0, 0)) + ((0, 0, 1, 0),) * 5 + ((0, 0, 0, 1),) * 3526)
      == 625 + 135 - 2 and g.welfare((g.n,)) < 3 * 125 + 30)


# ---------- 3. the balanced split ----------
def three_type(a, b, c):
    g = Graph((a, b, c), (1, 0, 0), [(0, 1), (1, 2)])
    if c >= a * b:
        P = ((a, 0, 0), (0, b, c))
    else:
        s = a + c
        t = (a * b + s - 1) // s
        x = t * (s + 1) // b
        P = ((a, t, x - a), (0, b - t, s - x))
    ok = (all(min(v) >= 0 and sum(v) > 0 for v in P)
          and tuple(map(sum, zip(*P))) == g.n)
    return ok and stable(g, P) and 2 * g.welfare(P) >= a - 1 + 2 * b


sizes = [(a, b, c) for a in range(2, 21) for b in range(1, a) for c in range(a, a*b+2)]
check("three types: %d triples, 1 <= b < a <= c <= ab+1 and a <= 20, stability and welfare" % len(sizes),
      all(three_type(*t) for t in sizes))
g = Graph((3, 2, 6), (1, 0, 0), [(0, 1), (1, 2)])
check("control: an even split with intact endpoints fails on (3,2,6)",
      not stable(g, ((3, 1, 0), (0, 1, 6))) and stable(g, ((3, 0, 0), (0, 2, 6))))


# ---------- 4. one and two cover vertices ----------
def one_center(m):
    g = Graph((1, m, m-1), (0, 1, 0), [(0, 1), (0, 2)])
    return (stables(g, whole=True, prune=True) == [(g.n,)]
            and g.welfare((g.n,)) == F(m*m + 3*m - 2, 2*m))


def two_centers(m, L):
    g = Graph((1, 1, L, L, m), (0, 0, 0, 0, 1), [(0, 1), (0, 2), (0, 3), (1, 3), (1, 4)])
    st = stables(g, whole=True, prune=True)
    return bool(st) and all(sum(next(b for b in P if b[4])) >= L+1 and g.welfare(P) < 5 for P in st)


check("one center: grand coalition forced, m=2..10", all(one_center(m) for m in range(2, 11)))
check("two centers: stable bounds for m=2..4, L=m^2", all(two_centers(m, m*m) for m in range(2, 5)))


# ---------- 5. one vertex to a forest ----------
def path_case(N):
    m = 2*N + 2
    g = Graph((1, 1, m-1, m-1) + (1,)*N, (0,)*(N+4),
              [(0, 1), (0, 2), (1, 2), (1, 3)] + [(0, i) for i in range(4, N+4)]
              + [(i, i+1) for i in range(4, N+3)])
    st = stables(g, prune=True)
    return bool(st) and all(len(P) <= 2 and g.welfare(P) < 5 for P in st)


check("one vertex to a forest: all stable partitions for N=2,4", all(path_case(N) for N in (2, 4)))


# ---------- 6. exact prices, using every labelled set partition ----------
def labelled(n, edges):
    return Graph((1,) * n, (0,) * n, edges)


def exact(g, count, optimum, expected):
    all_parts = list(partitions(g))
    scores = {g.welfare(P) for P in all_parts if stable(g, P)}
    return len(all_parts) == count and max(map(g.welfare, all_parts)) == optimum and scores == expected


g = labelled(4, [(0, 1), (0, 2), (1, 2), (0, 3)])
two_pairs = ((1, 0, 0, 1), (0, 1, 1, 0))
check("control: two pairs on the paw are optimal and unstable",
      g.welfare(two_pairs) == max(map(g.welfare, partitions(g))) == 2 and not stable(g, two_pairs))
g = labelled(6, [(i, j) for i in range(4) for j in range(i)] + [(4, 0), (4, 1), (4, 2), (4, 5)])
check("degree four: all 203 partitions, price 6/5", exact(g, 203, 4, {F(10, 3)}))
g = labelled(8, [(0, 1), (0, 2), (1, 2), (0, 3), (3, 4), (4, 5), (4, 6), (4, 7)])
check("one cycle: all 4140 partitions, price 36/35", exact(g, 4140, F(18, 5), {2, F(7, 2)}))
apart = ((1, 0, 0, 1, 0, 0, 0, 0), (0, 1, 1, 0, 1, 1, 1, 1))
check("control: welfare 7/3 partition is unstable", g.welfare(apart) == F(7, 3) and not stable(g, apart))

print("%d checks failed" % len(FAILS) if FAILS else "all checks passed")
sys.exit(1 if FAILS else 0)
