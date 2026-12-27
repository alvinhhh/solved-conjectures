#!/usr/bin/env python3
"""Independent exact certificate for the three-cutoff rank-JR obstruction.

Python >= 3.10, standard library only. Run with or without -O.
Variables in Poly are polynomials in x = s - 12, with x a nonnegative integer.
"""
from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
import sys


class Invalid(Exception):
    pass


def check(ok, why):
    if not ok:
        raise Invalid(why)


@dataclass(frozen=True)
class Poly:
    c: tuple

    def __init__(self, *coeff):
        a = list(coeff)
        while a and a[-1] == 0:
            a.pop()
        object.__setattr__(self, 'c', tuple(a))

    def __add__(self, other):
        a, b = self.c, poly(other).c
        n = max(len(a), len(b))
        return Poly(*(u + v for u, v in zip(a + (0,)*(n-len(a)), b + (0,)*(n-len(b)))))

    __radd__ = __add__

    def __neg__(self):
        return Poly(*(-v for v in self.c))

    def __sub__(self, other):
        return self + (-poly(other))

    def __rsub__(self, other):
        return poly(other) + (-self)

    def __mul__(self, other):
        b = poly(other).c
        out = [0] * (len(self.c) + len(b))
        for i, u in enumerate(self.c):
            for j, v in enumerate(b):
                out[i+j] += u*v
        return Poly(*out)

    __rmul__ = __mul__

    def at(self, s):
        return sum(v*(s-12)**i for i, v in enumerate(self.c))


def poly(a):
    return a if isinstance(a, Poly) else Poly(a)


def ge(a, b, why):
    gap = poly(a) - b
    check(all(v >= 0 for v in gap.c), f'{why}: gap {gap.c}')


def eq(a, b, why):
    check(poly(a) == poly(b), why)


S = Poly(12, 1)
K, Q = 324*S, 29*S+1
M = 59*S-10
O, Z, P = range(3)  # one ordinary column, special column, common pool
POP = (K*3*S, K*2*S, K)
WIDTH = (9, 1, 1)
# (number of distinct ordinary columns, per-column demand, Z demand, pool demand)
FAMILIES = ((1, 30*S-10, Poly(), 29*S),
            (3, 9*S, 3*S-10, 29*S),
            (2, 9*S, 12*S-10, 29*S))


def profile(families=FAMILIES):
    eq(sum(c*n for c, n in zip(WIDTH, POP)), K*Q, 'electorate')
    eq(9*(36*S), K, 'nine-row partition')
    for width, o, z, p in families:
        check(1 <= width <= 9, 'column width')
        eq(width*o + z + p, M, 'support size')
        for need, have in zip((o, z, p), POP):
            ge(need, 0, 'negative subset')
            ge(have, need+1, 'room to choose subsets')
        ge(o, 1, 'ordinary incidence')
        ge(p, 1, 'pool incidence')
    # Every family is nonempty and the pool has incident candidates in
    # each segment. Fixed supporters leave room for independent extensions.
    ge(families[0][1], 27*S, 'ordinary core')
    ge(54*S, families[0][1]+1, 'distinct groups')
    eq(families[0][2], 0, 'Z cannot see B early')
    ge(families[0][3], 1, 'assigned pool voter')
    eq(M-2*Q, S-12, 'factor two margin')
    ge(M, 2*Q, 'factor two')
    eq(59*Q - 29*M, 349, 'limit gap')
    eq((M+59)*Q - M*(Q+29), 349, 'strict increase')
    # Capacities times number of members exhaust precisely the assigned
    # voters. Upper bounds for residual support use cumulative approvals.
    def stage(load, unassigned, caps):
        ge(Q, load, 'assignment overload')
        eq(K*load + unassigned, K*Q, 'assignment partition')
        for cap in caps:
            ge(Q, cap+1, 'unassigned quota')
    stage(9*3*S+2*S, POP[P], [1]+[f[3] for f in families])  # W, 1..rE
    stage(9*3*S+2*S+1, 0, [0])                              # W, later
    stage(1, 9*POP[O]+POP[Z], [9*3*S+2*S])                 # W', rank 1
    stage(27*S+1, POP[Z], [2*S, 1]+[f[2] for f in families])
    stage(27*S+1+2*S, 0, [0])
    # If fewer than ell members occur, at most (ell-1)q assigned
    # plus q-1 unassigned voters can share the outside name.
    eq((K-1)*Q + (Q-1), K*Q-1, 'capacity identity')
    for ell in range(1, 4):
        eq((ell-1)*Q+(Q-1), ell*Q-1, 'PJR+ counting')
    ge(3*Q, M+1, 'families support fewer than three quotas through rE')


def literal(s, corrupt=False):
    """Concrete construction by disjoint voter-ID intervals and incidences.

    Names before padding are tagged rows or (family, columns, subsets).
    Private names are tagged (voter, segment, offset). Unlisted names in
    the strict suffix can be taken in a fixed global order skipping repeats.
    """
    k, q = K.at(s), Q.at(s)
    pop = tuple(v.at(s) for v in POP)
    sizes = tuple(w*n for w, n in zip(WIDTH, pop))
    need = [(w, a.at(s), z.at(s), p.at(s)) for w, a, z, p in FAMILIES]
    # Compute incidences two ways. For a fixed voter, one selected subset
    # is constrained to contain that voter; the other choices remain free.
    degree = [[1, 0, 0], [1, 0, 0], [0, 0, 0]]
    names = k
    for j, (w, a, z, p) in enumerate(need):
        choices = [comb(n, d) for n, d in zip(pop, (a, z, p))]
        count = comb(9, w)*choices[O]**w*choices[Z]*choices[P]
        names += count
        for who, demand in enumerate((a, z, p)):
            if not demand:
                continue
            fixed = comb(pop[who]-1, demand-1)
            per = (comb(8, w-1) if who == O else comb(9, w))*fixed
            per *= prod(c**(mult-int(h == who))
                        for h, (c, mult) in enumerate(zip(choices, (w, 1, 1))))
            check(per*sizes[who] == count*demand*(w if who == O else 1),
                  'literal incidence')
            degree[who][j] += per
    lengths = [max(col) for col in zip(*degree)]
    check(lengths[0] >= 2 and min(lengths) > 0, 'strict common cutoffs')
    for who, n in enumerate(sizes):
        for j in range(3):
            pad = lengths[j] - degree[who][j]
            check(pad >= 0, 'negative padding')
            names += n*pad
    check(names >= sum(lengths)+1, 'completion space')
    # Ordinary IDs are column-local and row-major. Z and pool IDs use
    # separate namespaces. Verify actual designated voters, not fractional
    # loads. Each core is extended cyclically inside its own domain.
    def interval(start, size, total):
        check(0 <= start < total and 0 <= size <= total, 'bad domain')
        first = min(size, total-start)
        return (((1 << first)-1) << start) | ((1 << (size-first))-1)
    used = [0]*11
    seen = set()
    def assign(domain, subset):
        check(not (used[domain] & subset), 'duplicate assignment')
        used[domain] |= subset
    for i in range(k):
        group, col = divmod(i, 9)
        begin = group*9*3*s
        core = interval(begin, 27*s, pop[O])
        extended = interval(begin, need[0][1], pop[O])
        pool = interval(i, need[0][3], pop[P])
        check(core & extended == core and pool & (1 << i), 'missing approval')
        check(extended.bit_count() == need[0][1] and pool.bit_count() == need[0][3],
              'wrong subset sizes')
        key = (col, extended, pool)
        check(key not in seen, 'repeated B candidate')
        seen.add(key)
        assign(col, core)
        assign(9, interval(i*2*s, 2*s, pop[Z]))
        assign(10, 1 << (0 if corrupt and i == 1 else i))
        check(core.bit_count()+2*s+1 == q, 'literal committee load')
    check(len(seen) == k, 'wrong endpoint size')
    for mask, n in zip(used, [pop[O]]*9 + [pop[Z], pop[P]]):
        check(mask == (1 << n)-1, 'literal partition')
    return tuple(v.bit_length() for v in lengths)


# Graph vertices store (B,D,E,private). Rows occupy the remaining k-t seats.
# A witness is forced if the demanded supporters fit the guaranteed
# unrepresented populations. Charge a private name once in EACH domain,
# and a D/E once in EACH unused column, even when that overcounts coverage.
def obstruction(state, stage, families=FAMILIES):
    b, d, e, private = state
    t = sum(state)
    w, *demand = families[stage]
    check(9-b >= w, 'too few unused columns')
    active = (b, d if stage >= 1 else 0, e if stage >= 2 else 0)
    for domain, (start, wanted) in enumerate(zip((3*S*t, 2*S*t, K), demand)):
        loss = poly(private)
        for family, count in enumerate(active):
            if domain == O and family == 0:
                continue
            loss += count*families[family][domain+1]
        ge(start-loss, wanted, 'insufficient residual supporters')
    ge(demand[P], 1, 'nonempty witness')


def forbidden(u):
    b, d, e, private = u
    t = sum(u)
    if t == 10 and b < 9:
        return 0
    if t <= 9 and b == 6 and e:
        return 1
    if t <= 9 and b == 7 and not e:
        return 2
    return None


def neighbors(u, double=False):
    # -1 designates a row. Include same-type substitutions as loops.
    for leave, enter in product(range(-1, 4), repeat=2):
        if leave >= 0 and not u[leave]:
            continue
        v = list(u)
        if leave >= 0:
            v[leave] -= 1
        if enter >= 0:
            v[enter] += 1
        yield tuple(v)
    if double:
        yield (u[0]+1, u[1], u[2]+1, u[3])


def explore(blocked, double=False):
    start = (0, 0, 0, 0)
    queue, seen = deque([start]), {start}
    boundary = Counter()
    while queue:
        u = queue.popleft()
        for v in set(neighbors(u, double)):
            if v in blocked:
                boundary[blocked[v]] += 1
                continue
            if sum(v) > 10 or v[0] > 7:
                return None
            if v not in seen:
                seen.add(v)
                queue.append(v)
    return seen, boundary


def graph():
    blocked = {}
    states = [v for v in product(range(11), repeat=4) if sum(v) <= 10]
    check(len(states) == comb(14, 4), 'missing states')
    for v in states:
        stage = forbidden(v)
        if stage is not None:
            obstruction(v, stage)
            blocked[v] = stage
    # Cross-check generated neighborhoods against the full exchange metric
    # on the five types, including the implied row count.
    def lifted(v):
        return (-sum(v), *v)
    for v in states:
        if sum(v) > 9 or v[0] > 6 or v in blocked:
            continue
        a = lifted(v)
        direct = {u for u in states if sum(abs(x-y) for x, y in zip(a, lifted(u))) <= 2}
        check(direct == set(neighbors(v)), 'incomplete neighborhood')
    result = explore(blocked)
    check(result is not None, 'separator leaked')
    reached, boundary = result
    check(reached == {v for v in states if v[0] <= 6 and sum(v) <= 9 and v not in blocked},
          'wrong reachable set')
    check(set(boundary) == {0, 1, 2}, 'missing boundary')
    for j in range(3):
        check(explore({u:h for u,h in blocked.items() if h != j}) is None,
              'dropped restriction did not open abstract graph')
    check(explore(blocked, True) is None, 'two entrants did not open abstract graph')
    return len(states), Counter(blocked.values()), len(reached), boundary


def rejects(fn, expected):
    try:
        fn()
    except Invalid as error:
        check(expected in str(error), f'unexpected rejection: {error}')
        return
    raise Invalid('negative control accepted: '+expected)


def main():
    profile()
    literal(12)
    bits = literal(13)
    counts, blocked, reached, edges = graph()
    b, d, e = FAMILIES
    rejects(lambda: profile((b, (3, d[1]+1, *d[2:]), e)), 'support size')
    rejects(lambda: profile(((1, b[1]-1, b[2], b[3]+1), d, e)), 'unassigned quota')
    rejects(lambda: profile(((1, b[1]-1, Poly(1), b[3]), d, e)), 'Z cannot see B early')
    rejects(lambda: literal(13, True), 'duplicate assignment')
    rejects(lambda: obstruction((6, 3, 0, 0), 1), 'insufficient residual')
    rejects(lambda: obstruction((7, 1, 1, 0), 2), 'insufficient residual')
    rejects(lambda: obstruction((9, 0, 0, 1), 0), 'too few unused')
    check(Fraction(M.at(12), Q.at(12)) == 2 < Fraction(M.at(13), Q.at(13)),
          'threshold crossing')
    print('PASS s >= 12, bound at s=12,13 and limit:', 2, Fraction(M.at(13), Q.at(13)), Fraction(59,29))
    print('literal s=13: k =', K.at(13), 'n =', (K*Q).at(13), 'segment length bits =', bits)
    print('states', counts, 'blocked B,D,E', tuple(blocked[j] for j in range(3)),
          'reachable', reached, 'boundary edges', tuple(edges[j] for j in range(3)))
    print('PASS 7 input mutations, 3 omitted restrictions, 1 double-entry control')


if __name__ == '__main__':
    try:
        main()
    except Invalid as exc:
        sys.exit('FAIL: '+str(exc))
