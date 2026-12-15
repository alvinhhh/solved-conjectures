"""Check the fixed-cost reduction and both dynamic programs. Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial
from random import Random


def ensure(ok, details):
    if not ok:
        raise ArithmeticError(details)


def equilibrium(B, sites, costs, profile, strict=False):
    """Directly change one player's action, recomputing the agent's payoff."""
    def utility(i, assignment):
        s = assignment[i]
        if s is None:
            return F(0)
        b = assignment[:B].count(s)
        m = assignment[B:].count(s)
        return (F(m, b) if i < B else F(b, m)) - costs[i][s]

    for i, old in enumerate(profile):
        u = utility(i, profile)
        for s in (None, *range(sites)):
            if s == old:
                continue
            z = utility(i, profile[:i]+(s,)+profile[i+1:])
            if z > u or (strict and z == u):
                return False
    return True


def full(B, k, costs):
    for profile in product(range(k), repeat=len(costs)):
        if equilibrium(B, k, costs, profile):
            yield profile


def cover_test(q, triples):
    B, k = 3*q, len(triples)
    costs = [tuple(F(1, 4) if i in t else F(5, 2) for t in triples)
             for i in range(B+q)]
    count = sum(set().union(*(triples[s] for s in chosen)) == set(range(B))
                for chosen in combinations(range(k), q))
    profiles = list(full(B, k, costs))
    ensure(len(profiles) == count*factorial(q), (triples, profiles, count))
    for p in profiles:
        ensure(equilibrium(B, k, costs, p, True), ('weak only', p))
    return k**(B+q), len(profiles)


def type_uniform(B, M, pb, pm):
    k = len(pb)
    if not k:
        return B+M == 0
    loads = list(product(range(B+1), range(M+1)))
    entries = [[(F(m, b+1)-pb[s], F(b, m+1)-pm[s], b, m) for b, m in loads]
               for s in range(k)]
    bx = {p[0] for row in entries for p in row}
    mx = {p[1] for row in entries for p in row}
    for eb, em in product(bx, mx):
        seen = {(0, 0)}
        for s, row in enumerate(entries):
            okay = [(b, m) for x, y, b, m in row if x <= eb and y <= em
                    and (not b or F(m, b)-pb[s] >= max(0, eb))
                    and (not m or F(b, m)-pm[s] >= max(0, em))]
            seen = {(i+b, j+m) for i, j in seen for b, m in okay if i+b <= B and j+m <= M}
            if not seen:
                break
        if (B, M) in seen:
            return True
    return False


def location_uniform(k, bakers, millers):
    B, M = len(bakers), len(millers)
    if not k:
        return B+M == 0
    if not B or not M:
        return not any(bakers+millers)
    cb, cm = sorted(bakers), sorted(millers, reverse=True)
    mixed = [(b, m, F(m, b), F(m, b+1), F(b, m+1))
             for b in range(1, B+1) for m in range(1, M+1)]
    for rb, rm in product({x[3] for x in mixed}, {x[4] for x in mixed}):
        allowed = [(b, m, r) for b, m, r, x, y in mixed if x <= rb <= r and y <= rm <= 1/r]
        seen = {(0, 0, F(0))}
        for _ in range(k):
            seen = {(i+b, j+m, r) for i, j, prev in seen for b, m, r in allowed
                    if i+b <= B and j+m <= M and prev <= r
                    and cb[i+b-1] <= r and cm[j] <= 1/r}
            if any(i == B and j == M for i, j, _ in seen):
                return True
    return False


def main():
    a, b, c, d = ({0, 1, 2}, {3, 4, 5}, {1, 2, 3}, {0, 4, 5})
    covers = [(1, []), (1, [a]), (1, [a, a]), (2, [a, b]), (2, [a, c]),
              (2, [a, b, c]), (2, [a, a, b]), (2, [a, c, {2, 3, 4}]), (2, [a, b, c, d])]
    audits = [cover_test(q, triples) for q, triples in covers]
    print('Exact cover instances, profiles, full equilibria',
          len(covers), sum(x for x, _ in audits), sum(y for _, y in audits))

    rng = Random(31244)
    values = tuple(map(F, [0, '1/4', '1/3', '1/2', '2/3', 1, '3/2', 2, '5/2', 3]))
    def sample(n):
        return tuple(rng.choice(values) for _ in range(n))

    tested = yes_tu = yes_lu = 0
    for B, M, k in product(range(4), range(4), range(4)):
        for _ in range(6):
            pb, pm = sample(k), sample(k)
            t = type_uniform(B, M, pb, pm)
            brute = next(full(B, k, [pb]*B + [pm]*M), None)
            ensure(t == (brute is not None), ('TU', B, M, pb, pm, brute))
            cb, cm = sample(B), sample(M)
            loc = location_uniform(k, cb, cm)
            brute = next(full(B, k, [(p,)*k for p in cb+cm]), None)
            ensure(loc == (brute is not None), ('LU', k, cb, cm, brute))
            yes_tu += t
            yes_lu += loc
            tested += 1
    # In this LU example no single site accommodates both high-cost players.
    for cb, cm, expected in [((F(2), F(0)), (F(0), F(1), F(0)), True),
                             ((F(2), F(0), F(0)), (F(0), F(2), F(0)), False)]:
        for k in (1, 2):
            ok = expected and k == 2
            direct = next(full(len(cb), k, [(p,)*k for p in cb+cm]), None)
            ensure(location_uniform(k, cb, cm) == ok == (direct is not None), 'LU sorting')
    # Both types may be indifferent to home.
    ensure(type_uniform(2, 1, (F(1, 2),), (F(2),)), 'weak tests')
    print('TU and LU sampled per class, feasible TU, feasible LU', tested, yes_tu, yes_lu)
    print('PASS')


if __name__ == '__main__':
    main()
