"""Exact finite witnesses for omitted triples. Standard Python 3."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def require(condition, detail="certificate check failed"):
    if not condition:
        raise ArithmeticError(detail)



def witness(denominator):
    v = Q(1, denominator)
    core = Q(1, 2) - 3*v
    law = {}
    for side in ((1, 2, 3), (4, 5, 6)):
        law[frozenset(side)] = core
        for pair in combinations(side, 2):
            law[frozenset((*pair, 7))] = v
    require(len(law) == 8 and sum(law.values()) == 1 and min(law.values()) > 0)
    marg = [sum(p for t, p in law.items() if i in t) for i in range(1, 8)]
    m = max(marg)
    require(marg == [Q(1, 2)-v]*6 + [6*v] and m == Q(1, 2)-v)
    F3 = sum(law[a]*law[b]*law[c] for a,b,c in product(law, repeat=3) if a & b & c)
    gap = m**3 + (1-m)**3 - F3
    require(F3 == Q(1,4) + 162*v**3)
    require(gap == 3*v**2*(1-54*v) > 0)
    print(denominator, 'm', m, 'F3', F3, 'f3(m) - F3', gap)
    return law, m, F3


if __name__ == '__main__':
    _, m0, f0 = witness(82)
    require(m0 == Q(20,41) and f0 == Q(34501,137842))
    law, m, F3 = witness(96)
    h = Q(63,128)
    require(h**3 + (1-h)**3 == F3 == Q(4099,16384))
    require(h/m == Q(189,188))
    k = 380
    require(sum(Q(comb(k,j),188**j) for j in range(5)) > 7)
    # Direct inclusion-exclusion independent of the union bound.
    fk = 0
    for size in (1,2,3):
        for s in combinations(range(1,8),size):
            mass = sum(p for t,p in law.items() if t.issuperset(s))
            fk += (-1)**(size+1)*mass**k
    require(0 < fk <= 7*m**k < h**k)
    print('No family parameter can dominate at both 3 and 380.')
