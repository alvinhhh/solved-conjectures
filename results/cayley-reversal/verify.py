"""Small exact checks of the finite constants and the encoding in PROOF.md."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial


def verify_constants():
    side = 24
    diagonals = {}
    for x, y in product(range(side), repeat=2):
        diagonals.setdefault(y-x, []).append(x)
    types = 2 * len(diagonals)
    exponent = 2 * sum(len(row)-1 for row in diagonals.values())
    assert types == 94 and exponent == 1058
    conditional = F(2 * types, side**2)
    unconditional = (1 + conditional) / 2
    assert unconditional == F(191, 288) < F(2,3)
    z, growth = F(3,4), F(15,11)
    assert z + F(2,3)*z**2 / (2*(1-z/3)) == 1
    assert growth**2 <= growth + F(1,2)
    assert growth*z == F(45,44)
    assert sum(F(comb(32,j),44**j) for j in range(4)) > 2
    n = 32*(exponent+1)
    assert n == 33888
    assert 11*45**n > 15*2**exponent*44**n
    print("Exact bound holds at n =", n, "and improves by factor", growth*z, "per step")


def verify_encoding(side=3, size=4):
    # Independent small illustration of the implication and the injection.
    grid = list(product(range(side),repeat=2))
    seen = set()
    for seq in product(grid,repeat=size):
        ranks = []
        for i, (x,y) in enumerate(seq):
            ranks.append(1+max((ranks[j] for j,(a,b) in enumerate(seq[:i])
                                if a < x and b < y),default=0))
        triple = any(seq[i][0]<seq[j][0]<seq[k][0] and seq[i][1]<seq[j][1]<seq[k][1]
                     for i,j,k in combinations(range(size),3))
        assert triple == (max(ranks)>=3)
        if triple:
            continue
        types = tuple((r,y-x) for r,(x,y) in zip(ranks,seq))
        lists = {}
        for tag,(x,y) in zip(types,seq):
            lists.setdefault(tag,[]).append(x)
        assert all(xs == sorted(xs, reverse=True) for xs in lists.values())
        encoding = types,tuple(tuple(lists[tag]) for tag in sorted(lists))
        assert encoding not in seen
        seen.add(encoding)
    print("Encoding checked on", len(grid)**size, "sequences including",len(seen),"without a triple")


def verify_contents():
    for n in range(1,7):
        # Enumerate bounded multiplicity compositions and their exact weights.
        total = sum(F(comb(n-j,j),2**j) for j in range(n//2+1))
        assert total >= F(15,11)**(n-1)
        assert (total*factorial(n)).denominator == 1
    print("Doubleton lower counts checked through n = 6")


if __name__ == "__main__":
    verify_constants()
    verify_encoding()
    verify_contents()
