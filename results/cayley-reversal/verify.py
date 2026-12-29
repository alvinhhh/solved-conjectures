"""Small exact checks of the finite constants and the encodings in PROOF.md and GENERAL.md."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial



def require(condition, test):
    if not condition:
        raise ArithmeticError(test)


def verify_slots():
    cells = set()
    for d in range(31):
        for k in range(min(d, 30 - d) + 1):
            cells.add((k + max(d - 15, 0), k + max(15 - d, 0)))
    require(cells == set(product(range(16), repeat=2)), "slot coordinates")
    caps = [min(d, 30 - d) for d in range(31)] * 2
    require(4**sum(caps) == 2**900 <= 2**1058, "initial weight")
    ratios = [sum(F(1, 4**i) for i in range(c + 1)) for c in range(16)]
    require(max(ratios) <= F(4, 3), "successor ratio")
    require(512 + 2*len(caps)*max(ratios) <= 682 <= F(2, 3)*1024, "step bound")
    term = lambda j: (F(1) if j == 1 else F(2, 3))*F(3, 4)**j / factorial(j)
    require(term(1) + term(2) + F(4, 3)*term(3) == 1, "tail allowance")
    require(term(4) / term(3) == F(3, 16), "largest tail ratio")
    print("Verified both halves, all 256 grid cells and the weighted bounds")


def verify_constants():
    side = 24
    diagonals = {}
    for x, y in product(range(side), repeat=2):
        diagonals.setdefault(y-x, []).append(x)
    types = 2 * len(diagonals)
    exponent = 2 * sum(len(row)-1 for row in diagonals.values())
    require(types == 94 and exponent == 1058, 'types == 94 and exponent == 1058')
    conditional = F(2 * types, side**2)
    unconditional = (1 + conditional) / 2
    require(unconditional == F(191, 288) < F(2,3), 'unconditional == F(191, 288) < F(2,3)')
    z, growth = F(3,4), F(15,11)
    require(z + F(2,3)*z**2 / (2*(1-z/3)) == 1, 'z + F(2,3)*z**2 / (2*(1-z/3)) == 1')
    require(growth**2 <= growth + F(1,2), 'growth**2 <= growth + F(1,2)')
    require(growth*z == F(45,44), 'growth*z == F(45,44)')
    require(sum(F(comb(32,j),44**j) for j in range(4)) > 2, 'sum(F(comb(32,j),44**j) for j in range(4)) > 2')
    n = 32*(exponent+1)
    require(n == 33888, 'n == 33888')
    require(11*45**n > 15*2**exponent*44**n, '11*45**n > 15*2**exponent*44**n')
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
        require(triple == (max(ranks)>=3), 'triple == (max(ranks)>=3)')
        if triple:
            continue
        types = tuple((r,y-x) for r,(x,y) in zip(ranks,seq))
        lists = {}
        for tag,(x,y) in zip(types,seq):
            lists.setdefault(tag,[]).append(x)
        require(all(xs == sorted(xs, reverse=True) for xs in lists.values()), 'all(xs == sorted(xs, reverse=True) for xs in lists.values())')
        encoding = types,tuple(tuple(lists[tag]) for tag in sorted(lists))
        require(encoding not in seen, 'encoding not in seen')
        seen.add(encoding)
    print("Encoding checked on", len(grid)**size, "sequences including",len(seen),"without a triple")


def verify_contents():
    for n in range(1,7):
        # Enumerate bounded multiplicity compositions and their exact weights.
        total = sum(F(comb(n-j,j),2**j) for j in range(n//2+1))
        require(total >= F(15,11)**(n-1), 'total >= F(15,11)**(n-1)')
        require((total*factorial(n)).denominator == 1, '(total*factorial(n)).denominator == 1')
    print("Doubleton lower counts checked through n = 6")


if __name__ == "__main__":
    verify_slots()
    verify_constants()
    verify_encoding()
    verify_contents()
