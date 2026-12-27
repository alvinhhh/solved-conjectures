"""Finite cases for induced 3 by s grids in abelian Cayley hosts."""
from itertools import combinations, product
from collections import Counter

def check(moduli, s, d):
    vs = list(product(*(range(m) for m in moduli)))
    n = len(vs)
    def difference(x, y):
        return tuple((a-b)%m for a,b,m in zip(x,y,moduli))
    groups = {frozenset((v,difference(vs[0],v))) for v in vs[1:]}
    singles = [next(iter(g)) for g in groups if len(g)==1]
    pairs = [tuple(sorted(g)) for g in groups if len(g)==2]
    def connections():
        for k in range(len(singles)+1):
            if k>d or (d-k)%2:
                continue
            for a in combinations(singles,k):
                for b in combinations(pairs,(d-k)//2):
                    yield set(a+sum(b,()))
    grid = sorted(product(range(3),range(s)),key=lambda z: abs(z[0]-1)+abs(z[1]-1))
    back = [ [j for j,(r,t) in enumerate(grid[:i]) if abs(r-x)+abs(t-y)==1]
             for i,(x,y) in enumerate(grid)]
    slots = [[grid.index((x,y)) for y in range(s)] for x in range(3)]
    hits = Counter()
    def visit(i, used):
        nonlocal nodes
        nodes += 1
        if i==len(grid):
            if (n,s,d) != (15,3,4):
                raise ArithmeticError((moduli,s,d,labels))
            steps = [{(labels[a]-labels[b])%15 for row in rows
                      for a,b in zip(row,row[1:])}
                     for rows in (slots,list(zip(*slots)))]
            affine = all(len(x)==1 for x in steps)
            hits[tuple(sorted(t[0] for t in S)), affine] += 1
            return
        choices = full ^ used
        for j in range(i):
            mask = neighbors[labels[j]]
            choices &= mask if j in back[i] else ~mask
        while choices:
            bit = choices & -choices
            choices ^= bit
            labels[i] = bit.bit_length()-1
            visit(i+1,used|bit)
    full = (1<<n)-1
    labels = [0]*len(grid)
    nodes = count = 0
    for S in connections():
        count += 1
        neighbors = [sum(1<<j for j,y in enumerate(vs) if difference(y,x) in S) for x in vs]
        visit(1,1)
    expected = {((1, 4, 11, 14), True): 8, ((2, 7, 8, 13), True): 8} if (n, s, d) == (15, 3, 4) else {}
    if dict(hits) != expected:
        raise ArithmeticError((moduli, s, d, hits))
    print(moduli, s, d, count, nodes, sorted(hits.items()))

for moduli in [(12,),(2,6),(13,),(14,),(15,)]:
    n = len(list(product(*(range(m) for m in moduli))))
    for d in range(4,n):
        if n*d%2==0 and d*(18-n)<=24:
            check(moduli,3,d)
for moduli,s in [((19,),4),((23,),5),((27,),6),((3,9),6),((3,3,3),6)]:
    check(moduli,s,6)
