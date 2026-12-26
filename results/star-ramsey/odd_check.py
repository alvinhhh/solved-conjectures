"""Finite step for k=4, and arithmetic checks for the general formulas.

Run with Python 3, using no third-party packages.
"""
from itertools import combinations
from math import isqrt

def three_matchings(edges):
    # Branch over every possible color of the next remaining edge.
    masks=[7]*9
    def rec(remaining):
        if not remaining:
            return True
        a,b=min(remaining,key=lambda e:(masks[e[0]]&masks[e[1]]).bit_count())
        for bit in (1,2,4):
            if masks[a]&masks[b]&bit:
                masks[a]^=bit
                masks[b]^=bit
                ok=rec(remaining-{(a,b)})
                masks[a]^=bit
                masks[b]^=bit
                if ok:
                    return True
        return False
    return rec(set(edges))

def finite_step():
    V=range(9)
    pairs=set(combinations(V,2))
    cycle={(0,1),(1,2),(2,3),(3,4),(0,4)}
    bip={(5,7),(5,8),(6,7),(6,8)}
    shape={(0,1),(1,2),(2,3),(0,3),(4,5),(5,6),(7,8)}
    # Every outside vertex has two nonconsecutive neighbors in the five-cycle.
    possible=set(combinations(range(5),2))-cycle
    from itertools import product, permutations
    count=cases=0
    for ns in product(possible,repeat=4):
        if any(set(ns[i])&set(ns[j]) for i in (0,1) for j in (2,3)):continue
        T=cycle|bip|{(v,i+5) for i,A in enumerate(ns) for v in A}
        if any(not 3<=sum(v in e for e in T)<=4 for v in V):continue
        count+=1
        L=pairs-T
        # All candidates are isomorphic to a K5 minus an edge with
        # its two tips joined to complementary halves of a K4.
        model=(set(combinations(range(5),2))-{(0,1)})|set(combinations(range(5,9),2))|{(0,5),(0,6),(1,7),(1,8)}
        hi=[v for v in V if sum(v in e for e in L)==5]
        if not (len(hi)==2):
            raise ArithmeticError("Failed test on line 47")
        def nbrs(v):return {a+b-v for a,b in L if a==v or b==v}
        A,B=map(nbrs,hi)
        order=hi+sorted(A&B)+sorted(A-B)+sorted(B-A)
        if not (sorted(order)==list(V)):
            raise ArithmeticError("Failed test on line 51")
        if not ({tuple(sorted((order[i],order[j]))) for i,j in model}==L):
            raise ArithmeticError("Failed test on line 52")
    if not (count>0):
        raise ArithmeticError("Failed test on line 53")
    # Symmetries of C4, P3 and K2 are avoided by a canonical choice
    # of initial vertex and orientation. Test all embeddings in the model.
    for p in permutations(V):
        if p[0]!=min(p[:4]) or p[1]>p[3] or p[4]>p[6] or p[7]>p[8]:continue
        F={tuple(sorted((p[i],p[j]))) for i,j in shape}
        if F<=model:
            cases+=1
            if not (not three_matchings(model-F)):
                raise ArithmeticError("Failed test on line 61")
    if not (cases>0):
        raise ArithmeticError("Failed test on line 62")
    print('Admissible complements:',count,'distinct embeddings in the model:',cases)

def arithmetic():
    tested=0
    for k in range(2,102,2):
        for h in range(1,k,2):
            r=(k+1-h)//2
            u=k//r
            B=max([0]+[W for z in range(4,k,2)
                   for W in range(z,min(z*(z-2),2*(h-1))+1,2)
                   if W-2*(1+W//z)+1<=h-2])
            if u==2:
                a=h-1
                x=2*(isqrt(a)//2)
                if not (B==max(x*(x+2), a+2*(a//(x+2)))):
                    raise ArithmeticError("Failed test on line 77")
            for q in (1,2,3,4,k//2,k-1,k,k+1,2*k,3*k):
                n=k*q+1
                P=n-r-(n-k+u-1)//u
                D=k*(k-1)//2
                other=(n-1)//2+max(0,B//2,(h-1)//2)
                if u==2:
                    if not (B<k-2 or k==2):
                        raise ArithmeticError("Failed test on line 84")
                    if not (B>=h+1 or h==1):
                        raise ArithmeticError("Failed test on line 85")
                    if not (max(P,other)<=(n-1+B)//2):
                        raise ArithmeticError("Failed test on line 86")
                else:
                    if not ((n-1)//2+h-1<=max(D,P if r>=2 else n-1)):
                        raise ArithmeticError("Failed test on line 88")
                tested+=1
    print('Arithmetic cases:',tested)

if __name__=='__main__':
    finite_step()
    arithmetic()
