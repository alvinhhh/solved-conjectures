"""Small independent exact checks for the order formulas and the clique-cycle count."""
from itertools import combinations, permutations, product
from fractions import Fraction as F
from collections import Counter


def require(ok):
    if not ok:
        raise ArithmeticError("Exact check failed")


V = tuple(range(6))
def edges(c):
    return tuple(zip(c,c[1:]+c[:1]))
def cases():
    for j in range(7):
        for A in combinations(V,j):
            if A==min(tuple(sorted((s*i+k)%6 for i in A)) for k in V for s in [-1,1]):
                yield A
def solve(A):
    E={frozenset(e) for e in edges(V)} | {frozenset((a,(a+2)%6)) for a in A}
    def good(c):
        return all(frozenset(e) in E for e in edges(c))
    groups=[[],[],[],[]] # 4 with no edge outside, 4 with, 5, 6
    for j in range(4,7):
        for S in combinations(V,j):
            for p in permutations(S[1:]):
                c=S[:1]+p
                if p[0]<p[-1] and good(c):
                    groups[(frozenset(set(V)-set(c)) in E) if j==4 else j-3].append(c)
    costs=set()
    for p in permutations(V[1:]):
        rank=(0,)+p
        def excess(c):
            return (sum(1 if rank[v]>rank[u] else -1 for u,v in edges(c))**2-len(c)%2)//4
        costs.add(tuple(sum(map(excess,g)) for g in groups))
    minimal=sorted(t for t in costs if not any(s!=t and all(x<=y for x,y in zip(s,t)) for s in costs))
    return list(map(len,groups)),minimal


def moment_table():
    """Form the unnormalized covariance from the permutations themselves."""
    for n, expected in (
        (6, (108, 290, 74, 24, 68, 2, 4)),
        (7, (986, 4110, 1090, 312, 840, 2, 5)),
        (8, (9708, 52608, 14424, 3264, 9336, 2, 6)),
    ):
        vertices = tuple(range(n))
        missing = [(0, 4)] + [(i, i+1) for i in range(4)]
        present = [e for e in combinations(vertices, 2) if e not in missing]
        K = Counter()
        Z = 0
        for p in permutations(vertices):
            if any(p[a] == b or p[b] == a for a,b in missing):
                continue
            Z += 1
            flow = [(i, j) for i, j in enumerate(p) if p[j] != i]
            for e, f in product(flow, repeat=2):
                K[e, f] += 1
                K[e[::-1], f] -= 1
                K[e, f[::-1]] -= 1
                K[e[::-1], f[::-1]] += 1
        L = sum(K[e, e] for e in present)
        cross = [(a,b,c,d,2*K[(a,b),(c,d)]) for (a,b),(c,d) in combinations(present, 2)
                 if K[(a,b),(c,d)]]
        scores = []
        for suffix in permutations(vertices[1:]):
            rank = (0,) + suffix
            scores.append(L + sum(v if (rank[a]<rank[b]) == (rank[c]<rank[d]) else -v
                                  for a,b,c,d,v in cross))
        q = min(scores)
        D = L - 3*q
        costs = []
        for a,b in missing:
            W = -sum(K[(a,v),(b,v)] for v in vertices)
            J = [K[(a,c),(b,d)] + K[(a,d),(b,c)] for c,d in missing
                 if len({a,b,c,d}) == 4]
            costs.append(2*W - sum(max(0, j) for j in J))
        require(len(set(costs)) == 1)
        M = max(j for j in range(len(costs)+1) if sum(sorted(costs)[:j]) <= D)
        def pairs(k):
            u,v = divmod(n, k)
            return k*u*(u-1)//2 + v*u
        lb = min(k for k in range(1,n+1) if pairs(k) <= M)
        row = (Z, L, q, costs[0], D, M, lb)
        require(row == expected)
        print("K_n minus five-cycle, n =", n, row)


def uniform_table():
    templates = {
        (0,1): (50,4,4,4,272),
        (0,2,4): (61,6,6,2,264),
        (0,1,3,4): (116,16,16,8,800),
        V: (265,54,48,32,2784),
    }
    for A, target in templates.items():
        E = {frozenset(e) for e in edges(V)}|{frozenset((a,(a+2)%6)) for a in A}
        Z = 0
        count = Counter()
        for p in permutations(V):
            if any(i!=j and frozenset((i,j)) not in E for i,j in enumerate(p)):
                continue
            Z += 1
            unseen = set(V)
            while unseen:
                i = min(unseen)
                m = 0
                while i in unseen:
                    m += 1
                    unseen.remove(i)
                    i = p[i]
                count[m] += 1
        u,v,w = (count[m] for m in (4,5,6))
        row = (Z,u,v,w,16*(u+v)+36*w)
        require(row == target)
        print("uniform template", A, row)


def verify_words():
    cnt=0
    for m in range(3,10):
        for tail in product(range(3),repeat=m-1):
            word=(0,)+tail
            if any(i==j for i,j in edges(word)): continue
            cnt+=1
            circ=sum(1 if i<j else -1 for i,j in edges(word))
            ts=[sum(v==a and word[i-1]!=word[(i+1)%m] for i,v in enumerate(word)) for a in range(3)]
            require(6*sum(ts)<=m*m+9*(m%2))
            for a in range(3):
                p=[(u-a+1)%3 for u in word]
                coeff=[int(p[i]>p[i-1])-int(p[i]>p[(i+1)%m]) for i in range(m)]
                require(sum(x*x for x in coeff)==ts[a] and sum(coeff)**2==circ**2)
            for rho in (F(0),F(1,7)):
                require((1+rho)*sum(ts)/3-rho*circ**2-m%2 <= (1-rho)*(m*m-9*(m%2))/18)
    print('three-color cycle words, first color fixed:',cnt)
def verify_wheels():
    for m in range(3,11):
        stats=[]
        for w in product([-1,1],repeat=m):
            if abs(sum(w))==m:continue
            eq=sum(i==j for i,j in edges(w))
            vals=[sum(sum((w+w)[i:i+d])**2 for i in range(m)) for d in range(1,m)]+[sum(w)**2]
            lo=[m if d%2 else 2*d*(m%2) for d in range(1,m)]+[m%2]
            hi=[(m-d)*d**2+d*(d-2)**2 for d in range(1,m)]+[(m-2)**2]
            require(all(l<=v<=h for l,v,h in zip(lo,vals,hi)))
            require((lo==vals)==(eq==m%2) and (hi==vals)==(abs(sum(w))==m-2))
            stats.append((lo==vals,hi==vals))
        print('rim, min words, max words:',m,*map(sum,zip(*stats)))
    # Vertex 5 is the hub. Direct enumeration of supported permutations.
    V=tuple(range(6))
    perms=[p for p in permutations(V) if all(i==5 or j==5 or (i-j)%5 in (0,1,4) for i,j in enumerate(p))]
    fixes=[sum(i==j for i,j in enumerate(p)) for p in perms]
    def var(T):
        return F(sum(x*x for x in T),len(T))-F(sum(T),len(T))**2
    scores=Counter()
    for t in permutations(range(1,6)):
        r=t+(0,)
        exc=[sum(r[i]<r[j] for i,j in enumerate(p)) for p in perms]
        scores[len(perms)*(4*var(exc)-var(fixes))]+=1
    require(scores=={74:80,122:30,202:10} and var(fixes)==F(265,162))
    B=O=L=W=J=0
    # Missing pairs {0,2}, {1,3}. Orient 0->1, 2->3.
    for p in perms:
        unseen=set(V)
        while unseen:
            c=[];i=min(unseen)
            while i in unseen:
                c.append(i);unseen.remove(i);i=p[i]
            if len(c)<3:continue
            L+=len(c);B+=len(c)**2;O+=len(c)%2
            W+=sum({c[i-1],c[(i+1)%len(c)]}=={0,2} for i in range(len(c)))
        J+=((p[0]==1)-(p[1]==0))*((p[2]==3)-(p[3]==2))
    require((L,B,O,W,J)==(290,1250,42,22,10))
    print('wheel: Z, fixes by degree, scores, L B O W J numerators:',len(perms),sorted(Counter(fixes).items()),scores,L,B,O,W,J)

def verify_cliques():
    n=5; V=tuple(range(n)); pairs=list(combinations(V,2))
    records=[]
    for p in permutations(V):
        need=0;cycles=[];unseen=set(V)
        while unseen:
            c=[];i=min(unseen)
            while i in unseen:
                c.append(i);unseen.remove(i);i=p[i]
            if len(c)>1:
                for e in edges(c):need|=1<<pairs.index(tuple(sorted(e)))
            if len(c)>2:
                mask=sum(1<<pairs.index(e) for e in combinations(sorted(c),2))
                wedges=[1<<pairs.index(tuple(sorted((c[i-1],c[(i+1)%len(c)])))) for i in range(len(c))]
                cycles.append((len(c),mask,wedges))
        if cycles:records.append((need,cycles))
    for g in range(1<<len(pairs)):
        W=Counter();T=Counter();N=Counter()
        for need,cycles in records:
            if need & ~g: continue
            for m,mask,wedges in cycles:
                if mask & ~g:
                    W[m]+=sum(bool(e&~g) for e in wedges);N[m]+=1
                else:T[m]+=m
        for m in range(3,n+1):
            require(2*N[m]<=(m-3)*W[m])
            require(T[m+1]-T[m]<=max(0,n-m-1)*W[m+2])
    print('clique drift and nonclique open wedges: all 1024 labelled graphs on five vertices')
if __name__=='__main__':
    moment_table()
    uniform_table()
    verify_words()
    verify_wheels()
    verify_cliques()
    V=tuple(range(6))
    for A in cases():
        E={frozenset(e) for e in edges(V)}|{frozenset((a,(a+2)%6)) for a in A}
        Z=0
        for p in permutations(V):
            if all(i==j or frozenset((i,j)) in E for i,j in enumerate(p)):Z+=1
        counts,front=solve(A)
        a,b,c,d=counts
        f=sum(i in A and i+3 in A for i in range(3))
        h=2**max(0,f-1)
        require(any(v==(0,0,0,0) or v==(0,0,0,h) for v in front))
        if 9*d<22*h and (0,0,0,0) not in front:
            if A==(0,2,4):
                require((a,b,c,d)==(3,0,3,1) and (1,0,0,0) in front)
            else:
                require(9*d==18*h and any(i<=a and j<=b and k==l==0 for i,j,k,l in front))
        print(''.join(map(str,A)) or '-', 'Z', Z, 'counts', counts, 'front',front)
    a,b=2,1
    for _ in range(60):a,b=b,a+b
    p=F(2,a+2)
    estimate=2*(12+3600*p-65**4*60*p)/(3+60*p)-3
    require(F(49995,10000)<estimate<5)
    print('uniform K5 plus C60, exact unrounded lower bound',estimate)
