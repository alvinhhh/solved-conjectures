"""Standalone standard-library checker for the order-13 and order-17 cases.

Run with python3 -IB four_check.py, or python3 -IBO four_check.py.
Every proof check remains active when Python optimization is enabled.
Adjacency masks use bit j for vertex j, numbered from zero.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product


class CheckFailure(RuntimeError):
    """A required property or enumeration total did not hold."""


def require(condition, detail):
    if not condition:
        raise CheckFailure(detail)


TOTALS = Counter()


def bits(m):
    while m:
        yield (m & -m).bit_length()-1
        m &= m-1

def graph(n, edges):
    g = [0]*n
    for a,b in edges:
        g[a] |= 1<<b
        g[b] |= 1<<a
    return g

def edges(g):
    return [(i,j) for i,r in enumerate(g) for j in bits(r) if i<j]

def pairs(n):
    return combinations(range(n),2)

def masks(n,k):
    return [sum(1<<i for i in s) for s in combinations(range(n),k)]

def jcases():
    for missing in range(4):
        seen = set()
        # Use explicit permutations to compute the orbit of the omitted edges.
        for omitted in combinations(product(range(4),range(4)),missing):
            if omitted in seen:
                continue
            for p in permutations(range(4)):
                for q in permutations(range(4)):
                    seen.add(tuple(sorted((p[i],q[j]) for i,j in omitted)))
                    seen.add(tuple(sorted((q[j],p[i]) for i,j in omitted)))
            yield graph(8,[(i,j+4) for i,j in product(range(4),range(4))
                          if (i,j) not in omitted])
    # Fix the middle vertex of P3 at 6 with neighbors 0,2 in C5.
    # The ends 5,7 have independent pairs disjoint from 0,2.
    for k in (3,4):
        yield graph(8, [(i,(i+1)%5) for i in range(5)]
                    + [(5,6),(6,7),(6,0),(6,2),(5,1),(5,3),(7,1),(7,k)])

def qcases():
    for b in range(1,5):
        for m in range(b-1,min(4,b+2)+1):
            seen=set()
            for Q in combinations(pairs(4),m):
                if Q in seen:
                    continue
                for p in permutations(range(4)):
                    if set(p[:b])==set(range(b)):
                        seen.add(tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in Q)))
                a=graph(4,Q)
                if any(not a[i]>>j&1 and (a[i]&a[j]).bit_count()>(i<b)+(j<b)
                       for i,j in pairs(4)):
                    continue
                yield b,m,a

def ok_pair_bounds(g):
    d=[r.bit_count() for r in g]
    if min(d)<4 or max(d)>5:
        return False
    return all((g[i]>>j)&1 or (g[i]&g[j]).bit_count()<=d[i]+d[j]-7
               for i,j in pairs(len(g)))

def valid(g):
    n=len(g)
    full=(1<<n)-1
    def has_pair(vs):
        return any(vs & ~((1<<i)|g[i]) for i in bits(vs))
    for i,j in pairs(n):
        out=full & ~(g[i]|g[j]|(1<<i)|(1<<j))
        # Independent pairs cannot be extended by two; adjacent
        # pairs must allow such an extension after deleting their edge.
        if has_pair(out) != bool((g[i]>>j)&1):
            return False
        if g[i]>>j&1:
            # Each common triangle forces all five degrees to be five.
            common=g[i]&g[j]
            if any(g[a]>>b&1 and g[a]&g[b]&common
                   for a,b in combinations(bits(common),2)):
                return False  # K5
        elif (g[i]&g[j]).bit_count()>=3:
            c=g[i]&g[j]
            if all((g[x]&c).bit_count()==2 for x in bits(c)):
                if any(g[x].bit_count()!=5 for x in bits(c)):
                    return False
    return True

def attachments(J,b,m,a,cnt):
    ej=sum(x.bit_count() for x in J)//2
    z=ej-15-b+m
    if z<0 or z>3:
        return
    H=[255 ^ ((1<<i)|J[i]) for i in range(8)]
    cap=[5-r.bit_count() for r in H]
    if min(cap)<0:
        return
    # Rows are neighborhoods of the four neighbors of v inside H.
    # The edge to v is critical, so the missed set contains a J-edge.
    miss_pair=[any(J[i]&~M for i in bits(255^M)) for M in range(256)]
    rows=[[M for M in masks(8,3+int(i<b)-a[i].bit_count())
           if miss_pair[M] and all(cap[j] for j in bits(M))]
          for i in range(4)]
    if any(not row for row in rows):
        return
    # Try nonadjacent rows first.  Directly enumerate their compatible masks.
    order=min(permutations(range(4)),key=lambda p:(
        int(a[p[0]]>>p[1]&1),len(rows[p[0]])*len(rows[p[1]]),
        len(rows[p[0]]),len(rows[p[2]])))
    R=[0]*4
    minneeded=sum(1<<i for i,u in enumerate(cap) if u==2)
    forbidden=sum(1<<i for i,u in enumerate(cap) if u==0)
    def extend(k,once,twice):
        i=order[k]
        for r in rows[i]:
            if r&twice:
                continue
            if k==3 and minneeded&~(once|r):
                continue
            for j in order[:k]:
                if not (a[i]>>j&1):
                    if miss_pair[r|R[j]] or (r&R[j]).bit_count()+(a[i]&a[j]).bit_count()>(i<b)+(j<b):
                        break
                elif a[i]^(1<<j)==a[j]^(1<<i) and (i<b)==(j<b) and r<R[j]:
                    break
            else:
                R[i]=r
                if k<3:
                    yield from extend(k+1,once|r,twice|(once&r))
                else:
                    # Count all 3,705 complete assignments at this point, including
                    # 319 candidates whose column degrees exceed five. The degree
                    # guard in ok_pair_bounds rejects them below; the completion
                    # counter deliberately precedes that downstream rejection.
                    cnt['row completions']+=1
                    g=H+[R[i]|(a[i]<<8)|(1<<12) for i in range(4)]+[15<<8]
                    for j in range(4):
                        for x in bits(R[j]):
                            g[x]|=1<<(8+j)
                    if any(r.bit_count()>5 for r in g):
                        TOTALS['order13 over-capacity completions']+=1
                    if ok_pair_bounds(g) and valid(g):
                        cnt['critical']+=1
                        yield g
    yield from extend(0,forbidden,forbidden)

def iso(g,h):
    n=len(g)
    def inv(g):
        return [(g[i].bit_count(),tuple(sorted((g[i]&g[j]).bit_count() for j in bits(g[i])))) for i in range(n)]
    a=inv(g)
    b=inv(h)
    if sorted(a)!=sorted(b):
        return False
    q=sorted(range(n),key=lambda i:a.count(a[i]))
    F={}
    def rec(k):
        if k==n:
            return True
        i=q[k]
        for j in range(n):
            if a[i]==b[j] and j not in F.values() and all(
                    (g[i]>>x&1)==(h[j]>>y&1) for x,y in F.items()):
                F[i]=j
                if rec(k+1):
                    return True
                del F[i]
        return False
    return rec(0)

def matchings(g):
    n=len(g)
    todo=edges(g)
    used=[0]*n
    def color():
        if not todo:
            return True
        x,y=min(todo,key=lambda e:(7&~(used[e[0]]|used[e[1]])).bit_count())
        todo.remove((x,y))
        for k in bits(7&~(used[x]|used[y])):
            used[x]|=1<<k
            used[y]|=1<<k
            if color():
                return True
            used[x]^=1<<k
            used[y]^=1<<k
        todo.append((x,y))
        return False
    return color()

def factor(g,cnt):
    n=len(g)
    maxpaths=n+3*(n//2)-len(edges(g))
    low=sum(1<<i for i,r in enumerate(g) if r.bit_count()==4)
    blocks=[[] for _ in g]
    def paths(seq,V):
        first,tail=seq[0],seq[-1]
        k=len(seq)
        if k>=2 and first<tail:
            E=list(zip(seq,seq[1:]))
            if low>>first&1 and low>>tail&1:
                blocks[min(seq)].append((V,E,1))
            if k==4 and first==min(seq) and seq[1]<tail and g[first]>>tail&1:
                blocks[first].append((V,E+[(tail,first)],0))
        if k<4:
            for j in bits(g[tail]&~V):
                paths(seq+[j],V|(1<<j))
    for i in range(n):
        paths([i],1<<i)
    def rec(vs,E,p):
        if vs==0:
            h=g.copy()
            for x,y in E:
                h[x]^=1<<y
                h[y]^=1<<x
            cnt['factors']+=1
            if matchings(h):
                return E,h
        elif vs.bit_count()!=1:
            for V,F,r in blocks[next(bits(vs))]:
                if V&vs==V and p+r<=maxpaths:
                    ans=rec(vs^V,E+F,p+r)
                    if ans:
                        return ans
    return rec((1<<n)-1,[],0)

def clique_structure(g):
    # A four-clique is an edge together with two adjacent common neighbors.
    cliques=set()
    for x,y in edges(g):
        for a,b in combinations(bits(g[x]&g[y]),2):
            if g[a]>>b&1:
                cliques.add((1<<x)|(1<<y)|(1<<a)|(1<<b))
    if any(A&B for A,B in combinations(cliques,2)):
        return "overlap"
    if any(all(g[x].bit_count()==4 for x in bits(A)) for A in cliques):
        return "all low"
    return "other"

def direct_critical(g,t):
    """Cross-check survivors by enumerating every (t+1)-set."""
    seen=set()
    for U in combinations(range(len(g)),t+1):
        V=sum(1<<i for i in U)
        induced=sum((g[i]&V).bit_count() for i in U)
        require(induced, ('independent set',U))
        if induced==2:
            seen.add(tuple(i for i in U if g[i]&V))
    require(seen==set(edges(g)), 'not every edge has a criticality witness')

def classify():
    cnt=Counter()
    reps=[]
    for J in jcases():
        cnt['J']+=1
        for b,m,a in qcases():
            for g in attachments(J,b,m,a,cnt):
                if not any(iso(g,h) for h in reps):
                    reps.append(g)
                    direct_critical(g,3)
                    print('new representative',g)
                    require(factor(g,cnt) is None, 'a surviving obstruction needs examination')
    print('representatives',len(reps),cnt,Counter(map(clique_structure,reps)))
    require(len(reps)==4 and cnt==Counter(J=10,critical=234,factors=200,**{'row completions':3705}), ('order-13 totals', len(reps), cnt))
    return reps


def invariant(g):
    return tuple(sorted((g[i].bit_count(),tuple(sorted((g[j].bit_count(),(g[i]&g[j]).bit_count())
           for j in bits(g[i])))) for i in range(len(g))))

class Unique:
    def __init__(self):
        self.d={}
    def new(self,g):
        r=self.d.setdefault(invariant(g),[])
        if any(iso(g,h) for h in r):
            return False
        r.append(g)
        return True
    def graphs(self):
        return [g for r in self.d.values() for g in r]

@lru_cache(None)
def trianglefree(n):
    if n==0:
        return [[]]
    out=Unique()
    for g in trianglefree(n-1):
        for M in range(1<<(n-1)):
            z=M.bit_count()
            if z>4 or any(g[i].bit_count()+(M>>i&1)<z or (M>>i&1 and
                       (g[i]&M or g[i].bit_count()==4)) for i in range(n-1)):
                continue
            h=[r|((M>>i&1)<<(n-1)) for i,r in enumerate(g)]+[M]
            out.new(h)
    return out.graphs()

def comp(g):
    return [((1<<len(g))-1)^r^(1<<i) for i,r in enumerate(g)]

@lru_cache(None)
def configs(d):
    cand=[]
    seen=set()
    for ds in product(range(d,6),repeat=d):
        if tuple(sorted(ds))!=ds or sum(x-4 for x in ds)>2 and d==4:
            continue
        for m in range(d*(d-1)//2):  # a full neighborhood makes an isolated clique or K5
            for E in combinations(pairs(d),m):
                if (ds,E) in seen:
                    continue
                a=graph(d,E)
                if any(a[i].bit_count()==d-1 and ds[i]>d for i in range(d)):
                    continue
                if any(not(a[i]>>j&1) and (a[i]&a[j]).bit_count()>ds[i]+ds[j]-7
                       for i,j in pairs(d)):
                    continue
                for p in permutations(range(d)):
                    if all(ds[i]==ds[p[i]] for i in range(d)):
                        seen.add((ds,tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in E))))
                orders=[p for p in permutations(range(d)) if not a[p[0]]>>p[1]&1]
                lengths=[ds[i]-1-a[i].bit_count() for i in range(d)]
                order=min(orders,key=lambda p:(sum(lengths[i] for i in p[:2]),
                   (a[p[2]]&((1<<p[0])|(1<<p[1]))).bit_count(),lengths[p[2]]))
                cand.append((ds,a,lengths,order,sum(ds)-m))
    return cand

def critical12(g):
    # alpha=3 and every edge is critical
    for i,j in pairs(12):
        O=4095 & ~(g[i]|g[j]|(1<<i)|(1<<j))
        if any(O & ~((1<<x)|g[x]) for x in bits(O))!=bool((g[i]>>j)&1):
            return False
        if g[i]>>j&1:
            C=g[i]&g[j]
            if C.bit_count()>=3 and any(g[x]>>y&1 and g[x]&g[y]&C
                    for x,y in combinations(bits(C),2)):
                return False
    return True

def connected_cores(J,d,cnt):
    n=len(J)
    T=comp(J)
    et=sum(x.bit_count() for x in T)//2
    full=(1<<n)-1
    demand=[max(0,d-x.bit_count()) for x in T]
    cap=[5-x.bit_count() for x in T]
    if min(cap)<0:
        return
    valid=[any(J[i]&~M for i in bits(full^M)) for M in range(full+1)]
    rows=[[M for M in masks(n,k) if valid[M] and all(cap[i] for i in bits(M))]
           for k in range(5)]
    req1=sum(1<<i for i,c in enumerate(demand) if c>=1)
    req2=sum(1<<i for i,c in enumerate(demand) if c>=2)
    ban2=sum(1<<i for i,c in enumerate(cap) if c<2)
    ban3=sum(1<<i for i,c in enumerate(cap) if c<3)
    for ds,a,lengths,order,add in configs(d):
        if not 6*d<=et+add<=25 or sum(lengths)<sum(demand):
            continue
        R=[0]*d
        def extend(k,once,twice,thrice):
            i=order[k]
            required=(req2 & ~once) if k==d-2 else ((req1&~once)|(req2&~twice) if k==d-1 else 0)
            if required.bit_count()>lengths[i]:
                return
            for r in rows[lengths[i]]:
                if r&thrice or r&twice&ban3 or r&once&ban2 or required&~r:
                    continue
                for j in order[:k]:
                    if not (a[i]>>j&1):
                        if valid[r|R[j]] or (r&R[j]).bit_count()+(a[i]&a[j]).bit_count()>ds[i]+ds[j]-7:
                            break
                    elif (a[i]^(1<<j))==(a[j]^(1<<i)) and ds[i]==ds[j] and r<R[j]:
                        break
                else:
                    R[i]=r
                    if k+1<d:
                        yield from extend(k+1,once|r,twice|(once&r),thrice|(twice&r))
                    else:
                        cnt['complete']+=1
                        g=T+[R[l]|(a[l]<<n)|(1<<11) for l in range(d)]+[((1<<d)-1)<<n]
                        for j in range(d):
                            for x in bits(R[j]):
                                g[x]|=1<<(n+j)
                        if critical12(g):
                            cnt['critical']+=1
                            yield g
        yield from extend(0,0,0,0)

def cores():
    cnt=Counter()
    out=Unique()
    # One K4 and any critical tight graph of order eight.
    for J in trianglefree(8):
        if min(r.bit_count() for r in J)<2:
            continue
        if any(not (J[i]>>j&1) and not (J[i]&J[j]) for i,j in pairs(8)):
            continue
        g=comp(J)+[(15^(1<<i))<<8 for i in range(4)]
        if len(edges(g))<=25:
            require(critical12(g), ('disconnected core is not critical', g))
            out.new(g)
    print('disconnected',len(out.graphs()),flush=True)
    for d in (3,4):
        for J in trianglefree(11-d):
            for g in connected_cores(J,d,cnt):
                out.new(g)
        print('minimum degree',d,'total',len(out.graphs()),cnt,flush=True)
    return out.graphs()


def sig(g):
    return tuple((g[i].bit_count(),tuple(sorted((g[j].bit_count(),(g[i]&g[j]).bit_count())
           for j in bits(g[i])))) for i in range(len(g)))

def equivalent(g,h,a,b):
    n=len(g)
    key=sorted(range(n),key=lambda i:a.count(a[i]))
    opts=[[j for j in range(n) if a[i]==b[j]] for i in key]
    F={}
    def rec(k):
        if k==n:
            return True
        i=key[k]
        for j in opts[k]:
            if j not in F.values() and all((g[i]>>x&1)==(h[j]>>y&1) for x,y in F.items()):
                F[i]=j
                if rec(k+1):
                    return True
                del F[i]
        return False
    return rec(0)

class Reps:
    def __init__(self):
        self.d={}
    def new(self,g):
        a=sig(g)
        key=tuple(sorted(a))
        r=self.d.setdefault(key,[])
        for h,b in r:
            if equivalent(g,h,a,b):
                return False
        r.append((g,a))
        return True
    def __iter__(self):
        return (h for z in self.d.values() for h,_ in z)

def supersets(cs):
    sizes={e:Reps() for e in range(18,26)}
    for g in cs:
        sizes[len(edges(g))].new(g)
    for e in range(18,26):
        print('level',e,sum(1 for _ in sizes[e]),flush=True)
        for g in sizes[e]:
            yield e,g
            if e==25:
                continue
            # Only one endpoint from each true-twin class is necessary.
            V=[i for i,x in enumerate(g) if x.bit_count()<5 and all(
                x|(1<<i)!=g[j]|(1<<j) for j in range(i))]
            for i,j in combinations(V,2):
                if g[i]>>j&1:
                    continue
                C=g[i]&g[j]
                if C.bit_count()>=3 and any(g[x]>>y&1 and g[x]&g[y]&C
                          for x,y in combinations(bits(C),2)):
                    continue
                h=g.copy()
                h[i]|=1<<j
                h[j]|=1<<i
                sizes[e+1].new(h)


# Family of subsets of 12 vertices. Bit r refers to the subset with mask r.
ALL=(1<<4096)-1
SEL=[sum(1<<r for r in range(4096) if r>>i&1) for i in range(12)]
LEN=[sum(1<<r for r in masks(12,k)) for k in range(13)]
@lru_cache(None)
def avoid(V):
    if V==0:
        return ALL
    return avoid(V&(V-1)) & ~SEL[(V&-V).bit_length()-1]

@lru_cache(None)
def few(V,k):
    if k>=V.bit_count():
        return ALL
    if k==0:
        return avoid(V)
    i=(V&-V).bit_length()-1
    W=V&(V-1)
    return (few(W,k)&~SEL[i])|few(W,k-1)

def expand(m,V):
    """For an upward closed family m return all r such that r | V is in m."""
    while V:
        w=V&-V
        m|=(m&SEL[w.bit_length()-1])>>w
        V^=w
    return m

def idxbits(m):
    while m:
        i=m&-m
        yield i.bit_length()-1
        m^=i

@lru_cache(None)
def profiles(e):
    out=[]
    for b in range(1,5):
        for m in range(min(4,b+2)+1):
            if not (2*(e-18+b-m)>=b and e+16+b-m<=39):
                continue
            seen=set()
            for Q in combinations(pairs(4),m):
                if Q in seen:
                    continue
                for p in permutations(range(4)):
                    if set(p[:b])==set(range(b)):
                        seen.add(tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in Q)))
                a=graph(4,Q)
                if any(a[i]==(15^(1<<i)) and i<b for i in range(4)):
                    continue # this vertex would strictly dominate v
                if any(all(a[x]>>y&1 for x,y in combinations(A,2)) for A in combinations(range(b,4),3)):
                    continue # four-clique of degree-four vertices together with v
                L=[3+(i<b)-a[i].bit_count() for i in range(4)]
                ub=[[int(i<b)+int(j<b)-(a[i]&a[j]).bit_count() for j in range(4)] for i in range(4)]
                nn=[(i,j) for i,j in pairs(4) if not a[i]>>j&1]
                if any(ub[i][j]<0 or L[i]+L[j]<4 for i,j in nn):
                    continue
                if any(sum(L[i] for i in A)<8 for A in combinations(range(4),3)
                       if all(not a[x]>>y&1 for x,y in combinations(A,2))):
                    continue
                lone=[x.bit_count()==2 for x in a]
                order=min(permutations(range(4)),key=lambda p:(
                    (a[p[0]]>>p[1])&1,L[p[0]]+L[p[1]],L[p[0]],
                    (a[p[2]]&((1<<p[0])|(1<<p[1]))).bit_count(),L[p[2]]))
                out.append((b,m,a,L,ub,lone,order))
    return out

def check17(g,s):
    # Count common vertices, check the boundary choice, verify all critical
    # edges.  Independence at most four is already enforced by the rows.
    d=[x.bit_count() for x in g]
    require(min(d)>=4 and max(d)<=5, ('order-17 degree bounds', d))
    hi=sum(1<<i for i,k in enumerate(d) if k==5)
    for i in range(16):
        if d[i]==4:
            b=(g[i]&hi).bit_count()
            if b and sum((g[i]&g[j]).bit_count() for j in bits(g[i]))<2*(s+b):
                return False
        for j in range(i+1,17):
            c=g[i]&g[j]
            if not g[i]>>j&1:
                if c.bit_count()>d[i]+d[j]-7:
                    return False
                if c.bit_count()==3 and c&~hi and all((g[k]&c).bit_count()==2 for k in bits(c)):
                    return False
            elif c.bit_count()>=2:
                if ((g[i]|1<<i)&~(g[j]|1<<j))==0 and d[i]<d[j]:
                    return False
                if ((g[j]|1<<j)&~(g[i]|1<<i))==0 and d[j]<d[i]:
                    return False
                for x in bits(c):
                    if not hi&((1<<i)|(1<<j)|(1<<x)) and g[x]&c&~hi:
                        return False
                    if any(g[y]&g[x]&c for y in bits(g[x]&c)):
                        return False
    for i,j in edges(g):
        O=131071 & ~(g[i]|g[j]|(1<<i)|(1<<j))
        while O:
            bit=O&-O
            O^=bit
            U=O&~g[bit.bit_length()-1]
            if any(U&~(g[y]|1<<y) for y in bits(U)):
                break
        else:
            return False
    return True

def extensions(H,e,cnt):
    full=4095
    # T2 and T3 are the rows missing at least one independent pair or triple.
    T2=T3=0
    for i in range(12):
        for j in bits((full&~H[i])&~((2<<i)-1)):
            p=(1<<i)|(1<<j)
            T2|=avoid(p)
            for k in bits(full&~(H[i]|H[j])&~((2<<j)-1)):
                T3|=avoid(p|(1<<k))
    # Their complements are the rows hitting every such set.
    B3=ALL^T3
    B2=ALL^T2
    cap1=sum(1<<i for i,r in enumerate(H) if r.bit_count()==4)
    req=sum(1<<i for i,r in enumerate(H) if r.bit_count()==3)
    cap0=full^cap1^req
    base=T3&avoid(cap0)
    # H vertices with identical closed neighborhoods may be sorted by
    # their column entries in the order rows are selected.
    twins=[((1<<i)|(1<<j), SEL[i]|(ALL^SEL[j])) for i,j in pairs(12)
           if H[i]|(1<<i)==H[j]|(1<<j)]
    comp3={}
    def mates(R):
        if R not in comp3:
            comp3[R]=expand(B3,R)
        return comp3[R]
    R=[0]*4
    for b,m,a,L,ub,lone,order in profiles(e):
        vars=[base&LEN[z] for z in L]
        if not all(vars):
            continue
        def rec(k,once,twice,V,same):
            i=order[k]
            Z=V[i]
            for _,w in same:
                Z &= w
            if k==3:
                Z&=avoid(4095^(req&~once)) if (req&~once).bit_count()==L[i] else ALL
                for u in bits(req&~once):
                    Z&=SEL[u]
            for r in idxbits(Z):
                used=once|r
                if (req&~used).bit_count()>sum(L[j] for j in order[k+1:]):
                    continue
                R[i]=r
                if k==3:
                    if not m and used!=4095:
                        continue
                    cnt['completed']+=1
                    g=H+[R[j]|(a[j]<<12)|(1<<16) for j in range(4)]+[15<<12]
                    for j in range(4):
                        for u in bits(R[j]):
                            g[u]|=1<<(12+j)
                    if check17(g,m-b):
                        cnt['critical']+=1
                        yield g
                    continue
                W=V.copy()
                new2=twice|(once&r)
                ban=avoid(new2|(cap1&r))
                for j in order[k+1:]:
                    w=W[j]&ban
                    if not a[i]>>j&1:
                        w &= mates(r)
                        if w:
                            w &= few(r,0 if lone[i] or lone[j] else ub[i][j])
                        if w:
                            for h in order[:k]:
                                if not (a[h]&((1<<i)|(1<<j))):
                                    w &= expand(B2,R[h]|r)
                    elif a[i]^(1<<j)==a[j]^(1<<i) and (i<b)==(j<b) and not twins:
                        w &= - (1<<r)
                    if not w:
                        break
                    W[j]=w
                else:
                    yield from rec(k+1,used,new2,W,[(p,w) for p,w in same if (p&r) in (0,p)])
        yield from rec(0,0,0,vars,twins)

def run17(cases):
    reps=Reps()
    cnt=Counter()
    levels=Counter()
    for e,H in cases:
        levels[e]+=1
        for g in extensions(H,e,cnt):
            if reps.new(g):
                cnt['graphs']+=1
                direct_critical(g,4)
                require(factor(g,cnt) is None, ('possible obstruction',g))
    print('orders by edge count',levels)
    print('attachment counts',cnt,Counter(map(clique_structure,reps)))
    require(levels==dict(enumerate((1,1,4,14,53,172,552,1523),18)), ('order-17 levels', levels))
    require(cnt==Counter(completed=21447,critical=149,graphs=30,factors=583), ('order-17 totals', cnt))
    return list(reps)


def main():
    print('order 13: starting', flush=True)
    small=classify()
    require(TOTALS['order13 over-capacity completions']==319,
            ('order-13 over-capacity completions', TOTALS))
    print('order 13: 3705 completions, 319 over capacity, 234 critical, '
          '4 representatives, 200 factors', flush=True)
    print('order 17: generating cores', flush=True)
    cs=cores()
    require(len(cs)==69, ('core count', len(cs)))
    print('core edge/degree counts',
          Counter((len(edges(g)),min(x.bit_count() for x in g)) for g in cs),
          flush=True)
    large=run17(supersets(cs))
    print('verified totals: order13 representatives', len(small),
          'cores', len(cs), 'order17 representatives', len(large), flush=True)
    print('order 17: 2320 antineighborhoods, 21447 completions, '
          '149 critical, 30 representatives, 583 factors', flush=True)
    print('PASS: all finite checks completed', flush=True)


if __name__=='__main__':
    main()
