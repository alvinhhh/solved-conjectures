"""Exact checks for Baxter–Shattuck 22(2). Run with plain Python 3."""
from collections import Counter
from itertools import permutations
from math import factorial


def avoids14(p):
    for i in range(len(p)-1):
        a,b=p[i:i+2]
        if b-a<3:
            continue
        for j in range(i+2,len(p)-1):
            if a<p[j]<b and any(p[j]<v<b for v in p[j+1:]):
                return False
    return True


def avoids214(p):
    for i in range(1,len(p)-2):
        a,b=p[i:i+2]
        if b-a<3:
            continue
        for u in p[:i]:
            if a<u<b and any(u<v<b for v in p[i+2:]):
                return False
    return True


def stack(p):
    # Each active block ends at its right-to-left minimum.
    blocks=[]
    size=0
    for i,u in enumerate(p):
        smaller=[x for x in p[i+1:] if x<u]
        if smaller==sorted(smaller,reverse=True):
            size+=1
        if not smaller:
            blocks.append(size)
            size=0
    assert size==0
    return tuple(blocks)


def insert_min(p,i):
    return p[:i]+(0,)+p[i:]


def append_rank(p,x):
    return tuple(v+(v>=x) for v in p)+(x,)


def transitions(a):
    merged=1
    for i,t in enumerate(a):
        for left in range(t,0,-1):
            yield (merged,left)+a[i+1:]
        merged+=t
    yield (merged,)


def direct(n):
    first=Counter()
    second=Counter()
    for p in permutations(range(1,n+1)):
        if avoids14(p):
            a=stack(p)
            children=[q for i in range(n+1) if avoids14(q:=insert_min(p,i))]
            if n<=8:
                assert list(transitions(a))==list(map(stack,children)),p
            assert len(children)==sum(a)+1
            first[len(children)-1]+=1
            if p:
                i=p.index(1)
                assert avoids14(p[:i]+p[i+1:])
        if avoids214(p):
            sites=sum(avoids214(append_rank(p,x)) for x in range(1,n+2))
            second[sites-1]+=1
    assert first==second,(n,first,second)
    return first


def advance(d):
    nxt=Counter()
    for (h,k),v in d.items():
        for r in range(h+1):
            nxt[r,k+1]+=v
        for r in range(k+1):
            nxt[h+1+r,k-r]+=v
    return nxt


def brute_and_stack():
    d=Counter({():1})
    paths=Counter({(0,0):1})
    print("n total method")
    for n in range(1,17):
        nxt=Counter()
        for a,v in d.items():
            for b in transitions(a):
                nxt[b]+=v
        d=nxt
        if n>1:
            paths=advance(paths)
        hist=Counter()
        for a,v in d.items():
            hist[sum(a)]+=v
        walk=Counter()
        for (h,k),v in paths.items():
            walk[h+k+1]+=v
        assert walk==hist
        if n<=9:
            assert direct(n)==hist
        print(n,sum(hist.values()),"stack and walks",
              ("and all %d permutations"%factorial(n)) if n<=9 else "")
        if n==9:
            print("n=9 histogram by sites minus one",sorted(hist.items()))


def check_matrix(N=12):
    # Direct solution of the stack recurrence B=E+z D B Y U.
    # Degree m outputs k<=m, hence only suffix row indices s<=m<=N are used.
    B=[Counter({(0,0):1})]
    for n in range(1,N+1):
        row=Counter()
        for m in range(n):
            for (r,k),v in B[m].items():
                for (s,l),w in B[n-1-m].items():
                    if s<=k:
                        for i in range(r,N+1):
                            row[i,k+1-s+l]+=v*w
        B.append(row)
    # Independent walks for each initial height. Test all entries of
    # Y=sum S^q B U^q=I+z D G U through z^N in rows 0..N.
    sums=[Counter() for _ in range(N+1)]
    for i in range(N+1):
        paths=Counter({(i,0):1})
        for n in range(N+1):
            if n==0:
                sums[0]=Counter({i:1})
            else:
                for (h,k),v in paths.items():
                    sums[n][h+k+1]+=v
                paths=advance(paths)
            diagonal=Counter()
            for (r,k),v in B[n].items():
                if r<=i:
                    diagonal[k+i-r]+=v
            assert diagonal==sums[n],(i,n)
    print("Full rows 0..%d, degrees 0..%d of Y verified"%(N,N))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert direct(0)=={0:1}
    print("Both empty permutations counted once")
    brute_and_stack()
    check_matrix()
