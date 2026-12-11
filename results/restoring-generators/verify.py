"""Independent bounded checks. Exact integer sums of actual atoms."""

if not __debug__:
    raise RuntimeError("Run without -O to enable verification.")


def sums(U,K):
    base=min(U)
    R=1
    for k in range(K+1):
        yield R<<(k*base)
        z=0
        for u in U: z |= R<<(u-base)
        R=z

def upto(F,N):
    # partition [0,N] according to the exact set of lengths
    bins={(): (1<<(N+1))-1}
    for k,r in enumerate(F):
        nxt={}
        for tag,v in bins.items():
            if v&r: nxt[tag+(k,)]=v&r
            if v&~r: nxt[tag]=v&~r
        bins=nxt
    bins.pop((),None)
    return bins

def interval(u,v): return ((1<<(v-u+1))-1)<<u
total=0
for t in range(1,12):
    S=upto(sums(range(22*t,36*t+1),8),180*t)
    # Direct system test, all choices of the t independently optional entries
    for mask in range(1<<t):
        E=[0]+[i+1 for i in range(t) if mask>>i&1]+list(range(t+1,3*t+1))
        F=list(sums(list(range(22*t,24*t+1))+[33*t+i for i in E],8))
        assert F[6]==interval(132*t,216*t)
        T=upto(F,180*t)
        U=interval(0,t)&~list(sums(E,3))[3]
        assert T.get((4,),0)==U<<(99*t)
        assert T.keys()==S.keys()-({(4,)} if not U else set())
        if t==1: print('t=1',E,'witnesses',{p:[n for n in range(181) if T.get(p,0)>>n&1] for p in [(4,)]},'missing',S.keys()-T.keys())
        total+=1
print('loss check t=1..11, cases',total)
# Gain. Check equality through a complete finite window, then the shared tail.
# All lengths below 3d end at (3d-1)*M. Check both full systems over
# [0,3d*M] to allow a displaced witness. All n above that have equal sets.
for d in range(3,66,2):
    w=3*d+4
    a=(w*d+1)//2
    M=a+w*d
    A=[0,1,w-3,w-2,w-1,w]
    bins=[]
    # For length r + id, encode the number n = ra + d(ia + index).
    # The bitset for n uses bit (n - ra) / d, and index i in the tag
    # denotes the original length r + id. The omitted smaller n have no
    # attainable length congruent to r. Coprimality makes r unique.
    whole=[list(sums(C,3*d*M//a)) for C in (A,A+[2])]
    for r in range(d):
        lim=(3*d*M-r*a)//d
        S,T,V=[],[],[]
        for C,F in enumerate([T,V]):
            for m,p in enumerate(whole[C]):
                if m==3*d: assert p==interval(0,m*w)
                if m%d==r:
                    shift=(m//d)*a
                    F.append(p<<shift)
                    if C==0: S.append(interval(shift,shift+m*w))
        B,H,J=[upto(F,lim) for F in [S,T,V]]
        assert B.keys()==H.keys(),(d,r,B.keys()^H.keys())
        if not r:
            assert (2,) not in B and J[(2,)]>>(2*a+3*d)&1
        # all T+ lengths are full from 3d onward too
        bins.append((len(B.keys()-J.keys()),len(J.keys()-B.keys())))
    if d in (3,5,7,65): print('gain d',d,'missing, extra',tuple(map(sum,zip(*bins))))
print('gain check odd d=3..65 passed')
