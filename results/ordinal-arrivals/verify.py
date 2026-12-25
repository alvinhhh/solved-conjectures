"""Small direct checks for OP-4470. No LP or external packages."""
from functools import lru_cache
from itertools import combinations, permutations, product
from math import isqrt

def update(n,t,blocks,old,positions):
    h=len(positions)
    L=1+isqrt(t-1)
    flat=[a for block in blocks for a in block]
    if not (len(flat)==len(old)==(t-1)*h):
        raise AssertionError('len(flat)==len(old)==(t-1)*h')
    prev=len(blocks)
    blocks=[list(b) for b in blocks] or [[]]
    for j,rank in enumerate(positions):
        label=len(old)+j
        flat.insert(rank,label)
        b=0
        while rank>len(blocks[b]):
            rank-=len(blocks[b])
            b+=1
        blocks[b].insert(rank,label)
        if len(blocks[b])==2*L+1:
            blocks[b:b+1]=[blocks[b][:L],blocks[b][L:]]
    if not (flat==[v for a in blocks for v in a]):
        raise AssertionError('flat==[v for a in blocks for v in a]')
    if not (all(1<=len(a)<=2*L for a in blocks)):
        raise AssertionError('all(1<=len(a)<=2*L for a in blocks)')
    if not (len(blocks)**2<=16*h*h*t):
        raise AssertionError('len(blocks)**2<=16*h*h*t')
    labels={v:(i,j%n) for i,a in enumerate(blocks) for j,v in enumerate(a)}
    new={}
    for start in range(0,len(flat),n):
        group=flat[start:start+n]
        crossing=len(set(labels[v][0] for v in group))>1
        for j,v in enumerate(group):
            new[v]=j if crossing else labels[v][1]
        if not (len(set(new[v] for v in group))==len(group)):
            raise AssertionError('len(set(new[v] for v in group))==len(group)')
    cost=sum(new[v]!=old[v] for v in old)
    if not (cost<=2*h*L+n*(prev+len(blocks))):
        raise AssertionError('cost<=2*h*L+n*(prev+len(blocks))')
    if not (cost**2<=(4+8*n)**2*h*h*t):
        raise AssertionError('cost**2<=(4+8*n)**2*h*h*t')
    return blocks,new

def all_histories(n,h,T,t=1,blocks=(),old=None):
    if t>T:return 1
    count=0
    for pos in combinations(range(t*h),h):
        count+=all_histories(n,h,T,t+1,*update(n,t,blocks,old or {},pos))
    return count

def schedule(n,h,q):
    if not (q>=n):
        raise AssertionError('q>=n')
    blocks,owners=[],{}
    t=0
    def take(ranks):
        nonlocal blocks,owners,t
        t+=1
        if not (len(ranks)==h and len(set(ranks))==h):
            raise AssertionError('len(ranks)==h and len(set(ranks))==h')
        blocks,owners=update(n,t,blocks,owners,ranks)
    for _ in range(2*q*q):
        take(range(t*h,t*h+h))
    for j in range(q):
        def pad():
            for _ in range(q):
                take([0]+list(range(t*h+1,t*h+h)))
        pad()
        for i in range(q):
            flat=[a for b in blocks for a in b]
            take([flat.index(2*q*(i*h+k)+q)+k for k in range(h)])
        pad()
        flat=[a for b in blocks for a in b]
        for k in range(h*q):
            anchors=list(range(2*q*k,2*q*(k+1)))
            start=flat.index(anchors[0])
            if not (flat[start:start+q]==anchors[:q]):
                raise AssertionError('flat[start:start+q]==anchors[:q]')
            if not (flat[start+q+j+1:start+2*q+j+1]==anchors[q:]):
                raise AssertionError('flat[start+q+j+1:start+2*q+j+1]==anchors[q:]')
    if not (t==5*q*q):
        raise AssertionError('t==5*q*q')
    print('schedule n h q batches goods',n,h,q,t,len(owners))

@lru_cache(None)
def legal(n,width,offset):
    parts=[]
    for k in range(width):
        if k==0 or (offset+k)%n==0: parts.append(0)
        parts[-1]+=1
    return [sum(w,()) for w in product(*(permutations(range(n),l) for l in parts))]

def relaxed(n,q,j,phase1,phase2):
    # One interval. Ignore all outside goods. Enforce every intersection with
    # an aligned round during the two padding runs, no constraints in attack.
    width=2*q+j
    dp={w:0 for w in legal(n,width,phase1)}
    for part,off in enumerate((phase1,phase2)):
        for step in range(1-part,q):
            def old(v):
                return v[:q+j]+v[q+j+1:] if part and step==0 else v
            dp={v:min(d+sum(a!=b for a,b in zip(w,old(v))) for w,d in dp.items())
                for v in legal(n,width+part,(step+off)%n)}
    return min(dp.values())

for n in (2,3,4):
    for h,T in [(1,7),(2,4),(3,3)]:
        print('all final histories n h T count',n,h,T,all_histories(n,h,T))
for n,h,q in [(2,1,4),(2,5,4),(3,2,6),(4,3,8)]:
    schedule(n,h,q)
for n,q,js in [(2,4,range(4)),(3,3,range(2))]:
    for j in js:
        costs=[relaxed(n,q,j,a,b) for a,b in product(range(n),repeat=2)]
        print('one-interval exact minimum n q prior-middle-count by phase pair',n,q,j,costs)
        if not (min(costs)>=q//n):
            raise AssertionError('min(costs)>=q//n')
