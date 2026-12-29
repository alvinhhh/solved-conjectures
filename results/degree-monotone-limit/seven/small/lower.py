"""Necessary conditions for degree-monotone P7 saturation. Python 3, no packages."""
from functools import lru_cache
from itertools import combinations, product

BOUNDS = (17,18,18,20,21,22,24,25,27,27,29,30,32)
# Shapes (length, number of extra high neighbors, kind).
ROW = (3,0,'R')
SHAPES = ([(k,f,'P') for k in range(1,6) for f in range(3) if k<5 or f==2]
          + [(k,0,'C') for k in range(3,6)])


def degrees(h,total,lo=4):
    if h==1:
        if total>=lo:
            yield (total,)
        return
    for d in range(lo,1+total//h):
        for tail in degrees(h-1,total-d,d):
            yield (d,)+tail


@lru_cache(maxsize=512)
def parts(n,budget,cost,h,start=0):
    """Multisets of nonrows with sum (path indicator - extra highs) = cost."""
    if abs(cost)>n or cost < -budget:
        return ()
    if n==0:
        return ((),)
    out=[]
    for j in range(start,len(SHAPES)):
        k,f,t=SHAPES[j]
        if k>n or f>budget or (f and h<2) or (k==1 and f>=h):
            continue
        for tail in parts(n-k,budget-f,cost-(t=='P')+f,h,j):
            out.append((SHAPES[j],)+tail)
    return tuple(out)


def profiles(n,e):
    for leaf,b in [(0,0),(1,0),(0,2)]:
        for h in range(1,e-n+1):
            for N in range(min(n-h-leaf-b,2*(e-n)+leaf-2*h)+1):
                for d in degrees(h,2*(e-n)+leaf+2*h-N):
                    if d[-1]>=n or ((leaf+b) and d.count(d[-1])>1):
                        continue
                    for s in range(1+min(N//3,(n-h-leaf-b-N)//2)):
                        if s==1 or (s and (leaf+b or d.count(4)<2)):
                            continue
                        I=n-h-leaf-b-N-2*s
                        for B in range(h*(h-1)//2+1):
                            F=sum(d)-2*B-N-leaf-b
                            if F<0 or (leaf+b and B<h-1):
                                continue
                            for p in parts(N-3*s,F,I-F//2,h):
                                L=F-sum(f for k,f,t in p)
                                w=max(0,L-I)  # forced minimum of high-high low links
                                if L>2*I or w>d[-1]-leaf-b:
                                    continue
                                if w and (h<2 or max(h-B,d.count(d[-1]))>2):
                                    continue
                                if w>=2 and h<5:
                                    continue
                                yield d,B,leaf,b,(ROW,)*s+p,I,L,w


@lru_cache(maxsize=96)
def high_graphs(d,B):
    h=len(d)
    out=[]
    for E in combinations(combinations(range(h),2),B):
        adj=[set() for _ in d]
        for u,v in E:
            adj[u].add(v)
            adj[v].add(u)
        r=list(map(len,adj))
        if any(r[i]>d[i] or (i and d[i-1]==d[i] and r[i-1]>r[i]) for i in range(h)):
            continue
        peaks={i for i in range(h) if all(d[j]<=d[i] for j in adj[i])}
        def walks(p):
            yield p
            for j in adj[p[-1]]:
                if d[p[-1]]<=d[j] and j not in p:
                    yield from walks(p+(j,))
        paths=[t for i in range(h) for t in walks((i,))]
        S=[max(len(t) for t in paths if t[0]==i) for i in range(h)]
        if max(S)>6 or any(d[i]>r[i] and S[i]>=6 for i in range(h)):
            continue
        twins=[(i,j) for i,j in combinations(range(h),2)
               if d[i]==d[j] and adj[i]-{j}==adj[j]-{i}]
        out.append((E,peaks,paths,S,[a-b for a,b in zip(d,r)],twins))
    return out


def widths(k,f,t):
    # Per vertex (number of high neighbors, longest lower prefix through vertex).
    if t=='R':
        return [(1,5),(1,4),(1,5)]
    if t=='C':
        return [(1,k)]*k
    if k==1:
        return [(1+f,1+(f<2))]
    return [(1+(i==0 and f==2)+(i==k-1 and f>0),
             max(i+1+(f<2),k-i+(f==0))) for i in range(k)]


def low_possible(shapes,S,P,L,I,leaf,b):
    # Optimistic pairing of low slots. Vertices in different components may
    # use one other low vertex, and either side can use up to S high vertices.
    slots=[(i,k,f) for i,(k,f,t) in enumerate(shapes) if t=='P' for _ in range(2-f)]
    @lru_cache(None)
    def pair(mask,c):
        if not mask:
            return c==0
        v=(mask&-mask).bit_length()-1
        i,k,f=slots[v]
        rest=mask^(1<<v)
        if c and (k+(f==0)+S>=6 or (P==1 and (leaf+b==0 or 2+(b>0)+k+S>=7))):
            if pair(rest,c-1):
                return True
        for u,(j,m,g) in enumerate(slots):
            if not (rest>>u)&1:
                continue
            if i==j:
                if k==1 or k+1+S<7:
                    continue
            elif max(k+(f==0),m+(g==0))<5 and k+m+1+(f==0 or g==0)+S<7:
                continue
            if pair(rest^(1<<u),c):
                return True
        return False
    for w in range(max(0,L-I),L//2+1):
        if w and (P>2 or (S<5 and (w>=2 or leaf)) or (S<4 and b)):
            continue
        if pair((1<<len(slots))-1,L-2*w):
            return True
    return False


def assignments(profile,graph):
    d,B,leaf,b,shapes,I,L,w=profile
    E,peaks,paths,S,capacity,twins=graph
    h=len(d)
    cap=capacity.copy()
    cap[-1]-=leaf+b
    if min(cap)<0 or ((leaf+b) and len(peaks)>1):
        return
    if w and (len(peaks)>2 or min(cap[i] for i in peaks)<w):
        return
    if not low_possible(shapes,max(S),len(peaks),L,I,leaf,b):
        return
    groups=[widths(*shape) for shape in shapes]
    longest=max([1+(b>0)]+[a for group in groups for _,a in group])
    pref=[min(6-S[i],longest) if c else 0 for i,c in enumerate(capacity)]
    def possible(i,k,avoid=None):
        return any(t[-1]==i and avoid not in t and len(t)+pref[t[0]]>=k for t in paths)
    if any(not possible(i,6) for i in peaks if d[i]<d[-1]):
        return
    if any((i,j) not in E and d[i]==d[j] and not (possible(i,6,j) or possible(j,6,i))
           for i,j in combinations(sorted(peaks),2)):
        return
    def choices(q,a,row):
        for js in combinations(range(h),q):
            if any(not cap[i] or S[i]+a>6 for i in js):
                continue
            if not peaks.issubset(js) and d[js[0]]>4:
                continue
            if row and (d[js[0]]!=4 or not possible(js[0],6)):
                continue
            if q==1:
                i=js[0]
                if not peaks.issubset(js) and not possible(i,5):
                    continue
                if any(d[j]==4 and tuple(sorted((i,j))) in E and not possible(i,5,j)
                       for j in peaks):
                    continue
            yield js
    opts=[[list(choices(q,a,shapes[j]==ROW)) for q,a in group] for j,group in enumerate(groups)]
    if any(not o for group in opts for o in group):
        return
    assigned=[]
    def step(j,ties):
        if j==len(shapes):
            if max(cap)<=I and all(cap[i]>=w for i in peaks):
                yield tuple(assigned),tuple(cap)
            return
        for order in product(*opts[j]):
            if groups[j]==groups[j][::-1] and order>order[::-1]:
                continue
            if j and shapes[j-1]==shapes[j] and order<assigned[-1]:
                continue
            remain=ties
            for js in order:
                if any(a not in js and c in js for a,c in remain):
                    break
                remain=[(a,c) for a,c in remain if (a in js)==(c in js)]
            else:
                for js in order:
                    for i in js:
                        cap[i]-=1
                if min(cap)>=0:
                    assigned.append(order)
                    yield from step(j+1,remain)
                    assigned.pop()
                for js in order:
                    for i in js:
                        cap[i]+=1
    yield from step(0,twins)


def insertion(d,adj,prefix,i,j):
    up=list(d)
    up[i]+=1
    up[j]+=1
    def extend(v,used,n):
        if n>=7:
            return True
        return any(up[v]<=up[z] and not (used>>z)&1 and extend(z,used|(1<<z),n+1)
                   for z in adj[v])
    adj[i].append(j)
    adj[j].append(i)
    result=any(extend(v,1<<v,1+a) for v,a in enumerate(prefix))
    adj[i].pop()
    adj[j].pop()
    return result


def passes(profile,graph,assignment):
    ds,B,leaf,b,shapes,I,L,w=profile
    orders,cap=assignment
    h=len(ds)
    edges=list(graph[0])
    d=list(ds)
    slots=list(cap)
    row=[]
    for (k,f,t),order in zip(shapes,orders):
        a=len(d)
        for js in order:
            v=len(d)
            edges.extend((v,u) for u in js)
            if v>a:
                edges.append((v,v-1))
            d.append(3)
            slots.append(0)
        if t=='R':
            row.extend((a,v))
        elif t=='C':
            edges.append((a,v))
        else:
            slots[a]+=f<2
            slots[v]+=f==0
    if leaf:
        edges.append((len(d),h-1))
        d.append(1)
        slots.append(0)
    if b:
        edges.extend([(len(d),h-1),(len(d)+1,h-1),(len(d),len(d)+1)])
        d.extend([2,2])
        slots.extend([0,0])
    adj=[[] for _ in d]
    for i,j in edges:
        adj[i].append(j)
        adj[j].append(i)
    if sum(slots)!=2*I or any(len(adj[i])+k+(i in row)!=d[i] for i,k in enumerate(slots)):
        raise ValueError('Inconsistent degree or slot count')
    prefix=[2 if i in row else int(k>0) for i,k in enumerate(slots)]
    for i,j in combinations(reversed(range(len(d))),2):
        if j not in adj[i] and not insertion(d,adj,prefix,i,j):
            return False

    def valid(a,c,paired):
        # Restore one low vertex, testing it against every nonneighbor in the core.
        pr=prefix.copy()+[int(paired)]
        pr[a]=0 if paired else int(slots[a]>1)
        pr[c]=1 if paired else int(slots[c]>1)
        v=len(d)
        near=[a] if paired else [a,c]
        adj.append(near)
        d.append(2)
        for j in near:
            adj[j].append(v)
        ok=all(insertion(d,adj,pr,v,j) for j in reversed(range(v)) if j not in near)
        for j in near:
            adj[j].pop()
        adj.pop()
        d.pop()
        return ok
    for i,a in enumerate(row):
        if not any(i//2!=j//2 and valid(a,c,True) for j,c in enumerate(row)):
            return False
    for a,k in enumerate(slots):
        if k and not any(c!=a and m and valid(a,c,False) for c,m in enumerate(slots)):
            return False
    return True


def check_readiness():
    # Any exception must have <=2 peaks or a cubic vertex adjacent to every peak.
    left=0
    for profile in profiles(19,27):
        for graph in high_graphs(*profile[:2]):
            for assignment in assignments(profile,graph):
                P=len(graph[1])
                if P>=3 and all(len(js)<P for group in assignment[0] for js in group):
                    continue
                if passes(profile,graph,assignment):
                    if profile!=((4,4,4),0,0,0,(ROW,ROW,ROW,(1,2,'P')),0,0,0):
                        raise RuntimeError(('Unresolved readiness',profile))
                    left+=1
    return left


def check(n,bound):
    counts=[0]*3
    for e in range(n+1,bound):
        for profile in profiles(n,e):
            for graph in high_graphs(*profile[:2]):
                for assignment in assignments(profile,graph):
                    counts[min(len(profile[0]),3)-1]+=1
                    if passes(profile,graph,assignment):
                        raise RuntimeError(('Unresolved',n,e,profile))
    return counts


if __name__=='__main__':
    for n,bound in enumerate(BOUNDS,10):
        print(n,bound,*check(n,bound),flush=True)
    print('Exceptional profiles at (19,27), counted by assignments:',check_readiness())
