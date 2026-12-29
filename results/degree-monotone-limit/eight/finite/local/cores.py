from itertools import combinations

def cores():
    for q in range(3):
        for p in range(8-3*q):
            n=p+q
            if not n: continue
            for b in range(2):
                for f in range(5):
                    for d in range(7):
                        m=3*p+4*q-f-2*b-2*d
                        c=3*p+8*q+2*f+8*b-2*d
                        if m%2 or m<2*(n-1) or m>n*(n-1) or c>12: continue
                        for core in combinations(combinations(range(n),2),m//2):
                            left=[3]*p+[4]*q
                            for x,y in core:
                                left[x]-=1; left[y]-=1
                            if min(left)<0: continue
                            seen={0}
                            for _ in range(n):
                                for x,y in core:
                                    if x in seen or y in seen: seen.update([x,y])
                            if len(seen)!=n: continue
                            yield from extend(n, left, list(core), list(core),d,b)

def extend(n,left,edges,core,d,b):
    if d:
        for i,(x,y) in enumerate(core):
            if left[x] and left[y]:
                left[x]-=1; left[y]-=1
                yield from extend(n+1,left,edges+[(x,n),(y,n)],core[i:],d-1,b)
                left[x]+=1; left[y]+=1
    elif b:
        for x in range(len(left)):
            if left[x]>=2:
                left[x]-=2
                yield from extend(n+2,left,edges+[(x,n),(x,n+1),(n,n+1)],core,0,b-1)
                left[x]+=2
    else:
        for x,t in enumerate(left):
            for _ in range(t):
                edges.append((x,n)); n+=1
        a=[set() for _ in range(n)]
        for x,y in edges:
            a[x].add(y); a[y].add(x)
        yield a

def examine(a):
    n=len(a)
    def paths(p):
        yield p
        for v in a[p[-1]]:
            if v not in p: yield from paths(p+(v,))
    P=[list(paths((x,))) for x in range(n)]
    s=[max(map(len,l)) for l in P]
    if max(s)>7: return 'long'
    def feasible(p):return len(p)==s[p[0]] and (len(p)==7 or len(a[p[0]])<4)
    for x,y in combinations(range(n),2):
        if y in a[x]: continue
        if not any(p[-1]==u and v not in p and feasible(p) for u,v in ((x,y),(y,x)) for l in P for p in l):
            return 'avoid'
    return "survives"

if __name__=="__main__":
    from collections import Counter
    counts=Counter()
    survivors=[]
    for a in cores():
        t=examine(a)
        counts[t]+=1
        if t=="survives":
            survivors.append(sorted(map(len,a)))
    if counts != {"long":132, "avoid":14, "survives":2} or sorted(survivors)!=[[1,1,1,3],[3,3,3,3]]:
        raise ValueError((counts,survivors))
    print(counts, survivors)
