"""Check each added block with explicit witnesses for every nonedge."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

graph = run_path(str(Path(__file__).with_name("families.py")))["graph"]
targets = [((base, j), n + 7*j, e + 10*j)
           for base, n, e in ((0, 718, 1025), (84, 692, 988), (136, 334, 477),
                              (168, 666, 951), (252, 640, 914))
           for j in range(3)]

def require(test, context):
    if not test:
        raise ValueError(context)

def verify(spec, n, e):
    _, rows, _ = graph(*spec)
    adj = list(map(set, rows))
    deg = list(map(len,adj))
    require(len(adj)==n and sum(deg)==2*e, spec)
    require(all(i!=j and i in adj[j] for i in range(n) for j in adj[i]), 'simple')
    orig = deg[:]
    it = range(n)

    def paths(u,reverse):
        todo=[(u,)]
        while todo:
            p=todo.pop()
            i=p[-1]
            yield p
            if len(p)<8:
                for j in sorted(adj[i]):
                    if j not in p and (deg[j]<=deg[i] if reverse else deg[i]<=deg[j]):
                        todo.append(p+(j,))

    def find(u,raising):
        before=list(paths(u,True))
        if raising:
            for pre in before:
                if len(pre)==7:
                    return pre[::-1]
        before.sort(key=len,reverse=True)
        for suf in paths(u,False):
            for pre in before:
                if len(pre)+len(suf)<9:
                    break
                if not set(pre[1:]).intersection(suf):
                    return (pre[::-1]+suf[1:])[:8]
        return None

    def valid(p,k):
        if not p or len(p)!=k or len(set(p))!=k:
            raise ValueError(('path',p,k))
        for j in range(1,k):
            i,h=p[j-1],p[j]
            if h not in adj[i] or deg[i]>deg[h]:
                raise ValueError(('step',p,i,h))

    single=[]
    for i in it:
        require(all(len(p)<8 for p in paths(i,False)),('initial',i))
        deg[i]+=1
        p=find(i,True)
        require(p and (len(p)==8 or (len(p)==7 and p[-1]==i)),('raise',i))
        valid(p,len(p))
        single.append(p)
        deg[i]-=1
    missing, fresh=0,0
    for i,j in combinations(it,2):
        if j in adj[i]:
            continue
        missing+=1
        adj[i].add(j)
        adj[j].add(i)
        deg[i]=len(adj[i])
        deg[j]=len(adj[j])
        u,v=(i,j) if deg[i]<=deg[j] else (j,i)
        p=single[u]
        if v in p:
            p=find(v,False) or find(u,False)
            fresh+=1
        elif len(p)==7:
            p += (v,)
        valid(p,8)
        adj[i].remove(j)
        adj[j].remove(i)
        deg[i]=len(adj[i])
        deg[j]=len(adj[j])
    require(missing==n*(n-1)//2-e and deg==orig,'coverage')
    print(n,e,718*e-1025*n,missing,fresh,flush=True)
    return missing

if __name__=='__main__':
    count=sum(verify(*item) for item in targets)
    print('Total insertions',count)
