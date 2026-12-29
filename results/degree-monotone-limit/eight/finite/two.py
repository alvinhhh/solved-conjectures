"""Test the 27 two-row assignments up to exchange of names within each hub type."""
from itertools import product, combinations
from collections import Counter

def local(x,y,z):
    adj=[set() for _ in range(16)]
    def edge(a,b):
        adj[a].add(b)
        adj[b].add(a)
    for i in (0,6):
        for j in range(5):
            edge(i+j,i+j+1)
    for ports,k,hub in [([0,5,6,11],x,None),([1,4,7,10],y,12),([2,3,8,9],z,14)]:
        a,b=[ports[t] for t in (1,2,3) if t!=k]
        if hub is None:
            edge(ports[0],ports[k])
            edge(a,b)
        else:
            edge(ports[0],hub)
            edge(ports[k],hub)
            edge(a,hub+1)
            edge(b,hub+1)
    edge(14,15)
    def reaches(p):
        if len(p)>=8:
            return True
        t=p[-1]
        return any(reaches(p+(w,)) for w in adj[t] if w not in p and d[w]>=d[t])
    for i,j in combinations(range(16),2):
        if j in adj[i]:
            continue
        edge(i,j)
        d=[len(s) for s in adj[:12]]+[4+(h in (i,j)) for h in range(12,16)]
        found=any(reaches((a,)) for a in range(12)) or any(reaches((-3,-2,-1,a)) for a in range(12,16))
        if not found:
            return i,j
        adj[i].remove(j)
        adj[j].remove(i)

if __name__=='__main__':
    counts=Counter()
    for spec in product((1,2,3),repeat=3):
        ans=local(*spec)
        if ans is None:
            raise ValueError(('not excluded',spec))
        counts[ans]+=1
    if counts!={(0,4):7,(0,12):6,(0,2):6,(0,3):6,(2,15):2}:
        raise ValueError(counts)
    print(counts)
