"""Read the printed tables and check all nonedges by backward path layers."""
from itertools import combinations
from pathlib import Path

def require(ok, *detail):
    if not ok:
        raise ValueError(detail)

def make(rows, extras, added):
    edges=set()
    def join(x,y):
        edge=frozenset((x,y))
        require(len(edge)==2 and edge not in edges,x,y)
        edges.add(edge)
    def strip(word):
        nonlocal size
        vertices=list(range(size,size+len(word)))
        size+=len(word)
        for i,c in enumerate(word):
            if i:
                join(vertices[i-1],vertices[i])
            if c!='-':
                join(vertices[i],c)
        return vertices
    size=0
    paths=[strip('-'+word+'-') for word in rows.split()]
    for i,p in enumerate(paths):
        join(p[-1],paths[i-1][0])
    for word in extras.split():
        path=strip(word.lstrip('/'))
        if word[0]!='/':
            join(path[-1],path[0])
        elif added.startswith('+'):
            join(path[-1],added[1])
            join(path[0],added[1])
    if added and added[0]!='+':
        join(*added)
    return edges

def adjacency(edges):
    a={}
    for edge in edges:
        u,v=edge
        a.setdefault(u,set()).add(v)
        a.setdefault(v,set()).add(u)
    return a

def length(a,d,end=None):
    states={(u,frozenset([u])) for u in a if end is None or u==end}
    for k in range(1,8):
        states={(u,S|{u}) for v,S in states for u in a[v]-S if d[u]<=d[v]}
        if not states:
            return k
    return 8

def run():
    tables=[line[1:-1].split('|') for line in
            Path(__file__).with_name('CONSTRUCT.md').read_text().splitlines()
            if line.startswith('|') and line[1].isdigit()]
    require(len(tables)==24,'table lengths')
    tests=raises=0
    orders=sorted(set(range(20,34))-{21,28})
    for n,row,stats in zip(orders,tables[:12],tables[12:]):
        order,m,gap=map(int,row[:3])
        edges=make(*row[3:])
        a=adjacency(edges)
        require(order==n==len(a) and len(edges)==m and m-(1025*n+717)//718==gap,n,row)
        d={i:len(a[i]) for i in a}
        require(length(a,d)==7,n,'original')
        ready=0
        for v in a:
            raised=dict(d)
            raised[v]+=1
            require(length(a,raised,v)>=7 or length(a,raised)==8,n,'raise',v)
            ready+=1
        count=0
        for u,v in combinations(a,2):
            pair=frozenset([u,v])
            if pair in edges:
                continue
            b=adjacency(edges|{pair})
            require(length(b,{i:len(b[i]) for i in b})==8,n,'edge',u,v)
            count+=1
        counts=[list(d.values()).count(j) for j in (2,3,4)]
        require([n,*counts,count,ready]==list(map(int,stats)),n,stats)
        require(sum(counts)==n and count==n*(n-1)//2-m,n,'coverage')
        tests+=count
        raises+=ready
    print('Verified',len(orders),'graphs,',tests,'insertions,',raises,'single raises.')

if __name__=='__main__':
    run()
