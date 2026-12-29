"""Finite nondecreasing path tests for row constructions. No dependencies."""
from collections import Counter
from itertools import combinations

def graph(rows, extra='', links='', extra_hub=''):
    # Hubs in alphabetic order, followed by rows and extras in printed order.
    rows=rows.split()
    letters = sorted(set(c for c in ''.join(rows)+extra+links+extra_hub if c.isalpha()))
    a=[set() for _ in letters]
    hub={c:i for i,c in enumerate(letters)}
    def edge(i,j):
        if i==j or j in a[i]:
            raise ValueError(('invalid edge',i,j))
        a[i].add(j)
        a[j].add(i)
    def path(word):
        i=len(a)
        for j,c in enumerate(word,i):
            a.append(set())
            if c!='-': edge(j,hub[c])
            if j>i: edge(j-1,j)
        return i,j
    for pair in links.split():
        u,v=pair
        edge(hub[u],hub[v])
    ends=[]
    for w in rows:
        if len(w)!=4: raise ValueError(w)
        ends.append(path('-'+w+'-'))
    for k,(first,last) in enumerate(ends):
        edge(first,ends[(k+1)%len(rows)][1])
    for w in extra.split():
        if w.startswith('/'):
            i,j=path(w[1:])
            if extra_hub:
                edge(i,hub[extra_hub])
                edge(j,hub[extra_hub])
        else:
            i,j=path(w)
            edge(i,j)
    return a

def path_test(a,d,target=None):
    # Exact forward enumeration. Return 8 if any 8-path, or 7 for a specified ending.
    def go(u,used,k):
        if k==8 or (k==7 and u==target): return k
        best=k if target is None else 0
        for v in a[u]:
            if d[v]>=d[u] and not used&(1<<v):
                m=go(v,used|(1<<v),k+1)
                if (m>=7 and target is not None) or m==8: return m
                if m>best: best=m
        return best
    best=0
    for i in range(len(a)):
        m=go(i,1<<i,1)
        if (m>=7 and target is not None) or m==8: return m
        if m>best: best=m
    return best

def test(a):
    d=list(map(len,a))
    n=len(a)
    orig=path_test(a,d)
    unready=[]
    for i in range(n):
        d[i]+=1
        if path_test(a,d,i)<7: unready.append(i)
        d[i]-=1
    fail=[]
    for i,j in combinations(range(n),2):
        if j in a[i]: continue
        a[i].add(j)
        a[j].add(i)
        if path_test(a,list(map(len,a)))!=8: fail.append((i,j))
        a[i].remove(j)
        a[j].remove(i)
    return orig,unready,fail

cases = {
 20:(30,"","/aaDDEb-Eb-aDaEbb","DE"),
 22:(33,"","-Daba-Eabb-aDDEb-E","DE"),
 23:(34,"acdb acdb","/caabb-c","","d"),
 24:(36,"","-adccb-bdaad-cdbba-c"),
 25:(37,"","-acddb-a-cbaad-b-cbdc"),
 26:(38,"acdb acdb","-cabad-cbd"),
 27:(40,"","/aaDbEc-c-aDEb-c-cEaDbb","DE"),
 29:(42,"aDEc bbDa cEcb","/DabcaE","DE"),
 30:(44,"aDEb aDEb","-Dacc-cEabb-c","DE"),
 31:(45,"aDEc bbDa cEcb","-Dab-caE","DE"),
 32:(47,"acdb acdb","-cabae-edbcd-ee"),
 33:(48,"aBCc bBCa cBCb","-BabcC-abc"),
}

if __name__=='__main__':
    if set(cases)!=set(range(20,34))-{21,28}: raise ValueError('orders')
    total=ready=0
    print('n m C gap d2 d3 d4 longest inserted ready')
    for n,(m,*description) in cases.items():
        a=graph(*description)
        d=Counter(map(len,a))
        if len(a)!=n or sum(map(len,a))!=2*m or set(d)!={2,3,4}:
            raise ValueError((n,m,d))
        orig,unready,fail=test(a)
        if orig!=7 or unready or fail: raise ValueError((n,orig,unready,fail))
        c=(1025*n+717)//718
        count=n*(n-1)//2-m
        total+=count
        ready+=n
        print(n,m,c,m-c,d[2],d[3],d[4],orig,count,n)
    print('Total',total,ready)
