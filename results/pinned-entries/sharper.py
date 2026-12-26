"""Uniform floor(n/4)-2 construction. See SHARPER.md and universal.py."""
from universal import check, large, small, firstcols, lowcols, finite


# Width -> column origin, prefix and repeating continuation for each row,
# followed by the two local permutations (including the common end of the long band).
PATCH={
8:(3,
   ('30011 201','01130 012','24202 330','13344 144','42423 423'),
   (0,5,1,2,3,6,4,7,8),(1,3,0,4,5,6,2,7)),
10:(5,None,
    (1,2,0,3,4,7,8,5,6,10,9),(0,4,2,6,7,9,1,3,5,8)),
14:(6,
    ('30020111 201','01202030 012','24113302 330','13451244 144',
     '52536425 525','66364753 663','47747577 477','75675666 756'),
    (0,1,3,4,8,5,2,6,12,7,9,10,11,13,14),(3,0,2,6,7,1,8,10,5,11,9,4,12,13)),
16:(8,
    ('30020120 120','01203001 201','24112233 033','13451414 414',
     '52534642 552','66366375 366','47845757 747','85788586 885','78677868 678'),
    (1,2,3,4,0,5,6,7,8,12,9,11,13,14,10,16,15),(0,1,13,5,2,6,3,9,10,4,7,11,8,12,14,15))
}

def shortband(w,n):
    v,words,A,B=PATCH[w]
    if words is None:return small(10,n)
    return [list(map(int,(a+b*n)[:n])) for a,b in map(str.split,words)]

def params(n):
    N=n//2
    check(n%2==0,'even order required')
    for w in (0,8,10,14,16):
        for b in range(4 if not w else 2):
            z=N-w-3*b
            if z%12==2:
                check(z>=14,'below range')
                return z//2,w,b
    raise ValueError('incomplete residue system')

def patchcheck():
    for w,(v,_,A,B) in PATCH.items():
        n=2*w+16   # Since 4m = 1 modulo 3. Both joins are visible.
        e=int(n%3==0)
        check(A[0]==e and sorted(A)==list(range(w+1)) and sorted(B)==list(range(w)),'local permutations')
        R=shortband(w,n)
        k=len(R)
        check(all(sorted(col)==list(range(k)) for col in zip(*R)),'short column')
        check(all(len({(j+d)%n for j,d in enumerate(r)})==n for r in R),'short row')
        check(sum(max(r)-i for i,r in enumerate(R))==w,'short maximum')
        check(sum(min(r)-i for i,r in enumerate(R))==1-w,'short minimum')
        check(sum(r.count(max(r))==1 for r in R)==w//2-1,'short pin count')
        u=w-k+1
        H=[i+c for i,c in enumerate(A[:u])]
        for c,r in zip(A[u:],R):
            check(c>=v and r[c-v]==max(r),'short chosen column')
            H.append(u+c+max(r))
        H.extend(i+c for i,c in enumerate(B))
        check(sorted(H)==list(range(2*w+1)),'short symbol permutation')
        print('width',w,'origins',u,v,'symbols',H)

def make(n):
    N=n//2
    m,w,b=params(n)
    e=int(n%3==0)
    C=[None]*n; bands={}
    def install(o,h,rows):
        for i,r in enumerate(rows):
            check(0<=o+i<n and o+i not in bands,'band overlap')
            bands[o+i]=(h,i,r)
    def assign(start,base,cols):
        for i,c in enumerate(cols):
            check(C[start+i] is None,'row repeated')
            C[start+i]=base+c
    for p in range(0,3*b,3):
        install(N+p+1,N+p+1,small(3,n))
        assign(p,p,[1,2,0]);assign(N+p+1,N+p,[3,1,2])
    p=3*b
    install(p+m,p+m,large(m,n))
    assign(p,p,list(range(1,m))+[0])
    assign(p+m,p+m,firstcols(m,e)[:-1])
    assign(N+p+1,N+p,lowcols(m))
    q=p+2*m
    if not w:
        assign(q,q,[0])
    else:
        v,_,A,B=PATCH[w]
        r=shortband(w,n)
        install(q+w-len(r)+1,q+v,r)
        assign(q,q,A);assign(N+q,N+q,B)
    return C,bands

def verify(n,full=False):
    m,w,b=params(n);C,R=make(n)
    check(sorted(C)==list(range(n)),'overall columns')
    def D(i,c):
        if i not in R:return 0
        h,j,r=R[i]
        return r[(c-h)%n]-j
    def L(i,c):return (i+c+D(i,c))%n
    check(len({L(i,c) for i,c in enumerate(C)})==n,'transversal')
    check(sum(max(r)-i for _,i,r in R.values())==n//2,'maximum')
    check(sum(min(r)-i for _,i,r in R.values())>-n//2,'minimum')
    pins=sum(r.count(max(r))==1 for _,i,r in R.values())
    check(pins==m-1+b+(w//2-1 if w else 0) and pins>=n//4-2,'count')
    if n>=48:check(5*pins>=n,'fifth')
    for i in (range(n) if full else R):
        check(len({L(i,c) for c in range(n)})==n,'row')
    for c in range(n):
        if full:check(len({L(i,c) for i in range(n)})==n,'column')
        else:check({(i+D(i,c))%n for i in R}==R.keys(),'band columns')
    return pins

if __name__=='__main__':

    finite()
    patchcheck()
    for n in range(44,348,2):
        print(n,params(n),verify(n,n<=150))
