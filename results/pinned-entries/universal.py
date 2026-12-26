"""Latin squares of even order with at least n/4 - 9/2 pinned cells.

The large band uses a bounded diagonal word in its interior. Its five boundary
rows are given by short words. All functions use zero-based coordinates.
"""
from itertools import chain


BOUNDARY=[
    ('3001 120 201201 120 20','0120 201 130020 201 12','1413 033 023133 033 03',
     '3303 303 123303 303 30','1231 231 231231 231 23'),
    ('3001 201 201201 201 01','0112 012 030012 012 12','2420 330 312330 330 30',
     '0330 330 233033 033 33','3123 123 122312 312 12'),
    ('3001 201 201201 201 20','0112 012 030012 012 12','1420 330 312330 330 03',
     '3303 303 133033 033 30','1231 231 222312 312 23')]
SMALL=('01300 02','12252 40','20111 11','45023 24','34534 35','53445 53')

def check(ok,msg):
    if not ok:raise ValueError(msg)

def diagonal(n):
    start=(2,-1,1) if n%3==0 else (2,0)
    end=(-2,0) if n%3==1 else (-2,1,-1)
    return start+(-2,1,1)*((n-len(start)-len(end))//3)+end

def boundary(m,n):
    out=[]
    for i,word in enumerate(BOUNDARY[n%3]):
        a,b,c,d,e=word.split()
        r=a+b*((m-7)//3)+c+(d*n)[:n-m-5]+e
        out.append([int(y)+(m-3 if i>=3 else 0) for y in r])
    return out

def large(m,n):
    check(m>=7 and m%6==1 and n>=4*m and n%2==0,'inadmissible large band')
    F=diagonal(n)
    rows=boundary(m,n)
    return rows[:3]+[[i+F[(x-i+1)%n] for x in range(n)] for i in range(3,m-1)]+rows[3:]

def small(w,n):
    if w==3:
        return [[1,1]+[2,0]*(n//2-1),[2,0]+[1]*(n-2),[0,2]*(n//2)]
    check(w==10,'unknown width')
    return [[int(p[x]) if x<len(p) else int(t[x%2]) for x in range(n)] for p,t in map(str.split,SMALL)]

def firstcols(m,e):
    return [0,m-2]+list(range(1,m-2))+[m-1,m+e]

def lowcols(m):
    t=(m-1)//2
    R=3*t+2
    for j in range(1,2*m):
        if j==R:yield t+1
        elif j==t:yield R
        elif t<j<=m:
            h=j-t
            if h%2==1 and h+2>t+1:yield t+(2*t+1-h)
            else:yield j+(2 if h%2 else -2)
        else:yield j

def parameters(n):
    N=n//2
    # N = 2m + 10a + 3b + 3e. e is a final extension only when 3 divides n.
    a=(N-2)%3
    e=int(n%3==0)
    b=next(q for q in range(4) if (N-10*a-3*q-3*e)%12==2)
    m=(N-10*a-3*b-3*e)//2
    check(m>=7 and n%2==0,'order below range')
    return m,a,b,e

def make(n):
    N=n//2
    m,a,b,e=parameters(n)
    C=[None]*n
    B={}
    def place(base,offset,R):
        for i,row in enumerate(R):
            check(base+i not in B,'overlap')
            B[base+i]=(offset,i,row)
    def put(start,base,cols):
        for i,c in enumerate(cols):
            check(C[start+i] is None,'row repeated')
            C[start+i]=base+c
    p=0
    for w in [10]*a+[3]*b:
        if w==10:
            f=[1,4,0,6,7,8,2,3,9,5];g=[2,4,1,3,7,8,5,6,10,9];u=5
        else:
            f=[1,2,0];g=[3,1,2];u=1
        place(N+p+u,N+p+u,small(w,n))
        put(p,p,f);put(N+p+1,N+p,g)
        p+=w
    place(p+m,p+m,large(m,n))
    put(p,p,list(range(1,m))+[0])
    put(p+m,p+m,firstcols(m,e))
    put(N+p+1,N+p,lowcols(m))
    if e:
        q=p+2*m
        place(q+1,q,small(3,n))
        put(q+1,q,[2,0,3])
        put(N+q,N+q,[0,1,2])
    return C,B

def verify(n,full=False):
    C,B=make(n);m,a,b,e=parameters(n)
    check(sorted(C)==list(range(n)),'columns')
    def D(r,c):
        if r not in B:return 0
        h,i,R=B[r]
        return R[(c-h)%n]-i
    def L(r,c):return (r+c+D(r,c))%n
    check(len({L(r,c) for r,c in enumerate(C)})==n,'transversal')
    check(sum(max(R)-i for _,i,R in B.values())==n//2,'upper bound')
    check(sum(min(R)-i for _,i,R in B.values())>-n//2,'lower bound')
    pins=sum(R.count(max(R))==1 for _,i,R in B.values())
    check(pins==m-1+4*a+b+e and 4*pins>=n-18,'pin count')
    for r in (range(n) if full else B.keys()):
        check(len({L(r,c) for c in range(n)})==n,('Latin row',n,r))
    for c in range(n):
        if full:check(len({L(r,c) for r in range(n)})==n,('Latin column',n,c))
        else:check({(r+D(r,c))%n for r in B}==B.keys(),('Latin band',n,c))
    return pins

def finite():
    for m in (7,13,19,25):
        for n in range(4*m,4*m+6,2):
            F=diagonal(n)
            for sign in (-1,1):
                check(len({(j+sign*d)%n for j,d in enumerate(F)})==n,'diagonal')
            X=large(m,n)
            check(all(len({(x+d)%n for x,d in enumerate(r)})==n for r in X),'band row')
            check(all(sorted(c)==list(range(m+1)) for c in zip(*X)),'band column')
            for i,(r,y) in enumerate(zip(X,firstcols(m,int(n%3==0)))):
                check(r[y]==max(r),'choice')
                check((min(r),max(r))==(max(i-2,0),min(m,max(3,i+2))),'extrema')
                check((r.count(max(r))==1)==(i<m-1),'unique')
    for w in (3,10):
        X=small(w,20)
        check(all(len({(x+d)%20 for x,d in enumerate(r)})==20 for r in X),'small row')
        check(all(sorted(c)==list(range(len(X))) for c in zip(*X)),'small column')
    print('Twelve long-band base cases and two short bands passed.')

if __name__=='__main__':

    finite()
    for n in range(28,348,2):
        try:p=parameters(n)
        except ValueError:continue
        print(n,p,verify(n,n<=154))
