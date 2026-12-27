"""Rational bounds for eight draws of triples on seven coupons."""
from fractions import Fraction as Q
from math import lcm
from itertools import combinations
from functools import lru_cache


def require(condition, detail="certificate check failed"):
    if not condition:
        raise ArithmeticError(detail)


U=Q(1546,1000)
L=Q(5,2)
W=Q(634,1000)
M=Q(38,100)
half=Q(1,2)

# A vertex has the form (variable for linear term, list of affine bases).
# All bases must be nonnegative. Use a common denominator and subdivide
# by midpoint on a longest edge. A depth or accuracy limit changes only
# the tightness of the returned lower bound.
def lower(k,slope,coefs,vertices):
    depth=18
    N=lcm(*(Q(x).denominator for v in vertices for x in v))*2**depth
    cden=lcm(*(Q(c).denominator for c in coefs),Q(slope).denominator)
    coeff=[int(c*cden) for c in coefs]
    s=int(slope*cden)*N**(k-1)
    scale=cden*N**k
    V=[tuple(int(x*N) for x in v) for v in vertices]
    require(all(len(v)==len(coeff)+1 and min(v[1:])>=0 for v in V))
    def value(v):
        return sum(c*x**k for c,x in zip(coeff,v[1:]))-s*v[0]
    best=min(map(value,V))
    answer=best
    stack=[(V,depth)]
    while stack:
        vs,d=stack.pop()
        cen=[sum(col)//len(vs) for col in zip(*vs)]
        # tangent for a positive coefficient, affine interpolation for negative
        grad=[c*x**(k-1) if c>0 else 0 for c,x in zip(coeff,cen[1:])]
        def bound(v):
            return sum(g*(k*x-(k-1)*m) if c>0 else c*x**k
                       for g,c,x,m in zip(grad,coeff,v[1:],cen[1:]))-s*v[0]
        b=min(map(bound,vs))
        if not d or b>=best-scale//3000:
            answer=min(answer,b)
            continue
        _,i,j=max((sum((x-y)**2 for x,y in zip(vs[i],vs[j])),i,j)
                  for i,j in combinations(range(len(vs)),2))
        v=tuple((x+y)//2 for x,y in zip(vs[i],vs[j]))
        best=min(best,value(v))
        for h in (i,j):
            new=vs.copy()
            new[h]=v
            stack.append((new,d-1))
    return Q(answer,scale)

# Split a convex polygon at an affine zero.
def clip(poly,f):
    out=[]
    for i,v in enumerate(poly):
        u=poly[i-1]
        x,y=f(*u),f(*v)
        if x*y<0:
            out.append(tuple((x*b-y*a)/(x-y) for a,b in zip(u,v)))
        if y>=0: out.append(v)
    return out

def split(poly,f):
    vals=[f(*v) for v in poly]
    if min(vals)>=0: return [(poly,True)]
    if max(vals)<=0: return [(poly,False)]
    return [(clip(poly,f),True),(clip(poly,lambda p,d:-f(p,d)),False)]

def cells(poly,n):
    slots=3 if n<=0 else 5
    for A,large in split(poly,lambda p,d:2*d-p):
        if not large:
            yield A,None
            continue
        def extend(B,caps):
            if len(caps)==slots:
                yield B,caps
                return
            z=W if len(caps)<n else half if n>0 else Q(416 if n==0 else 466,1000)
            for C,sat in split(B,lambda p,d:2*d-p-z):
                cap=(lambda p,d,z=z:z) if sat else (lambda p,d:2*d-p)
                def left(p,d,caps=caps):
                    return 2*d-sum(f(p,d) for f in caps)
                for D,enough in split(C,lambda p,d:left(p,d)-cap(p,d)):
                    if enough:
                        yield from extend(D,caps+[cap])
                    else:
                        yield D,caps+[left]+[lambda p,d:0]*(slots-1-len(caps))
        yield from extend(A,[])

def pair(n,l,r):
    k=8
    poly=[(l,l),(Q(1),l),(Q(1),r),(r,r)]
    bounds=[]
    for A,caps in cells(poly,n):
        if caps is None:
            coeff=[1,-Q(11,2)]
            V=[(p,p,d) for p,d in A]
        else:
            coeff=[1,-half]+[-1,half]*len(caps)
            V=[(p,p,d,*(x for f in caps for x in (p-d+f(p,d),f(p,d)))) for p,d in A]
        for j in range(2,len(V)):
            bounds.append(lower(k,L,coeff,[V[0],V[j-1],V[j]]))
    return min(bounds)

def single(a):
    k=8
    low=4*U-6
    cut=max(low,min(Q(1),2*U-Q(3,2)*a))
    end=max(cut,min(Q(1),2*U-a))
    bounds=[]
    for l,r,f in [(low,cut,lambda p:(2*U-p)/3),(cut,end,lambda p:2*U-a-p),(end,Q(1),lambda p:0)]:
        if l<r: bounds.append(lower(k,L,[1,-1],[(p,p,f(p)) for p in (l,r)]))
    return min(bounds)

def single_low(l,r):
    # (p,c) with c the largest of the final three pair masses.
    poly=[(Q(0),l),(Q(1),l),(Q(1),r),(Q(0),r)]
    bounds=[]
    for A,below in split(poly,lambda p,c:p+M-2*c):
        if below:
            cells=[(A,lambda p,c:c)]
        else:
            cells=[]
            for B,pos in split(A,lambda p,c:p+M-c):
                cells.append((B,(lambda p,c:p+M-c) if pos else (lambda p,c:0)))
        for B,f in cells:
            V=[(p,p,c,f(p,c)) for p,c in B]
            for j in range(2,len(V)):
                bounds.append(lower(8,L,[1,-half,-1],[V[0],V[j-1],V[j]]))
    return min(bounds)

def small(endpoints):
    X=[Q(i,1000) for i in endpoints]
    bins=list(zip(X,X[1:]))
    T=lower(8,L,[1],[(0,0),(1,1)])
    P={n:[pair(n,l,r) for l,r in bins] for n in [-1,0,1,5]}
    H=[single_low(l,r) for l,r in bins]
    S=lru_cache(None)(single)
    for i,(a,A) in enumerate(bins):
        for j,(b,B) in enumerate(bins[:i+1]):
            common=4*U*L-U
            SS=max(3*S(a+b),3*T-3*B**8)
            pairs=2*min(P[1][i]+P[5][j],P[5][i]+P[1][j])
            low=pairs+max(SS,T+2*min(H[:j+1]))
            high=max(pairs,2*(P[5][i]+P[0 if a>=Q(3,4) else -1][j]))+SS if a>=Q(7,10) else pairs+SS
            yield common+low,common+high,endpoints[i],endpoints[j]

BINS=[0,600,680,700,720,740,750,755,760,765,770,775,780,785,790,795,800,810,820,840,850,860,870,880,890,900,910,920,940,1000]

def middle():
    x=Q(617,1000)
    f=(1+4*((x+Q(1,4))**8-Q(1,4)**8)-3*x**8)/(1+x)**8
    require(U**7*f<1)
    H=Q(7,8)
    require(H**7/2>8*(Q(9,4)-2*H)**7+2*(U-H)**7)
    C=Q(33,25)
    D=Q(110409,100000)
    alpha=Q(105964,100000)
    require(D**7>=2 and Q(3**8)/(2*D+1)**7>Q(15,8))
    require(alpha**7>=Q(3,2) and Q(3,2)/(2-alpha)**7-1<C)
    R=Q(3,4)
    require(3*Q(9,10)**7-R**7-Q(4,5)**7>1)
    for w in (W,R):
        for mode in range(4):
            left=Q(9,10) if mode==1 else W
            right=Q(9,10) if mode==0 else Q(1)
            V=[]
            for u in (left,right):
                z=[w,Q(4,5),u,(3*u-w)/2][mode]
                y=U+w+z-3*u
                v=U-Q(3,4)*u
                V.append((0,u,z,v,max(0,v-y),max(2*U-3*u,y)))
            if mode<2:
                c=[3,-1,4,-4,-1]
                penalty=2*w**8
            else:
                c=[Q(15,8),0,4,-4,-1]
                penalty=(C+1)*w**8
            require(lower(8,0,c,V)>U+penalty+(U-w)**8, (w,mode))
    for w in (R,H):
        V=[(0,u,U-Q(3,4)*u,max(0,Q(9,4)*u-2*w),U+w/2-Q(3,2)*u) for u in (R,Q(1))]
        require(lower(8,0,[Q(15,8),4,-4,-1],V)>U+C*w**8+2*(U-w)**8)

if __name__=='__main__':
    middle()
    for low,high,a,b in small(BINS):
        require(low>0 and high>0, (a,b))
    print("Verified k = 8")
