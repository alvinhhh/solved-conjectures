"""Integer and rational certificates for the drawn-triple problem."""
from fractions import Fraction as Q
from math import lcm
from itertools import combinations
from functools import lru_cache


def require(condition, detail="certificate check failed"):
    if not condition:
        raise ArithmeticError(detail)


def root(r,n):
    N=2**25
    a,b=0,2*N
    require(0<=r<=2**n)
    while b-a>1:
        m=(a+b)//2
        if m**n*r.denominator<=r.numerator*N**n: a=m
        else: b=m
    return Q(a,N)

def upper(r,n): return root(r,n)+Q(1,2**25)

def normalize(k):
    t=k-1
    l,r=Q(0),Q(1)
    for _ in range(20):
        x=(l+r)/2
        if 3*((x+Q(1,4))**t-x**t)>1-Q(1,4)**t: r=x
        else: l=x
    f=(1+4*((x+Q(1,4))**k-Q(1,4)**k)-3*x**k)/(1+x)**k
    U=root(1/f,t)
    require(U**t*f<=1 and Q(3,2)<U<Q(7,4))
    return U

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

W=Q(7,10)
half=Q(1,2)
def cells(poly,n):
    for A,large in split(poly,lambda p,d:2*d-p):
        if not large:
            yield A,None
            continue
        def extend(B,caps):
            if len(caps)==5:
                yield B,caps
                return
            z=W if len(caps)<n else half
            for C,sat in split(B,lambda p,d:2*d-p-z):
                cap=(lambda p,d,z=z:z) if sat else (lambda p,d:2*d-p)
                def left(p,d,caps=caps):
                    return 2*d-sum(f(p,d) for f in caps)
                for D,enough in split(C,lambda p,d:left(p,d)-cap(p,d)):
                    if enough:
                        yield from extend(D,caps+[cap])
                    else:
                        yield D,caps+[left]+[lambda p,d:0]*(4-len(caps))
        yield from extend(A,[])

def pair(k,L,n,l,r):
    poly=[(l,l),(Q(1),l),(Q(1),r),(r,r)]
    bounds=[]
    for A,caps in cells(poly,n):
        if caps is None:
            coeff=[1,-Q(11,2)]
            V=[(p,p,d) for p,d in A]
        else:
            coeff=[1,-half]+[-1,half]*5
            V=[(p,p,d,*(x for f in caps for x in (p-d+f(p,d),f(p,d)))) for p,d in A]
        for j in range(2,len(V)):
            bounds.append(lower(k,L,coeff,[V[0],V[j-1],V[j]]))
    return min(bounds)

def single(k,L,U,a):
    low=4*U-6
    cut=max(low,min(Q(1),2*U-Q(3,2)*a))
    end=max(cut,min(Q(1),2*U-a))
    bounds=[]
    for l,r,f in [(low,cut,lambda p:(2*U-p)/3),(cut,end,lambda p:2*U-a-p),(end,Q(1),lambda p:0)]:
        if l<r: bounds.append(lower(k,L,[1,-1],[(p,p,f(p)) for p in (l,r)]))
    return min(bounds)

def small(k,j,breaks):
    U=normalize(k)
    D=upper(Q(2),k-1)
    L=k*(4*U/(j*D+7-j))**(k-1)
    X=[Q(b,100) for b in breaks]
    @lru_cache(None)
    def S(a): return single(k,L,U,a)
    T=[[pair(k,L,n,l,r) for l,r in zip(X,X[1:])] for n in [1,5]]
    return min((4*U*L-U+2*P+2*Qv+3*S(X[i]+X[h]),breaks[i],breaks[h])
               for i,P in enumerate(T[0]) for h,Qv in enumerate(T[1]))

def middle(k):
    U=normalize(k)
    t=k-1
    C=Q(7,5)
    H=Q(22,25)
    M=Q(3,4)
    require(H**t/2>3*(U-H)**t+8*(Q(9,4)-2*H)**t)
    for n in [k,t]:
        A=upper(Q(3,2),n-1)
        require(A<2 and Q(3,2)/(2-A)**(n-1)-1<C)
    coef=Q(3**k)/(2*upper(Q(2),t)+1)**t
    limit=upper((1+C*M**t)*(2*upper(Q(2),t-1)+1)**(t-1)/3**t,t)
    require(M<limit<1)
    for z in (W,M):
        for h in (1,2):
            V=[]
            for u in (W,limit):
                y=U-z-3*(u-z)/h
                V.append((0,u,U-Q(3,4)*u,U-Q(3,4)*u-y,U-2*z+y))
            require(lower(k,0,[coef,4,-4,-1],V)>U+(C+1)*z**k+(U-z)**k)
    for z in (M,H):
        V=[(0,u,U-Q(3,4)*u,Q(9,4)*u-2*z,U+z/2-Q(3,2)*u) for u in (M,Q(1))]
        # positive part at the lower endpoint when extrapolating in z
        V=[(a,b,c,max(0,d),e) for a,b,c,d,e in V]
        require(lower(k,0,[coef,4,-4,-1],V)>U+C*z**k+2*(U-z)**k)

if __name__=='__main__':
    for k in [10,11,12]:
        middle(k)
        bound,i,h=small(k,3,[0,70,74,76,77,78,79,80,81,82,84,86,90,100])
        require(bound>0, (k,i,h))
        print("Verified k =",k)
