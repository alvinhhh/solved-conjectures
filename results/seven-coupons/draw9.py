"""Integer and rational certificates for the drawn-triple problem."""
from fractions import Fraction as Q
from math import lcm
from itertools import combinations
from functools import lru_cache


def require(condition, detail="certificate check failed"):
    if not condition:
        raise ArithmeticError(detail)


U=Q(156834,100000)
L=Q(61,20)
W=Q(2,3)
M=Q(3,4)
H=Q(22,25)
C=Q(7,5)
coef=Q(15,8)
half=Q(1,2)

def optimum():
    lo,hi=Q(629494438744528,10**15),Q(629494438744529,10**15)
    def derivative(x):
        return 3*((x+Q(1,4))**8-x**8)-(1-Q(1,4)**8)
    require(derivative(lo)<0<derivative(hi))
    def enclosure(x,y):
        return 1-(1+4*((x+Q(1,4))**9-Q(1,4)**9)-3*y**9)/(1+y)**9
    require(Q(972680860279,10**12)<enclosure(hi,lo))
    require(enclosure(lo,hi)<Q(972680860280,10**12))

def constants():
    x=Q(63,100)
    f=(1+4*((x+Q(1,4))**9-Q(1,4)**9)-3*x**9)/(1+x)**9
    require(U**8*f<=1 and Q(3,2)<U<Q(7,4))
    require(H**8/2>3*(U-H)**8+8*(Q(9,4)-2*H)**8)
    require(2*Q(19,20)**8-M**8>1)
    A=Q(1053,1000)
    D=Q(10906,10000)
    require(A**8>Q(3,2) and A<2 and Q(3,2)/(2-A)**8-1<C)
    require(D**8>2 and Q(3**9)/(2*D+1)**8>coef)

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

def small():
    breaks=[0,136,140,144,*range(146,165),166,168,172,180,200]
    X=[Q(b,200) for b in breaks]
    require(X[0]==0 and X[-1]==1 and all(l<r for l,r in zip(X,X[1:])))
    @lru_cache(None)
    def S(a): return single(9,L,U,a)
    T=[[pair(9,L,n,l,r) for l,r in zip(X,X[1:])] for n in [1,5]]
    margin=min(4*U*L-U+2*P+2*R+3*S(X[i]+X[h])
               for i,P in enumerate(T[0]) for h,R in enumerate(T[1]))
    require(margin>Q(4,1000))

def middle():
    for z in (W,M):
        # T = alpha (u-z). Each of the two bounds uses both endpoints.
        for alpha,early in [(0,True),(1,True),(1,False),(Q(3,2),False)]:
            V=[]
            for u in (W,Q(19,20) if early else Q(1)):
                T=alpha*(u-z)
                y=U+2*z-3*u+T
                v=U-Q(3,4)*u
                V.append((0,u,v,v-y,U-2*z+y,z+T))
            weights=[3,4,-4,-1,-1] if early else [coef,4,-4,-1,0]
            cost=(2 if early else C+1)*z**9+(U-z)**9
            require(lower(9,0,weights,V)>U+cost+Q(2,100))
    for z in (M,H):
        V=[(0,u,U-Q(3,4)*u,max(0,Q(9,4)*u-2*z),U+z/2-Q(3,2)*u)
           for u in (M,Q(1))]
        require(lower(9,0,[coef,4,-4,-1],V)>U+C*z**9+2*(U-z)**9)

if __name__=='__main__':
    optimum()
    constants()
    middle()
    small()
    print("Verified k = 9. Middle [2/3, 3/4] margin > .02. Small margin > .004.")
