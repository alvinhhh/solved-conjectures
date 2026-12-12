"""Uniform-increment dimension bound. Integer endpoints, independent of the float search."""
from collections import Counter
from functools import lru_cache
from math import factorial
import json

S = 10**36
N = 1166903

def check(ok, error):
    if not ok:
        raise ArithmeticError(error)

class I:
    """Closed interval with integer endpoints in units of 1/S."""
    __slots__ = ('l','h')
    def __init__(self,l,h=None):
        self.l = l
        self.h = l if h is None else h
        check(self.l <= self.h, (self.l, self.h))
    def __add__(self,y):
        return I(self.l+y.l, self.h+y.h)
    def __sub__(self,y):
        return I(self.l-y.h,self.h-y.l)
    def __neg__(self):
        return I(-self.h,-self.l)
    def __mul__(self,y):
        if isinstance(y,int):
            return I(self.l*y, self.h*y) if y>=0 else I(self.h*y, self.l*y)
        a,b,c,d = self.l*y.l, self.l*y.h, self.h*y.l, self.h*y.h
        return I(min(a,b,c,d)//S, -(-max(a,b,c,d)//S))
    __rmul__ = __mul__
    def __truediv__(self,n):
        if isinstance(n,int):
            check(n>0,n)
            return I(self.l//n,-(-self.h//n))
        check(n.l>0,'interval divisor')
        return I(self.l*S//(n.h if self.l>=0 else n.l),
                -((-self.h*S)//(n.l if self.h>=0 else n.h)))
    def sq(self):
        return I((0 if self.l<=0<=self.h else min(self.l**2,self.h**2))//S,
                  -(-max(self.l**2,self.h**2)//S))

one = I(S)
half = one/2
R = (43*one)/100
C = (31*one)/115
R2 = R.sq()
FACTOR = (one+R).sq()
K = 40

@lru_cache(maxsize=32768)
def exp_box(x):
    check(0 <= x <= 75*S, x)
    # x/(128 S) < 1. Bound the tail by twice the first omitted 1/j!.
    l=h=S
    for j in range(32,0,-1):
        den = S*128*j
        l = S + x*l//den
        h = S - (-x*h//den)
    h -= (-2*S)//factorial(33)
    for _ in range(7):
        l,h = l*l//S,-(-h*h//S)
    return I(l,h)

@lru_cache(maxsize=32768)
def functions(x):
    """u, d and d' at x/S. None denotes +infinity."""
    if x is None:
        return I(0),one,I(0)
    if x == 0:
        return one,half,one/12
    X=I(x)
    u=X/(exp_box(x)-one)
    d=one+(u-one)/X
    dp=(one-u*(X+u))/X/X
    return u,d,dp

def plus(x,b):
    return None if x is None else x+b

@lru_cache(maxsize=32768)
def point(a,b):
    """Values of p, e, U-v, E in the manuscript."""
    U,g,_=functions(a)
    v,h,_=functions(plus(a,b))
    if a is None:
        p=(N*one)/(N*one+exp_box(b))
    elif not a+b:
        p=(N*one)/(one*(N+1))
    else:
        x=I(a+b)
        eb=exp_box(b)
        p=(N*x)/(N*x+I(a)*eb+(eb-one)*U)
    return p,h-g,U-v,I(b)-(U-v)

def box(a,A,b,B):
    U0,g0,f0=functions(a)
    U1,g1,f1=functions(A)
    v0,h0,j0=functions(plus(a,b))
    v1,h1,j1=functions(plus(A,B))
    U,g,f=I(U1.l,U0.h),I(g0.l,g1.h),I(f1.l,f0.h)
    v,h,j=I(v1.l,v0.h),I(h0.l,h1.h),I(j1.l,j0.h)
    p1,_,_,E1=point(A,B)
    p0,_,_,E0=point(a,b)
    _,e0,w0,_=point(A,b)
    _,e1,w1,_=point(a,B)
    p,e,w,E=I(p1.l,p0.h),I(e0.l,e1.h),I(w0.l,w1.h),I(E0.l,E1.h)
    return U,g,f,v,h,j,p,e,w,E

def value(data):
    U,g,_,v,h,_,p,e,w,E=data
    beta=p*FACTOR-R2
    Z=C-p*e-(p*E+U*beta)/K
    return one+p*h*w+U*(g+p*e)*beta-p*(one-p)*e*E-(K//4)*Z.sq()

def slope(data,da):
    U,g,f,v,h,j,p,e,w,E=data
    # a is the slow rate, b the gap. The fast rate a+b changes in either case.
    du=-U*g if da else I(0)
    dg=f if da else I(0)
    dw=du+v*h
    dE=-dw if da else one-dw
    dp=-p*(one-p)*(e if da else h)
    de=j-dg
    t=U*(p*FACTOR-R2)
    dt=du*(p*FACTOR-R2)+U*dp*FACTOR
    y=p*e
    dy=dp*e+p*de
    z=C-y-(p*E+t)/K
    dz=-dy-(dp*E+p*dE+dt)/K
    return ((dp*h+p*j)*w + p*h*dw + dt*(g+y)+t*(dg+dy)
            +dp*y*E-(one-p)*(dy*E+y*dE)-(K//2)*z*dz)

def lower(a,A,b,B):
    data=box(a,A,b,B)
    natural=value(data).l
    if natural>0 or A is None or A-a>S or B-b>S:
        return natural,'box'
    da,db=slope(data,True),slope(data,False)
    x=a if da.l>=0 else A if da.h<=0 else (a+A)//2
    y=b if db.l>=0 else B if db.h<=0 else (b+B)//2
    bound=value(box(x,x,y,y))+da*I(a-x,A-x)+db*I(b-y,B-y)
    return bound.l,'derivative'

def prove():
    check(K==40 and one.l//2+C.l>28*S//K,'quadratic')
    check(R2.h<=186*S//1000 and FACTOR.h<3*S and C.h<=27*S//100 and C.l>S//4,'multiplier')
    check(exp_box(25*S).l > 70_000_000_000*S, 'tail')
    check(90*N*25**2 < 70_000_000_000-1, 'tail cut')
    check((one-I(186*S//1000)-one/180-(K//4)*(I(27*S//100)+I(186*S//1000)/K).sq()).l>0,'tail slack')
    # a ranges up to +infinity. A=None is a single strip with monotone bounds.
    todo=[(0,50*S,0,25*S,0),(50*S,None,0,25*S,0)]
    counts=Counter()
    maximum=0
    smallest=S
    near=None
    while todo:
        a,A,b,B,i=todo.pop()
        bound,method=lower(a,A,b,B)
        if bound>0:
            counts[method]+=1
            maximum=max(maximum,i)
            if bound<smallest:
                smallest=bound
                near=(a,A,b,B)
            continue
        check(i<90,(a,A,b,B,i,bound))
        if A is not None and (A-a) >= (B-b):
            mid=(A+a)//2
            todo.extend([(a,mid,b,B,i+1),(mid,A,b,B,i+1)])
        else:
            mid=(b+B)//2
            todo.extend([(a,A,b,mid,i+1),(a,A,mid,B,i+1)])
    return dict(N=N,regions=dict(counts),depth=maximum,
                lowerNumerator=smallest,denominator=S,near=near,
                r='43/100',c='31/115',K=K)

if __name__=='__main__':
    print(json.dumps(prove(),sort_keys=True))
