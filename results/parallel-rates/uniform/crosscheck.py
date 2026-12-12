"""A second certificate. Approximate three positive integrals with rational
bounds, and enclose the coefficients of the quadratic in the free parameter.
Use midpoint-radius arithmetic and differentiation by the product rule.
"""
from functools import lru_cache
from collections import Counter
from math import factorial
import json
from fractions import Fraction as F

Q=1<<124
N=1_166_903
K=36
C=F(2847,10000)
R=F(43,100)

def require(b,k):
    if not b:
        raise ValueError(k)

def ceil(x,y):
    return -((-x)//y)

class Ball:
    __slots__=('c','r')
    def __init__(self,c,r=0):
        self.c=c
        self.r=r
    def __add__(self,t):
        return Ball(self.c+t.c,self.r+t.r)
    def __sub__(self,t):
        return Ball(self.c-t.c,self.r+t.r)
    def __neg__(self):
        return Ball(-self.c,self.r)
    def __mul__(self,t):
        c,s=divmod(self.c*t.c,Q)
        return Ball(c,ceil(s+self.r*abs(t.c)+t.r*abs(self.c)+self.r*t.r,Q))
    def __truediv__(self,d):
        c,s=divmod(self.c,d)
        return Ball(c,ceil(s+self.r,d))
    def lower(self):
        return self.c-self.r
    def upper(self):
        return self.c+self.r

def hull(l,u):
    require(l<=u,'hull')
    return Ball((l+u)//2,(u-l+1)//2)

def const(t):
    f=F(t)*Q
    return hull(f.__floor__(),f.__ceil__())

zero=Ball(0)
one=Ball(Q)

class Jet:
    __slots__=('x','a','b')
    def __init__(self,x,a=zero,b=zero):
        self.x=x
        self.a=a
        self.b=b
    def __add__(self,t):
        return Jet(self.x+t.x,self.a+t.a,self.b+t.b)
    def __sub__(self,t):
        return Jet(self.x-t.x,self.a-t.a,self.b-t.b)
    def __mul__(self,t):
        return Jet(self.x*t.x,self.a*t.x+self.x*t.a,self.b*t.x+self.x*t.b)
    def __truediv__(self,d):
        return Jet(self.x/d,self.a/d,self.b/d)

@lru_cache(maxsize=32768)
def moments(q):
    # J_j(q)=integral s^j exp(q*s) ds for s from zero to one, j=0,1,2.
    require(0<=q<=57,q)
    v=q.numerator
    den=q.denominator
    l=h=Q
    a=b=c=0
    A=B=D=1
    for i in range(280):
        a+=l//(i+1)
        b+=l//(i+2)
        c+=l//(i+3)
        A+=ceil(h,i+1)
        B+=ceil(h,i+2)
        D+=ceil(h,i+3)
        l=l*v//(den*(i+1))
        h=ceil(h*v,den*(i+1))
    # Each upper sum started with one unit as a uniform tail bound.
    return (a,A), (Q*Q//A,ceil(Q*Q,a)), (b*Q//A,ceil(B*Q,a)), (c*Q//A,ceil(D*Q,a))

def field(l,h):
    # J1/J0 and J2/J0 are increasing by covariance. The derivative
    # of J1/J0 is J2/J0 - (J1/J0)^2, with no cancellation at zero.
    lm= moments(l)
    hm= moments(h)
    w=hull(hm[1][0],lm[1][1])
    d=hull(lm[2][0],hm[2][1])
    f=hull(lm[3][0],hm[3][1])-d*d
    return w,d,f

def weight(a,b):
    l,r=moments(a)[0]
    x,y=moments(a+b)[0]
    return N*l*Q//(N*l+y),ceil(N*r*Q,N*r+x)

def evaluate(a,A,b,B,grad):
    u,g,g1=field(a,A)
    v,h,h1=field(a+b,A+B)
    p=hull(weight(A,B)[0],weight(a,b)[1])
    w=hull((b*Q).__floor__(),(B*Q).__ceil__())
    O=one
    r=const(R)
    c=const(C)
    if grad:
        dp=p*(one-p)
        p=Jet(p,dp*(g-h),-dp*h)
        u=Jet(u,-u*g)
        v=Jet(v,-v*h,-v*h)
        g=Jet(g,g1)
        h=Jet(h,h1,h1)
        w=Jet(w,zero,one)
        O,r,c=Jet(one),Jet(r),Jet(c)
    D=w+v-u
    t=g+c
    X=u*(O+r+r)
    Y=u*r*r
    # Evaluate the quadratic's constant and linear coefficients.
    constant=(O-p)*(O-t*Y)+p*(O+h*(u-v)+(t-h)*D+t*X)
    linear=(O-p)*(Y/K-c)+p*(h-t-(X+D)/K)
    return constant-(linear*linear*(Jet(const(K//4)) if grad else const(K//4)))

def verify(a,A,b,B):
    floor=evaluate(a,A,b,B,False).lower()
    if floor>0:
        return floor,'constant'
    if A-a>1 or B-b>1:
        return 0,'split'
    y=evaluate(a,A,b,B,True)
    mid=(a+A)/2
    center=(b+B)/2
    # If the derivative has constant sign, use the endpoint giving the lower value.
    def choose(l,u,m,d):
        if d.lower()>=0:return l,0
        if d.upper()<=0:return u,0
        return m,ceil((u-m).numerator*(abs(d.c)+d.r),(u-m).denominator)
    x,axe=choose(a,A,mid,y.a)
    z,aze=choose(b,B,center,y.b)
    k=evaluate(x,x,z,z,False)
    return k.lower()-axe-aze,'jet'

def audit():
    require(2*Q*57**280<factorial(280),'integral series tail')
    require(K%4==0,'coefficient')
    require(F(1,2)+C>=F(28,K),'multiplier')
    require(sum(F(18**i,factorial(i)) for i in range(58))>60_000_000,'18 endpoint')
    require(sum(F(25**i,factorial(i)) for i in range(80))>70_000_000_000,'25 endpoint')
    require(90*N*625<70_000_000_000-1,'large separation')
    require(1-R**2-F(1,180)-K*(C+R**2/K)**2/4>0,'large separation slack')
    require(1-F(1,1000)-F(25,128)-K*F(29,100)**2/4>0,'large rates')
    rows=[(F(0),F(32),F(0),F(25),0)]
    counts=Counter()
    depth=0
    minlow=Q
    while rows:
        a,A,b,B,i=rows.pop()
        low,method=verify(a,A,b,B)
        if low>0:
            counts[method]+=1
            minlow=min(minlow,low)
            depth=max(depth,i)
            continue
        require(i<80,(a,A,b,B,low))
        if A-a > (B-b)*F(7,9):
            m=(a+A)/2
            rows.extend(((a,m,b,B,i+1),(m,A,b,B,i+1)))
        else:
            m=(b+B)/2
            rows.extend(((a,A,b,m,i+1),(a,A,m,B,i+1)))
    return dict(N=N,K=K,r=str(R),c=str(C),regions=dict(counts),depth=depth,denominator=Q,
                lowerNumerator=minlow,uniqueMoments=moments.cache_info().misses)

if __name__=='__main__':
    print(json.dumps(audit(),sort_keys=True))
