"""Independent enclosure by automatic differentiation and interval subdivision."""
if not __debug__:
    raise RuntimeError("Run this checker without -O")
from fractions import Fraction
from functools import lru_cache
Q=10**38
def q(x):
    z=Fraction(x)*Q
    assert z.denominator==1
    return int(z)
class I:
    def __init__(a,l,r=None):a.l=l;a.r=l if r is None else r
    def __add__(a,b):return I(a.l+b.l,a.r+b.r)
    def __neg__(a):return I(-a.r,-a.l)
    def __sub__(a,b):return a+-b
    def __mul__(a,b):
        t=(a.l*b.l,a.l*b.r,a.r*b.l,a.r*b.r)
        return I(min(t)//Q,-(-max(t)//Q))
    def inv(a):
        assert a.l>0
        return I(Q*Q//a.r,-(-Q*Q//a.l))
    def __repr__(a):return str((a.l,a.r))
o=I(Q);t=I(2*Q);z=I(0)
@lru_cache(None)
def E(x):
    assert 0<=x<=128*Q
    w=I(x//128,-(-x//128))
    # exponential remainder <= 2/37! < 1/Q
    b=o
    for j in range(36,0,-1):
        b=o+w*b*I(Q//j,-(-Q//j))
    b=b+I(0,1)
    for _ in range(7):b=b*b
    return b
def data(x):
    h=(I(E(x.l).l,E(x.r).r)-o).inv()
    k=x.inv()
    return (o-k+h,k*k-h*(o+h),h*(o+h)*(o+t*h)-t*k*k*k)
# jets in order f,x,s,xx,xs,ss
def prod(a,b):
    f,x,s,u,v,w=a;g,y,r,h,i,j=b
    return (f*g,f*y+x*g,f*r+s*g,f*h+t*x*y+u*g,f*i+x*r+s*y+v*g,f*j+t*s*r+w*g)
def add(*a):return tuple(sum(k,z) for k in zip(*a))
def scale(c,a):return tuple(c*k for k in a)
def logarithmic(f,x,s,u,v,w):
    return f,f*x,f*s,f*(x*x+u),f*(x*s+v),f*(s*s+w)
@lru_cache(None)
def F(x):return (E(x)-o)*I(x).inv() if x else o
@lru_cache(None)
def R(x,s):
    if x<10*Q:return F(x+s)*F(x).inv()
    return E(s)*I(x)*I(x+s).inv()*(o-E(x+s).inv())*(o-E(x).inv()).inv()
def jet(x,s,c):
    y=x+s
    d,p,m=data(x);g,h,k=data(y)
    u=logarithmic(I(F(x.l).l,F(x.r).r).inv(),-d,z,-p,z,z)
    v=logarithmic(I(F(y.l).l,F(y.r).r).inv(),-g,-g,-h,-h,-h)
    r=I(R(x.l,s.l).l,R(x.r,s.r).r)
    plus=logarithmic(r,g-d,g,h-p,h,h)
    minus=logarithmic(r.inv(),d-g,-g,p-h,-h,-h)
    S=(s,z,o,z,z,z)
    one=(o,z,z,z,z,z)
    N=add(one,plus,prod((d,p,z,m,z,z),add(S,scale(t,v))))
    D=add(prod((g,h,h,k,k,k),add(S,scale(-t,u))),scale(-o,one),scale(-o,minus))
    return add(N,scale(-c,D)),D[0]
A,B,C,H=map(q,['6','6.75','2.65','2.9'])
X,Y=map(q,['6.329766277200386302418286227294','2.765400450674146138703641622835'])
c0=q('10.663648278537377689')
lo,_=jet(I(X),I(Y),I(c0))
hi,_=jet(I(X),I(Y),I(c0+Q//10**18))
support=lo[0]+lo[1]*I(A-X,B-X)+lo[2]*I(C-Y,H-Y)
print('interval endpoints scaled by',Q,'\nL, Lx, Ls at low c',lo[:3],'\nsupport',support,'L at high c',hi[0])
assert support.l>0>hi[0].r
def split(a,b,l,r):
    if b-a>=r-l:
        m=(a+b)//2
        assert a<m<b
        return (a,m,l,r),(m,b,l,r)
    m=(l+r)//2
    assert l<m<r
    return (a,b,l,m),(a,b,m,r)
def convex():
    stack=[(A,B,C,H)]
    count=0; lower=[100*Q]*3
    while stack:
        a,b,l,r=stack.pop()
        (_,_,_,xx,xs,ss),D=jet(I(a,b),I(l,r),I(q('10.66'),q('10.664')))
        bounds=[D.l,xx.l,(xx*ss-xs*xs).l]
        if min(bounds)>0:
            count+=1;lower=list(map(min,lower,bounds))
        else:stack.extend(split(a,b,l,r))
    print('Hessian leaves',count,'minima D, xx, det',lower)
convex()
@lru_cache(None)
def dval(x):return o-I(x).inv()+(E(x)-o).inv() if x else I(Q//2)
@lru_cache(None)
def U(x):return F(x).inv()
def outside():
    upper=96*Q
    c=I(q('10.664'))
    stack=[(0,A,Q,7*Q),(B,upper,Q,7*Q),(A,B,Q,C),(A,B,H,7*Q),(upper,None,Q,7*Q)]
    accepted=0;minimum=100*Q
    while stack:
        a,b,l,r=stack.pop()
        if b is None:
            u=v=z; g=o; large=E(r)
        else:
            u=U(b);v=U(b+r);g=dval(b+r);large=R(b,r)
        bottom=I(r)-t*u
        bound=o+R(a,l)+dval(a)*(I(l)+t*v)-c*(g*I(max(bottom.r,0))-o-large.inv())
        if bound.l<=0 and b is not None and a>=Q and max(b-a,r-l)<=Q//4:
            mid=(a+b)//2; cen=(l+r)//2
            center=jet(I(mid),I(cen),c)[0][0]
            _,fx,fs,*_=jet(I(a,b),I(l,r),c)[0]
            bound=center+fx*I(a-mid,b-mid)+fs*I(l-cen,r-cen)
        if bound.l>0:
            accepted+=1;minimum=min(minimum,bound.l)
        elif b is None:
            m=(l+r)//2
            assert l<m<r
            stack.extend([(a,b,l,m),(a,b,m,r)])
        else:stack.extend(split(a,b,l,r))
    print('exterior leaves',accepted,'min L lower bound',minimum)
outside()
