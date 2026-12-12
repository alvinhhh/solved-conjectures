"""Exact interval proof for the two-variable quadratic on a >= 0, 1 <= b <= 7."""
from collections import Counter
from fractions import Fraction as R
from functools import lru_cache
import json
from math import factorial

def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)

scale=10**14
def lower(q):
    return R(q.numerator*scale//q.denominator,scale)

def upper(q):
    return -lower(-q)

@lru_cache(maxsize=None)
def exp_box(x):
    # Enclose exp(x/64) by the first 16 terms plus a geometric tail.
    check(0 <= x <= 50,x)
    p,q=x.numerator,x.denominator*64
    # Horner form for sum_{i=0}^{15} y^i/i!, y=p/q.
    num,den=1,1
    for i in range(15,0,-1):
        den*=q*i
        num=den+p*num
    lo=num*scale//den
    hi=lo+1+(2*scale+factorial(16)-1)//factorial(16)
    for _ in range(6):
        lo=lo*lo//scale
        hi=(hi*hi+scale-1)//scale
    return R(lo,scale),R(hi,scale)

@lru_cache(maxsize=None)
def ud(x):
    if x is None:
        return R(0),R(0),R(1),R(1)
    if not x:
        return R(1),R(1),R(1,2),R(1,2)
    if x>=50:
        l,r=R(0),R(1,scale)
    else:
        low,high=exp_box(x)
        check(low>1,x)
        l,r=lower(x/(high-1)),upper(x/(low-1))
    return l,r,lower(1+(l-1)/x),upper(1+(r-1)/x)

def good(z0,z1,b0,b1):
    # z=1/(1+a). None is the endpoint a=+infinity.
    a0=1/z1-1
    a1=1/z0-1 if z0 else None
    u0,u1,d0,_=ud(a0)
    v0,_,g0,_=ud(a0+b0)
    U=ud(a1)[0]
    _,V,_,G=ud(a1+b1 if a1 is not None else None)
    exp0=exp_box(b0)[0]
    D=(a0*exp0+(exp0-1)*u0)/(a0+b0)-1
    E=b0+v0-u1
    L=G*(b1+2*V-2*U)-1
    check(D>=0 and E>0 and d0>0 and g0>0 and b1+2*V-2*U>0, (a0,a1,b0,b1))
    linear=D+d0*E-20*L
    return linear>=0 or linear**2<4*E*(d0*D+20*g0)

def prove():
    check(50*scale < R(5,2)**50-1,'exponential tail')
    check(sum(R(7**i,factorial(i)) for i in range(22))>1+7*(1+20*7),'b cutoff')
    boxes=[(R(0),R(1),R(1),R(7),0)]
    leaves=Counter()
    while boxes:
        z0,z1,b0,b1,depth=boxes.pop()
        if good(z0,z1,b0,b1):
            leaves[depth]+=1
            continue
        check(depth<16,(z0,z1,b0,b1,depth))
        zmid,bmid=(z0+z1)/2,(b0+b1)/2
        for u,v in ((z0,zmid),(zmid,z1)):
            for r,s in ((b0,bmid),(bmid,b1)):
                boxes.append((u,v,r,s,depth+1))
    check(sum(R(n,4**d) for d,n in leaves.items())==1,'missing area')
    return dict(boxes=sum(leaves.values()),depth=max(leaves),by_depth=dict(sorted(leaves.items())))

if __name__=='__main__':
    print(json.dumps(prove(),sort_keys=True))
