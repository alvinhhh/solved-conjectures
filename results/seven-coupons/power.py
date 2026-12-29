"""Rational one-variable checks for a common partition from draw 13."""
from fractions import Fraction as Q
from math import lcm
from functools import lru_cache


def require(condition, detail="certificate check failed"):
    if not condition:
        raise ArithmeticError(detail)


N = 13
U = Q(7,4)
W, M, B = map(Q, ('.800', '1.132', '.950'))
one, zero = (Q(0), Q(1)), (Q(0), Q(0))
X = (Q(1), Q(0))

def const(b):
    return (Q(0), Q(b))

def val(f,x):
    return f[0]*x + f[1]

def cuts(l,r,groups):
    # Each group is a list of affine bases compared with one another.
    points = {l,r}
    for group in groups:
        for a,b in group:
            for d,e in group:
                if a != d:
                    x = Q(e-b,a-d)
                    if l < x < r:
                        points.add(x)
    pts = sorted(points)
    return zip(pts,pts[1:])

def lower(terms,L,R,slope=0):
    # Lower bound for sum c*(ax+b)^N - slope*(x-1).
    require(L < R)
    d = lcm(*[Q(x).denominator for c,f in terms for x in f])
    h = lcm(Q(slope).denominator,*[Q(c).denominator for c,f in terms])
    grid = lcm(L.denominator,R.denominator) * 2**16
    T = [(int(c*h),int(a*d),int(b*d)*grid) for c,(a,b) in terms]
    scale = h*(d*grid)**N
    lin = int(slope*h)*((d*grid)**N//grid)
    i,j = int(grid*L),int(grid*R)
    require(all(min(a*i+b,a*j+b)>=0 for _,a,b in T))
    def exact(x):
        return lin*(grid-x) + sum(c*(a*x+b)**N for c,a,b in T)
    best = answer = min(exact(i),exact(j))
    stack = [(i,j)]
    while stack:
        i,j = stack.pop()
        m = (i+j)//2
        best = min(best,exact(m))
        vi,vj = lin*(grid-i),lin*(grid-j)
        for c,a,b in T:
            if c<0:
                vi += c*(a*i+b)**N
                vj += c*(a*j+b)**N
            else:
                y = a*m+b
                t = c*y**(N-1)
                vi += t*(y+N*a*(i-m))
                vj += t*(y+N*a*(j-m))
        bound = min(vi,vj)
        if j-i<=1 or bound>=best-scale//100000:
            answer = min(answer,bound)
        else:
            stack.extend(((i,m),(m,j)))
    return Q(answer,scale)

@lru_cache(None)
def pair(lo,hi,cap,first,slope,cap2):
    tails = [[(Q(m,2*m-2),0),(1,-lo*Q(m-2,m))] for m in ([3,4,5] if first else [3])]
    if cap2<Q('.6'): tails.insert(0,[(Q(1,2),cap2/2),(1,cap2-lo)])
    for g in (tails[1:] if cap2<Q(".6") else ()):
        g.extend(tails[0])
    if cap2==cap:
        if hi<Q('.70'): return Q(50)
        lo=max(lo,Q('.70'))
        for g in tails: g.append((1,hi-Q('1.4')))
    T = (Q(1,2),cap/2)
    T2=(Q(1,2),cap2/2)
    cost = [const(lo),const(hi),const(cap),const(cap2),X,T,T2]
    groups = tails+[cost,[X,const(2*hi),const(2*lo),const(Q('.90')),const(Q('.85'))]]
    for c0 in [const(lo),const(hi),X,T,T2]:
        a,b=c0
        for aff in [(3*a-2,3*b),(2*a-1,2*b),(1-2*a,2*cap-2*b),(-a,2*cap-b)]:
            groups.append([zero,aff])
    minima = []
    for l,r in cuts(lo,M,groups):
        x = (l+r)/2
        key = lambda f: val(f,x)
        ts = [(1,X)] + [(-1,min(g,key=key)) for g in tails]
        branches=[]
        if x<=cap or (Q('.6')<cap2<cap and x<Q('.85')):
            branches.append([(Q(-3 if cap2<Q(".6") else -5,2),X)])
        for d in {const(lo),min(X,const(hi),key=key),T,T2} if not branches else () :
            if not lo<=key(d)<=min(x,hi):
                continue
            branch=[(Q(-1,2),d)]
            for k in ((cap,) if cap2<Q(".6") else (cap,cap2)):
                z=min(const(k),max(zero,(2*d[0]-1,2*d[1]),key=key),key=key)
                q=min(d,(1-d[0]+z[0],z[1]-d[1]),key=key)
                branch.extend([(-1,q),(Q(1,2),z)])
            if cap2==cap and x>=Q('.90'):
                a,b=d
                if key(d)<=key(T):
                    u=(2*a-1,2*b)
                    v=(3*a-2,3*b)
                else:
                    u=(1-2*a,2*cap-2*b)
                    v=(-a,2*cap-b)
                branch.extend([(1,max(zero,u,key=key)),(Q(-1,2),max(zero,v,key=key))])
            branches.append(branch)
        require(branches)
        for branch in branches:
            minima.append(lower(ts+branch,l,r,slope))
    return min(minima)

def single(alo,blo,bhi,slope):
    vals = []
    for l,r,p in [(Q(0),Q(1),X),(Q(1),M,one)]:
        a,b = p
        g = [const(bhi),(-a/3,(2*U-b)/3),(-a,2*U-min(alo,1)-blo-b)]
        for i,j in cuts(l,r,[g]):
            f = min(g,key=lambda z: val(z,(i+j)/2))
            vals.append(lower([(1,X),(-1,f)],i,j,slope))
    return min(vals)

def weak():
    require(2*(Q('1.4')/Q('1.55'))**12<1)
    require(2*(1-Q('.108')/(M+Q('.754')))**12<1)
    require(4*(Q('1.6')/Q('1.7'))**11 < Q('2.5'))
    require(2*(M/(Q('.73')+M/2))**12<1)
    require(2*(1-(Q('.73')-M/2)/M)**12<1)
    require(M**N > 5)
    for v in (U, Q('1.90')):
        for x in (Q(1), M):
            require(x*(x-1) + (v-x)*(v-x-1) < 0)
    results = []
    for al,ah,slope in [(Q(0),Q('.85'),13),(Q('.85'),Q('.90'),13),(Q('.90'),Q('.935'),13),(Q('.935'),Q('.95'),Q('12.7')),(Q('.95'),Q('.965'),Q('12.4')),(Q('.965'),Q('.98'),Q('12.1')),(Q('.98'),Q('.99'),Q('11.7')),(Q('.99'),Q('1'),Q('11.3')),(Q(1),Q('1.01'),Q('11.3')),(Q('1.01'),Q('1.02'),Q('10.9')),(Q('1.02'),Q('1.03'),Q('10.95')),(Q('1.03'),Q('1.04'),Q('10.6')),(Q('1.04'),M,Q('10.6'))]:
        bs = [Q(0),Q('.79'),Q('.83'),Q('.86'),Q('.87'),Q('.88'),Q('.90'),Q('.925'),B]
        for bl,bh in zip(bs,bs[1:]):
            lo = max(al,bl)
            if lo>ah: continue
            bh = min(bh,Q('1.9')-lo)
            if bh<=bl or lo>=min(ah,Q("1.9")-bl): continue
            H2=min(W,U-lo)
            require(Q('.71')<=H2<=W)
            J = single(lo,bl,bh,slope)
            values=[]
            for cp,cq in [(W,Q('.432')),(Q('.432'),H2),(Q('.70'),M/2),(M/2,Q('.70'))]:
                P=pair(lo,min(ah,Q("1.9")-bl),W,True,slope,cp)
                Q2=pair(bl,bh,max(H2,Q('.754')) if cq==Q('.70') else H2,False,slope,cq)
                values.append(2*P+2*Q2+3*J)
            results.extend(values)
            if min(values)<Q("5.01"): print(int(1000*al),int(1000*bl),*[int(v*10000) for v in values])
    require(min(results)>Q("5.00135"))
    print('weak minimum times 10^6 rounded down',int(min(results)*10**6))


if __name__ == '__main__':
    weak()
