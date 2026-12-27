"""Exact rational certificates for seven coupons, drawn triples."""
from fractions import Fraction as Q


def require(condition, detail="certificate check failed"):
    if not condition:
        raise ArithmeticError(detail)


def root(r,n):
    # Lower dyadic bound. Inputs below have nth root in [0,2].
    N=2**30
    a,b=0,2*N
    require(0<=r<=2**n)
    y=r.numerator*N**n
    while b-a>1:
        m=(a+b)//2
        if m**n*r.denominator<=y: a=m
        else: b=m
    return Q(a,N)

def normalize(k):
    t=k-1
    l,r=Q(0),Q(1)
    for _ in range(26):
        x=(l+r)/2
        if 3*((x+Q(1,4))**t-x**t)>1-Q(1,4)**t: r=x
        else: l=x
    F=(1+4*((x+Q(1,4))**k-Q(1,4)**k)-3*x**k)/(1+x)**k
    U=root(1/F,t)
    require(U**t*F<=1 and Q(3,2)<U<Q(7,4))
    return U

# Bound sum c*(a*p+b)_+^k - slope*p using tangents for c>0,
# chords for c<0. Scale inputs once, using integer arithmetic.
def lower(k,slope,terms,l,r):
    from math import lcm
    N=2**17
    den=lcm(*(Q(x).denominator for c,a,b in terms for x in (a,b)))
    d=lcm(Q(slope).denominator,*(Q(c).denominator for c,a,b in terms))
    ts=[(int(c*d),int(a*den),int(b*den)*N) for c,a,b in terms]
    scale=(N*den)**k*d
    s=int(slope*d)*(N*den)**k//N
    def cost(x):
        return sum(c*max(0,a*x+b)**k for c,a,b in ts)-s*x
    L,R=int(l*N),-int(-Q(r)*N//1)
    best=min(cost(L),cost(R))
    stack=[(L,R)]
    answer=best
    while stack:
        i,j=stack.pop()
        m=(i+j)//2
        v=cost(m)
        best=min(best,v)
        vi,vj=-s*i,-s*j
        for c,a,b in ts:
            if c<0:
                vi+=c*max(0,a*i+b)**k
                vj+=c*max(0,a*j+b)**k
            else:
                x=max(0,a*m+b)
                h=c*x**(k-1)
                vi+=h*(x+k*a*(i-m))
                vj+=h*(x+k*a*(j-m))
        bound=min(vi,vj)
        if j-i<=1 or bound>=best-scale//10000:
            answer=min(answer,bound)
        else:
            stack.extend(((i,m),(m,j)))
    return Q(answer,scale)

def check(k, W=Q(756,1000), B=Q(816,1000)):
    t=k-1
    if k==13: W,B=Q(728,1000),Q(81,100)
    U=normalize(k)
    D=root(Q(2),t)+Q(1,2**30)
    require(D**t>=2)
    v=4*U/(2*D+5)
    slope=k*v**t
    H=Q(88,100)
    require(H**t/2>3*(U-H)**t+8*(Q(9,4)-2*H)**t)
    A=root(Q(3,2),t)+Q(1,2**30)
    C=Q(14,10)
    require(A<2 and Q(3,2)/(2-A)**t-1<C)
    for z in (W,H):
        terms=[(Q(3**k)/(2*D+1)**t,1,0),(4,Q(-3,4),U),(-4,Q(9,4),-2*z)]
        terms.append((-1,Q(-3,2),U+z/2))
        require(lower(k,0,terms,W,1)>C*z**k+2*(U-z)**k+U, ('middle',k,z))
    base=[(1,1,0)]
    ranks=[(-1,Q(m,2*m-2),0) for m in (3,4,5)]
    sharp=[(-1,1,-B*(1-Q(2,m))) for m in (3,4,5)]
    def pair(tails,l):
        a=lower(k,slope,[(Q(1,2),1,0)]+tails,l,1)-W**k
        b=lower(k,slope,base+[(Q(-5,2),Q(1,2),W/2)]+tails,l,1)+W**k
        return min(a,b)
    P=pair(ranks,0)
    Qsmall=lower(k,slope,base+ranks,0,1)-Q(5,2)*B**k
    def single(l,r,div,offset):
        return lower(k,slope,base+[(-1,-Q(1,div),(2*U-offset)/div)],l,r)
    low=4*U-6
    S=single(low,1,3,0)
    require(4*U*slope+2*(P+Qsmall)+3*S>U, ('low',k))
    slope=k*(4*U/(4*D+3))**t
    Phigh=pair(sharp,B)
    split=max(low,min(1,2*U-3*B))
    Shigh=min(single(low,split,3,0),single(split,1,1,2*B))
    require(4*U*slope+4*Phigh+3*Shigh>U, ('high',k))

if __name__=='__main__':
    for k in range(13,100): check(k)
    print("Verified all 87 horizons, k=13 through 99.")
