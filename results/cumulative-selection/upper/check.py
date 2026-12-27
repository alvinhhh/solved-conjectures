"""Exact certificate checks for the factor 23/10. Standard library, Python 3."""
from fractions import Fraction as Q
from math import lcm, floor
from itertools import accumulate

one,half=Q(1),Q(1,2)
r,p,q,rho=Q(16,5),Q(12,5),Q(5,7),Q(23,10)
lam,mu=q/(p-1),(1-q)/(r-p)
s=Q(46,25)
B=1+(p-1)/q
j,h,A=1/r,1/B,Q(13,50)
e=Q(69,100)
theta=rho*q/(1-q)*(r-B)
nodes=[(0,0),(A,A*s),(j,Q(668,1000)),(Q(34,100),Q(736,1000)),
       (Q(4,10),Q(847,1000)),(Q(45,100),Q(929,1000)),(half,one)]

def f(y):
    for (x,v),(u,w) in zip(nodes,nodes[1:]):
        if y<=u: return v+(y-x)*(w-v)/(u-x)
    return 1+rho/2*(Q(1,4)-(1-y)**2)

def early(t):
    delta={1:30,2:41,3:-33}.get(t,[-43,2,41][t%3])
    return s*(t+half)+Q(delta,100)

def weights(K):
    return [Q(0)]+[early(t) if (y:=Q(2*t+1,2*K))<=A else K*f(y)+Q(1,10)
                  for t in range(1,K)]

def fees(K,a):
    base=rho*max(0,min(r*a,K)-B*a)
    E=min(e,base)
    return E,(base-E)*q/(1-q)

def score(x,t):
    """Evaluate by lengths covered in the two actual windows."""
    v=max(0,x-t)
    return ((lam-mu)*min(v,(p-1)*t)+mu*min(v,(r-1)*t))/t

def loglb(v):
    q0=(v-1)/(v+1)
    if not (0<=q0<1):
        raise AssertionError('check.py failed at check 42')
    return 2*sum(q0**i/i for i in range(1,18,2))

def energy(z):
    # Integrate w(zu) times phi(1/u) by splitting at both sets of knots.
    linear=[(x,u,(w-v)/(u-x),Q(0)) for (x,v),(u,w) in zip(nodes,nodes[1:])]
    linear.append((half,one,rho,rho))
    total=0
    for x,u,L,R in linear:
        for a,b,C,D in [(0,j,Q(0),-1),(j,1/p,mu,mu*p-q),(1/p,one,lam,lam)]:
            left=max(a,x/z);right=min(b,u/z)
            if right<=left: continue
            if C: total+=L*C*loglb(right/left)
            total-=(L*D+R*z*C)*(right-left)
            total+=R*z*D*(right**2-left**2)/2
    return total

def G(y,v):
    area=r*y*y/2 if y<=j else y-j/2
    X=(B*(h-j)**2+(r-B)*(j*j-y*y)) if y<=j else B*max(0,h-y)**2
    cost=rho*q*X/(2*(1-q))
    return (rho-1)*area-rho*y*y/2+y*v-(1+j)*v*v/2-cost

def scalar():
    if not (q>0 and lam>mu>0 and (lam-mu)*(p-1)+mu*(r-1)==1):
        raise AssertionError('check.py failed at check 66')
    if not (score(2,1)>=half and score(p,1)==q and score(r,1)==1):
        raise AssertionError('check.py failed at check 67')
    if not (p/r==Q(3,4) and j==Q(5,16) and h==Q(25,74)):
        raise AssertionError('check.py failed at check 68')
    if not (rho*(r-B)==Q(69,125) and theta==Q(69,50)):
        raise AssertionError('check.py failed at check 69')
    if not (rho*(r-B)*Q(5,4)==e):
        raise AssertionError('check.py failed at check 70')
    if not ((rho*q*r/(1-q))/8==Q(23,10)):
        raise AssertionError('check.py failed at check 71')
    if not (Q(3,5_000)*100**2>rho*(r-1)/8+Q(1,8)+Q(23,10)):
        raise AssertionError('check.py failed at check 72')
    if not (Q(2,5)*s>e and Q(2,5)>e*h):
        raise AssertionError('check.py failed at check 73')
    slopes=[(w-v)/(u-x) for (x,v),(u,w) in zip(nodes,nodes[1:])]
    peak=max(slopes)
    if not (slopes[0]<slopes[1] and slopes[1:]==sorted(slopes[1:],reverse=True)):
        raise AssertionError('check.py failed at check 76')
    if not (slopes[-1]>rho/2):
        raise AssertionError('check.py failed at check 77')
    if not (f(Q(3,4))/Q(3,4)>Q(8,5)):
        raise AssertionError('check.py failed at check 78')
    if not (f(Q(27,50))/Q(27,50)>s and f(Q(17,20))/Q(17,20)<s):
        raise AssertionError('check.py failed at check 79')
    if not (all(v>=s*y and v<=min(r*y,1) for y,v in nodes)):
        raise AssertionError('check.py failed at check 80')
    ratios=[v/y for y,v in nodes[1:]]
    if not (ratios[:3]==sorted(ratios[:3]) and ratios[2:]==sorted(ratios[2:],reverse=True)):
        raise AssertionError('check.py failed at check 82')
    if not (rho/2<2 and Q(8,5)*Q(3,2)>2):
        raise AssertionError('check.py failed at check 83')
    if not (all(G(y,v)>Q(3,5000) for y,v in nodes[1:])):
        raise AssertionError('check.py failed at check 84')
    if not ((rho-1)*r-rho+theta+2*peak-(1+j)*peak**2<0):
        raise AssertionError('check.py failed at check 85')
    if not ((1+j)*rho>1 and rho*(1-j)/2-half-rho/8>Q(3,5000)):
        raise AssertionError('check.py failed at check 86')
    if not ((peak*(mu*r*r+(lam-mu)*p*p)+(2*peak-s)*max(mu*r*r,lam*p*p))/8<5):
        raise AssertionError('check.py failed at check 87')
    if not (Q(55,100)>Q(43,100)+Q(5,55)):
        raise AssertionError('check.py failed at check 88')
    if not (Q(17,20)/r-half/100>A):
        raise AssertionError('check.py failed at check 89')
    print('G at the nonzero knots:',[G(y,v) for y,v in nodes[1:]])
    I=[energy(t) for t in (A,Q(17,20),one)]
    if not (I[0]>Q(10109,10000) and I[1]>Q(10554,10000) and I[2]>Q(100087,100000)):
        raise AssertionError('check.py failed at check 92')
    print('normalized integral bounds, rounded down in billionths:',[int(v*10**9) for v in I])

def early_poly(t):
    v=early(t)
    N=4*t//3+1
    return (rho*(r-1)*t*(t+1)/2-(e*t-Q(69,500))-theta/2*(N-t)*(N+t-Q(3,2))
            -(v-half)**2/2-r/2*(t-v/r+half)**2)

def early_checks():
    for t in range(1,8):
        v=early(t)
        C=sum(max(0,v-i) for i in range(1,floor(v)+1))
        C+=sum(max(0,r*a-v)+min(e,rho*(r-B)*a) for a in range(1,t+1))
        C+=sum(theta*(a-Q(5,4)) for a in range(t+1,4*t//3+2))
        if not (C<=rho*(r-1)*t*(t+1)/2):
            raise AssertionError('check.py failed at check 107')
    for t in range(8,11):
        u,v,w=map(early_poly,(t,t+3,t+6))
        if not (u>0 and v-u>0 and w-2*v+u>0):
            raise AssertionError('check.py failed at check 110')
    V=[0]+[early(t) if t<=25 else s*(t+half)-Q(43,100) for t in range(1,55)]
    small=min((sum((V[t]-V[t-1])*score(x,t) for t in range(1,x))-x,x) for x in range(3,55))
    if not (small==(Q(1927,51450),8)):
        raise AssertionError('check.py failed at check 113')
    print('minimum small-cutoff surplus and cutoff:',small)

def finite():
    # Clear denominators by horizon. Check the raw sums without quadrature.
    mincost=minmass=(Q(10),)
    U=[[Q(0)]+[score(x,t) for t in range(1,x)] for x in range(100)]
    den=[lcm(*(v.denominator for v in row)) for row in U]
    ui=[[int(v*D) for v in row] for D,row in zip(den,U)]
    count=0
    for K in range(3,100):
        V=weights(K)
        E,D=zip(*(fees(K,a) for a in range(K)))
        M=[min(r*a,K) for a in range(K)]
        if not (V[1]>=3 and all(v>=u for u,v in zip(V,V[1:]))):
            raise AssertionError('check.py failed at check 127')
        if not (all(V[3*a//4]>=a for a in range(2,K))):
            raise AssertionError('check.py failed at check 128')
        if not (D[1]==0):
            raise AssertionError('check.py failed at check 129')
        scale=lcm(*(v.denominator for v in V))
        vi=[int(v*scale) for v in V]
        for x in range(3,K+1):
            total=sum((vi[t]-vi[t-1])*ui[x][t] for t in range(1,x))
            slack=Q(total,scale*den[x])-x
            if not (slack >= 0):
                raise AssertionError((K, x, slack))
            minmass=min(minmass,(slack,K,x))
        charge=Q(0)
        for t in range(1,K):
            v=V[t]
            charge+=rho*(M[t]-t)-E[t]
            left=sum(max(0,v-i) for i in range(1,K))
            left+=sum(max(0,M[a]-v) for a in range(1,t+1))
            left+=sum(D[a] for a in range(t+1,K) if 3*a//4<=t)
            slack=charge-left
            if not (slack >= 0):
                raise AssertionError((K, t, slack))
            mincost=min(mincost,(slack,K,t))
            count+=1
    if not (mincost[0]==Q(9,500) and minmass[0]==Q(1,5880)):
        raise AssertionError('check.py failed at check 148')
    print('finite horizon prefixes:',count,'minimum cost and mass slacks:',mincost,minmass)

if __name__=='__main__':
    scalar()
    early_checks()
    finite()
