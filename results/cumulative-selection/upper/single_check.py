"""Independent exact checks for the 12/5 certificate. Python 3, standard library."""
from fractions import Fraction as Q
from itertools import accumulate
from math import lcm

rho,s=Q(12,5),Q(213,100)
j,b,e=Q(1,3),Q(2,5),Q(1,2)

def f(y):
    """Integrate the stated slopes instead of interpolating the knots."""
    v=s*min(j,y)
    v+=Q(39,20)*max(0,min(b,y)-j)
    v+=Q(8,5)*max(0,min(e,y)-b)
    v+=rho*max(0,y-e)*(1-(y+e)/2)
    return v

def log_lower(v):
    q=(v-1)/(v+1)
    if not (0<q<1):
        raise AssertionError('single_check.py failed at check 19')
    return 2*sum(q**i/i for i in range(1,16,2))

def scalar_checks():
    if not (s>Q(39,20)>Q(8,5)>rho/2):
        raise AssertionError('single_check.py failed at check 23')
    if not (4*rho/3>1 and Q(3,4)-Q(1,8)>=rho/4):
        raise AssertionError('single_check.py failed at check 24')
    if not ([f(y) for y in (j,b,e,Q(1))]==[Q(71,100),Q(21,25),1,Q(13,10)]):
        raise AssertionError('single_check.py failed at check 25')
    # Independently integrate the three terms in (5) at the knots.
    for y in (j,b,e):
        v=f(y)
        M=j/2+(y-j)
        expense=v*v/2 + (j-v/3)*(1-v)/2+(y-j)*(1-v)
        slack=rho*(M-y*y/2)-expense
        if not (slack>=0):
            raise AssertionError('single_check.py failed at check 32')
        print('continuous cost slack at',y,'=',slack)
    I=(Q(71,100)+Q(39,40)*(log_lower(b/j)-(b-j))
       +Q(4,5)*(log_lower(e/b)-(e-b))
       +Q(6,5)*(log_lower(1/e)-Q(5,8)))
    if not (I>Q(1003,1000)):
        raise AssertionError('single_check.py failed at check 37')
    print('integral lower bound, rounded down =',I*10**9//1,'/ 10^9')
    if not (9*s/(8*10)<=Q(1,4)):
        raise AssertionError('single_check.py failed at check 39')
    for K in range(3,10):
        V=weights(K)
        # Count the number of covered positions in each window.
        total=sum((V[t]-V[t-1])*unit_score(K,t) for t in range(1,K))
        if not (total-K>Q(1,6)):
            raise AssertionError('single_check.py failed at check 44')
        print('mass slack at',K,'=',total-K)

def unit_score(x,t):
    return Q(sum(a<x for a in range(t,3*t)),2*t)

def weights(K):
    return [Q(0)]+[K*f(Q(2*t+1,2*K))+Q(1,4) for t in range(1,K)]

def data(K):
    V=weights(K)
    if not (V[1]>=3 and all(u<=v for u,v in zip(V,V[1:]))):
        raise AssertionError('single_check.py failed at check 55')
    # i=K and a=K are placeholders for positions past k.
    W=[[Q(0)]*K for _ in range(K+1)]
    C=[[Q(0)]*(K+1) for _ in range(K+1)]
    for a in range(1,K):
        m=min(3*a,K)
        for i in range(1,K+1):
            if i<K:
                W[i][a]=max(0,V[a]-max(V[a-1],i))
            C[a][i]=rho*(m-a)-max(0,m-max(V[a],i))
    return V,W,C

def direct_rows(N):
    count=0
    for K in range(3,N+1):
        V,W,C=data(K)
        for x in range(2,3*K+1):
            X=min(x,K)
            U=[0]+[unit_score(x,t) for t in range(1,K)]+[0]
            for i in range(1,K+1):
                paid=list(accumulate(w*u for w,u in zip(W[i]+[0],U)))
                for a in range(1,K+1):
                    left=max(0,X-i)+C[a][i]*U[a]
                    right=rho*max(0,X-a)+paid[a]
                    if not (left <= right):
                        raise AssertionError((K, x, i, a, left, right))
                    count+=1
    print('unit-row inequalities checked:',count)

def direct_prefixes(N):
    # The benchmark positions 1..k occur at most once, and a generic
    # outside position K can occur repeatedly. This includes disjoint prefixes.
    count=0
    for K in range(3,N+1):
        V,W,C=data(K)
        D=lcm(*(v.denominator for v in V),rho.denominator)
        Wi=[[int(w*D) for w in row] for row in W]
        Ci=[[int(c*D) for c in row] for row in C]
        def visit(t,available,reserve):
            nonlocal count
            if t==K: return
            load=sum(Wi[i][t] for i in available)
            for i in available:
                new=reserve+Ci[t][i]-load
                if not (new >= 0):
                    raise AssertionError((K, t, available, i, new))
                count+=1
                visit(t+1,available if i==K else available-{i},new)
        visit(1,set(range(1,K+1)),0)
    print('ordered overlap patterns and prefixes checked:',count)

if __name__=='__main__':
    scalar_checks()
    direct_rows(15)
    direct_prefixes(8)
