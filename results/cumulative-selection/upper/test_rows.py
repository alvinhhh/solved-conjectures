"""Independent exact tests for the 23/10 theorem. No imports from check.py."""
from fractions import Fraction as Q
from itertools import accumulate, combinations_with_replacement
from math import lcm
from random import Random

rate=Q(23,10)
short,long=Q(7,5),Q(11,5)

def mass_at(t,K):
    if not t: return Q(0)
    y=Q(2*t+1,2*K)
    if y<=Q(26,100):
        eps=(30,41,-33)[t-1] if t<4 else (-43,2,41)[t%3]
        return Q(184*t+92+eps,100)
    # Separate direct piecewise formula, in units of 1/1000.
    lines=[(Q(26,100),Q(2392,5)),(Q(5,16),668),(Q(34,100),736),
           (Q(4,10),847),(Q(45,100),929),(Q(1,2),1000)]
    for (l,v),(r,w) in zip(lines,lines[1:]):
        if y<=r:
            return K*(v*(r-y)+w*(y-l))/(r-l)/1000+Q(1,10)
    return K*(Q(103,80)-Q(23,20)*(1-y)**2)+Q(1,10)

def unit(x,t):
    # Window averages mixed with weights 3/14 and 11/14.
    # Their coefficients per entry are 15/(98t) and 5/(14t).
    span=max(0,x-t)
    return (Q(3,14)*min(1,span/(short*t))+
            Q(11,14)*min(1,span/(long*t)))

def numbers(K):
    V=[mass_at(t,K) for t in range(K)]
    W=[[Q(0)]*K for _ in range(K+1)]
    C=[[Q(0)]*(K+1) for _ in range(K+1)]
    D=[0]*(K+1)
    for a in range(1,K):
        m=min(Q(16*a,5),K)
        extra=max(0,rate*(m-Q(74*a,25)))
        E=min(Q(69,100),extra)
        D[a]=Q(5,2)*(extra-E)
        for i in range(1,K+1):
            if i<K:
                W[i][a]=max(0,V[a]-i)-max(0,V[a-1]-i)
            C[a][i]=rate*(m-a)-max(0,m-max(V[a],i))-E
    return W,C,D

def direct_rows():
    count=0
    for K in range(3,17):
        W,C,D=numbers(K)
        # i=K and a=K represent any positions later than k. Include every
        # integral cutoff up to saturation, plus all fractional breakpoints.
        X=set(range(2,4*K))
        X.update(Q(k*a,5) for a in range(1,K) for k in (12,16))
        for x in sorted(X):
            end=min(K,x)
            U=[0]+[unit(x,t) for t in range(1,K)]+[0]
            if not (all(u>=v for u,v in zip(U[1:],U[2:]))):
                raise AssertionError('test_rows.py failed at check 58')
            direct=[0]+[rate*max(0,end-a)+D[a]*(U[3*a//4]-U[a]) for a in range(1,K+1)]
            for i in range(1,K+1):
                paid=list(accumulate(w*u for w,u in zip(W[i]+[0],U)))
                P=max(0,end-i)
                for a in range(1,K+1):
                    if not (P + C[a][i] * U[a] <= direct[a] + paid[a]):
                        raise AssertionError((K, x, i, a))
                    count+=1
    print('direct row inequalities:',count)

def overlap():
    count=0
    for K in range(3,9):
        W,C,D=numbers(K)
        scale=lcm(*(Q(v).denominator for table in [W,C,[D]] for row in table for v in row))
        wi=[[int(v*scale) for v in row] for row in W]
        ci=[[int(v*scale) for v in row] for row in C]
        flow=[0]*(K+1)
        for a in range(1,K):
            flow[3*a//4]+=int(D[a]*scale)
            flow[a]-=int(D[a]*scale)
        def visit(t,available,balance):
            nonlocal count
            if t==K: return
            # K can stand for any unused nonbenchmark row and may recur.
            load=sum(wi[i][t] for i in available)+flow[t]
            for i in available:
                after=balance+ci[t][i]-load
                if not (after >= 0):
                    raise AssertionError((K, t, available, i, after))
                count+=1
                visit(t+1,available if i==K else available-{i},after)
        visit(1,set(range(1,K+1)),0)
    print('ordered overlap patterns and prefixes:',count)

def score(row,t):
    # Integer scores scaled by 490*t. Count the fractional final entry
    # in fifths, independent of the unit-row score computation.
    def fifths(length):
        q,r=divmod(length,5)
        stop=t-1+q
        return 5*sum(row[t-1:stop])+(r*row[stop] if stop<len(row) else 0)
    return 15*fifths(7*t)+35*fifths(11*t)

def matrix(S):
    # For each selected set, retain the best benchmark order and the worst
    # reachable greedy tie order. The next column reward depends only on the set.
    n=len(S)
    best=worst={0:0}
    for t in range(1,n+1):
        def gain(mask):
            return sum(S[r][t-1] for r in range(n) if mask>>r&1)
        B={};G={}
        for mask,v in best.items():
            for r in range(n):
                new=mask|1<<r
                if new!=mask: B[new]=max(B.get(new,0),v+gain(new))
        values=[score(row,t) for row in S]
        for mask,v in worst.items():
            top=max(values[r] for r in range(n) if not mask>>r&1)
            for r in range(n):
                if mask>>r&1 or values[r]!=top: continue
                new=mask|1<<r
                w=v+gain(new)
                G[new]=min(G.get(new,w),w)
        best,worst=B,G
        if not (10 * max(B.values()) <= 23 * min(G.values())):
            raise AssertionError((S, t, B, G))

def instances():
    total=0
    for n in range(1,5):
        rows=list(combinations_with_replacement((2,1,0),n))
        for S in combinations_with_replacement(rows,n):
            matrix(S)
            total+=1
    if not (total==3304):
        raise AssertionError('test_rows.py failed at check 132')
    print('exhaustive ternary row multisets through size 4:',total)
    rng=Random(137)
    count=0
    for n in range(1,9):
        matrix([[0]*n for _ in range(n)])
        matrix([[1]*n for _ in range(n)])
        count+=2
        for _ in range(12):
            S=[sorted([rng.randrange(7) for _ in range(n)],reverse=True) for i in range(n)]
            matrix(S)
            S=[[rng.randrange(1,13)]*rng.randrange(1,n+1) for i in range(n)]
            matrix([row+[0]*(n-len(row)) for row in S])
            count+=2
    print('additional matrices through size 8, all prefixes and ties:',count)

def scaled_certificates():
    """An independent check at and beyond the change to analytic estimates.

    Harmonic prefix sums integrate both windows exactly for every cutoff.
    The budget uses closed forms for progressions and exact prefix sums for
    transfers. Neither evaluation uses quadrature or logarithms.
    """
    checked=0
    horizons=list(range(3,129))+[199,200,201,257,319,320,321,499,500,501,997,1000,1024]
    for K in horizons:
        k=K-1
        V=[mass_at(t,K) for t in range(K)]
        if not (V[1]>=3 and all(a<=b for a,b in zip(V,V[1:]))):
            raise AssertionError('test_rows.py failed at check 160')
        if not (all(V[3*t//4]>=t for t in range(2,K))):
            raise AssertionError('test_rows.py failed at check 161')
        den=lcm(*(v.denominator for v in V))
        numer=[int(v*den) for v in V]
        harmonic=lcm(*range(1,K))
        H=[0]
        for t in range(1,K):
            H.append(H[-1]+(numer[t]-numer[t-1])*(harmonic//t))
        # For a window of length b*t the covered fraction is one up to
        # t=floor(x/(1+b)), then (x/t-1)/b until t=x.
        for x in range(3,K+1):
            total=0
            for R,coeff in ((12,15),(16,35)):
                l=5*x//R
                total+=coeff*((R-5)*numer[l]*harmonic+
                       5*x*(H[x-1]-H[l])-5*(numer[x-1]-numer[l])*harmonic)
            if not (total >= 490 * x * den * harmonic):
                raise AssertionError((K, x))
        # In units of 1/1000, b_a is 23/10 times a length, and E<=690.
        balance=[0]
        transfer=[0]
        for a in range(1,K):
            m5=min(16*a,5*K)
            b=92*max(0,5*m5-74*a)
            debit=min(690,b)
            balance.append(balance[-1]+460*(m5-5*a)-debit)
            transfer.append(transfer[-1]+5*(b-debit)//2)
        for t in range(1,K):
            u=min(t,5*K//16)
            z=min(k,numer[t]//den)
            y=min(u,5*numer[t]//(16*den))
            first=z*V[t]-Q(z*(z+1),2)
            second=(u-y)*(Q(8*(u+y+1),5)-V[t])+(t-u)*max(0,K-V[t])
            outside=transfer[min(k,4*t//3+1)]-transfer[t]
            if not (1000 * (first + second) + outside <= balance[t]):
                raise AssertionError((K, t))
            checked+=1
    print('closed-form prefix checks, through K = 1024:',checked)

if __name__=='__main__':
    direct_rows()
    scaled_certificates()
    overlap()
    instances()
