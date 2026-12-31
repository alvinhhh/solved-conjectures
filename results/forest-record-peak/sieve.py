"""Exact necessary-condition sieve. Run with Python 3, no packages."""
from fractions import Fraction as F
from math import comb, factorial, perm
from functools import lru_cache

def require(condition, reason):
    if not condition:
        raise ValueError(reason)


@lru_cache(None)
def power(p,a,i):
    # p^a || n, with a>=2 for p=3
    if p==2:
        e=2*a+(i-1)*(a-1)+max(0,(i-2)//2)
    elif p==3:
        e=(i+1)*(a-1)-(i-1)//2
    else:
        u,v=p-2,p-1
        e=(i+1)*a-((i+1)*v+(i-1)*u)//(u*v)
    return p**e

def search(K):
    fs=[[] for _ in range(2*K+2)]
    for p in range(2,len(fs)):
        if fs[p]: continue
        for m in range(p,len(fs),p):
            a,x=0,m
            while x%p==0:
                a+=1
                x//=p
            fs[m].append((p,a))
    hits=[]
    count=0
    tested=0
    for k in range(6,K+1):
        M=2*k+2
        lo=max(M,k*k-2*k*((k+1).bit_length()-1))
        hi=k*(k+1)-1
        count+=hi-lo+1
        options={3:{3:[]}}
        for i in range(1,min(k+2,3*hi.bit_length())+1):
            for p,a in fs[M-i]:
                if p==3:
                    if a<2: continue
                    aa={2,a}
                else: aa={a}
                for t in aa:
                    q=power(p,t,i)
                    if q<=hi-M+i:
                        options.setdefault(p,{}).setdefault(p**t,[]).append((q,M-i))
        groups=sorted(options.values(),key=max)
        cap=[1]
        for g in groups:
            cap.append(cap[-1]*max(g))
        def rec(j,n,requirements):
            nonlocal tested
            if n>hi or n*cap[j]<lo: return
            if j==0:
                tested+=1
                if all(any((n-m)%q==0 for q,m in choices) for choices in requirements):
                    hits.append((n,k))
                return
            rec(j-1,n,requirements)
            for b,choices in groups[j-1].items():
                rec(j-1,n*b,requirements+[choices] if choices else requirements)
        rec(len(groups),1,[])
    if K==10015:
        require((count,tested)==(1264758794,4052), 'unexpected candidate totals')
    print(K,count,tested,len(hits),hits[:50])
    return hits


def small():
    # Lillo, Rosas and Trandafir, Theorem 4.4.
    N=30
    c=[[0]*(N+2) for _ in range(N+2)]
    c[0][0]=1
    for m in range(1,N+2):
        for j in range(1,m+1):
            c[m][j]=c[m-1][j-1]+(m-1)*c[m-1][j]
    def R(n,k):
        return sum((-1)**(m+k-1)*c[m][m-k]*
                   (1 if m==n+1 else comb(n,m-1)*m*(n+1)**(n-m))
                   for m in range(k+1,n+2))
    require([R(3,k) for k in range(1,4)] == [3,7,6], 'wrong row at n=3')
    for k in range(1,6):
        signs=[R(n,k+1)-R(n,k) for n in range(k+1,k*(k+1)+1)]
        require(0 not in signs, f'unexpected tie for k={k}')
        first = k+1+next(i for i,d in enumerate(signs) if d>0)
        require(first == (2,4,7,12,17)[k-1], f'wrong first positive difference for k={k}')
        print('k', k, 'first ascent', first)


def verify_difference(limit=45):
    c=[[1]+[0]*limit]
    for m in range(1,limit+1):
        c.append([0]+[c[-1][j-1]+(m-1)*c[-1][j] for j in range(1,limit+1)])
    def R(n,k):
        return sum((-1)**(m+k-1)*c[m][m-k]*
                   (1 if m==n+1 else comb(n,m-1)*m*(n+1)**(n-m))
                   for m in range(k+1,n+2))
    num=0
    for K in range(2,limit//2+1):
        A=[[F(1)]*(K+1)]
        for t in range(1,K):
            A.append([sum(F(2,j+2)*A[-1][d-j] for j in range(d+1)) for d in range(K+1)])
        S=[F(0)]*(K+3)
        for d in range(1,K+2):
            if d<=K:
                S[d]+=2**(d-1)*perm(K-1,d-1)*A[K-d][d]
            if d>=2:
                S[d]+=2**(d-2)*perm(K-1,d-2)*A[K+1-d][d-2]
        for n in range(2*K,limit):
            z=1+n*S[1]
            q=1
            for r in range(1,K+2):
                q*=n-2*K+r
                z+=(-1)**r*n**(r+1)*(S[r]+S[r+1])/q
            scale=F((-1)**K*perm(n,2*K)*2*K,2**K*factorial(K))*F(n)**(n-2*K-1)
            require(z*scale == R(n,K)-R(n,K-1), f'difference at n={n}, K={K}')
            num+=1
    require(limit == 45 and num == 441, 'incomplete difference check')
    print('exact differences checked',num)

def verify_sieve(limit=60):
    def direct(n,k):
        x=n
        for p in range(2,n+1):
            if x==1: break
            if x%p: continue
            a=0
            while x%p==0:
                x//=p
                a+=1
            if p==3 and a==1: continue
            if not any((n-2*k-2+i)%power(p,a,i)==0 for i in range(1,k+3)):
                return False
        return True
    hits=[]
    for k in range(6,limit+1):
        for n in range(max(2*k+2,k*k-2*k*((k+1).bit_length()-1)),k*(k+1)):
            if direct(n,k): hits.append((n,k))
    require(set(hits)==set(search(limit)), 'direct sieve mismatch')
    print('direct sieve agrees through',limit)

if __name__=='__main__':
    small()
    verify_difference()
    verify_sieve()
    require(not search(10015), 'a candidate survived the divisibility test')
