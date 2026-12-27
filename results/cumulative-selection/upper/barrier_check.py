"""Exact tests for the limitation of predetermined single-window rules."""
from fractions import Fraction as Q
from math import ceil, floor

r=Q(1581,500)
z=(r-1)/(r+1)
upper=2*sum(z**i/i for i in range(1,24,2))+2*z**25/(25*(1-z*z))
if not (upper-2+3/r-1/r**2<0):
    raise AssertionError('barrier_check.py failed at check 8')
if not (r*r/(2*(r-1))==Q(2499561,1081000)>Q(2312,1000)):
    raise AssertionError('barrier_check.py failed at check 9')
print('certified class bound >',r*r/(2*(r-1)))

def row_score(row,t,length):
    # Calculate the literal window sum entry by entry.
    return sum(max(0,min(1,length-(j-t)))*v for j,v in enumerate(row,t) if j<t+length)

def check(n,raw):
    L=[Q(0)]+[min(Q(raw[t]),Q(n+1-t)) for t in range(1,n+1)]
    for K in range(2,n//2+2):
        k=K-1
        S=[[1]*k+[0]*(n-k) for _ in range(k)]
        for t in range(1,K):
            d=K-t
            length=ceil(L[t]) if L[t]<=d else floor(L[t])
            height=(1+Q(d,K*K))*min(1,Q(d,length))
            end=t+length-1
            S.append([height]*end+[0]*(n-end))
        S+=[[0]*n for _ in range(n-2*k)]
        available=set(range(n))
        G=0
        for t in range(1,K):
            scores={i:row_score(S[i][t-1:],t,raw[t]) for i in available}
            winners=[i for i,w in scores.items() if w==max(scores.values())]
            if not (winners==[k+t-1]):
                raise AssertionError('barrier_check.py failed at check 33')
            available.remove(winners[0])
            G+=sum(S[winners[0]][t-1:k])
        cost=sum(min(L[t],K-t)**2/L[t] for t in range(1,K))
        if not (cost<=G<=cost+2*K):
            raise AssertionError('barrier_check.py failed at check 37')

count=0
for n in (6,13,24):
    for lengths in ([2*t for t in range(n+1)], [Q(30*t,17) for t in range(n+1)],
                    [Q(1,7)]*(n+1),[n*n]*(n+1),
                    [max(Q(1,5),Q(3*n,4)-t) for t in range(n+1)],
                    [Q((t//3+1)*10,3) for t in range(n+1)],
                    [Q(1,5) if t%2 else Q(2*n+1,3) for t in range(n+1)],
                    [Q((31*t+9)%(7*n)+1,7) for t in range(n+1)]):
        check(n,lengths)
        count+=n//2
print('forced-order instances checked:',count)

# A larger exact check using the proved forced order. The rows are stored
# as heights and cutoffs, avoiding a dense n by n matrix.
K,n=513,1618
for b,expected in ((Q(2),2307624),(Q(30,17),2318171),(Q(54,25),2300742)):
    G=Q(0)
    for t in range(1,K):
        d=K-t
        L=b*t
        if not (t+ceil(L)-1<=n):
            raise AssertionError('barrier_check.py failed at check 59')
        span=ceil(L) if L<=d else floor(L)
        height=min(1,Q(d,span))
        if not (height*min(L,span)==min(L,d) and height*span<=d):
            raise AssertionError('barrier_check.py failed at check 62')
        G+=(1+Q(d,K*K))*height*min(span,d)
    scaled=10**6*Q(K*(K-1),2)//G
    if not (scaled==expected):
        raise AssertionError('barrier_check.py failed at check 65')
    print('fixed slope',b,'at k = 512, ratio rounded down in millionths:',scaled)
