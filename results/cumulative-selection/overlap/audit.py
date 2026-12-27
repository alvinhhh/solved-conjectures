"""Independent integer audit from row entries, with a matching permutation."""
from bisect import bisect_left, bisect_right
from fractions import Fraction
from itertools import accumulate
from check import SMALL, STRONG


def audit(sample):
    N,D,certificate=sample
    W,Q,C,V=zip(*certificate)
    b=len(W)
    T=W[-1]
    rows=[]
    table=[]
    for j,w in enumerate(W):
        row=[V[min(j,bisect_left(C,t))] if t<=w else 0 for t in range(1,T+1)]
        if not (all(x>=y>=0 for x,y in zip(row,row[1:]))):
            raise AssertionError('audit.py failed at check 17')
        if j:
            if not (sum(rows[-1])<=sum(row)):
                raise AssertionError('audit.py failed at check 19')
            if not (all(x>=y for x,y in zip(rows[-1][:W[j-1]],row))):
                raise AssertionError('audit.py failed at check 20')
        rows.append(row)
        table.append(list(accumulate(row,initial=0)))

    def reward(i,k,s):
        return table[i][k]-table[i][s-1] if s<=k else 0

    opt=[]
    for i,w in enumerate(W):
        score=sum(max(reward(j,w,s) for j in range(b)) for s in range(1,w+1))
        if not (score==sum(reward(i,w,s) for s in range(1,w+1))):
            raise AssertionError('audit.py failed at check 30')
        opt.append(score)

    # These arrays are built by direct slot comparison. The lower-bound check
    # does not use the explicit slope tests, pair costs or potential values.
    cost=[]
    for i,w in enumerate(W[:-1]):
        delta=[reward(i+1,T,s)-reward(i,T,s) for s in range(1,w+1)]
        if not (min(delta)>=0):
            raise AssertionError('audit.py failed at check 38')
        cost.append(list(accumulate(delta,initial=0)))

    def skipped(i,k):
        terms=[reward(i,k,s)-reward(i+1,k,s) for s in range(1,W[i]+1)]
        if not (min(terms)>=0):
            raise AssertionError('audit.py failed at check 43')
        return list(accumulate(terms[::-1],initial=0))[::-1]

    # A strictly better permutation would need strictly better scores at all
    # deadlines. Relax every prefix to its smallest recorded past cost.
    carry=[None]*b
    carry[0]=0

    def relax(i,x):
        if carry[i] is None or x<carry[i]:
            carry[i]=x

    alternatives=0
    for i,w in enumerate(W[:-1]):
        if not (carry[i] is not None):
            raise AssertionError('audit.py failed at check 57')
        relax(i+1,carry[i]+cost[i][Q[i]])
        first=skipped(i,w)
        if i+2<b:
            second=skipped(i+1,w)
            monotone=[-N*t for t in second]
            if not (monotone==sorted(monotone)):
                raise AssertionError('audit.py failed at check 63')
        for x in range(Q[i]):
            gap=N*(carry[i]+first[x])-(N-D)*opt[i]
            if i+2==b:
                if not (gap>=0):
                    raise AssertionError('audit.py failed at check 67')
                continue
            alternatives+=W[i+1]-x+1
            # For each first count, test the least legal second count with
            # a sufficiently good score, which also has the lowest cost.
            y=max(x,bisect_right(monotone,gap))
            if sample is SMALL:
                brute=next((z for z in range(x,W[i+1]+1)
                            if gap+N*second[z]<0),W[i+1]+1)
                if not (y==brute):
                    raise AssertionError('audit.py failed at check 76')
            if y<=W[i+1]:
                relax(i+2,carry[i]+cost[i][x]+cost[i+1][y])
    if not (N*carry[-1]>=(N-D)*opt[-1]):
        raise AssertionError('audit.py failed at check 79')

    # Compute the optimum at every horizon. Between two deadlines, compare
    # the two candidate types by a binary search for the switching slot.
    sums=[list(accumulate(row,initial=0)) for row in table]

    def first_slots(i,k,x):
        return x*table[i][k]-sums[i][x]

    p=[(w+2)//4 for w in W[:-1]]+[T]
    if not (all(lo<=hi<=w for lo,hi,w in zip([0]+p,p,W))):
        raise AssertionError('audit.py failed at check 89')
    word=[bisect_left(p,s) for s in range(1,T+1)]
    total=0
    worst=(Fraction(0),0)
    later=(Fraction(0),0)
    for k in range(1,T+1):
        i=bisect_left(W,k)
        M=first_slots(i,k,k)
        if i:
            lo,hi=0,W[i-1]+1
            while hi-lo>1:
                mid=(lo+hi)//2
                if reward(i-1,k,mid)>reward(i,k,mid):
                    lo=mid
                else:
                    hi=mid
            M+=first_slots(i-1,k,lo)-first_slots(i,k,lo)
        if k==W[i]:
            if not (M==opt[i]):
                raise AssertionError('audit.py failed at check 107')
        if sample is SMALL:
            if not (M==sum(max(reward(j,k,s) for j in range(b)) for s in range(1,k+1))):
                raise AssertionError('audit.py failed at check 109')
        total+=sum((min(k,p[j])-min(k,p[j-1] if j else 0))*rows[j][k-1]
                   for j in range(i,b))
        if sample is SMALL or k==W[i]:
            if not (total==sum(reward(word[s-1],k,s) for s in range(1,k+1))):
                raise AssertionError('audit.py failed at check 113')
        if not (N * total >= D * M):
            raise AssertionError(k)
        ratio=(Fraction(M,total),k)
        worst=max(worst,ratio)
        if k>1:
            later=max(later,ratio)
    if not (worst==(Fraction(N,D),1)):
        raise AssertionError('audit.py failed at check 119')
    print('Types:',b,'rows:',sum(W),'count pairs covered:',alternatives)
    print('Exact ratio:',worst[0],'at k =',worst[1])
    print('Worst after the first:',later[0],'at k =',later[1])
    return opt,carry


if __name__=='__main__':
    for example in SMALL,STRONG:
        audit(example)
