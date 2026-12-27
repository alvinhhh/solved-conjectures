"""Exact weighted-horizon obstruction for the fixed deadlines and targets."""
from fractions import Fraction
from check import STRONG

LIMIT=Fraction(1663932056,10**9)
# When cutoff 5 precedes deadline 4, the partition may use the pair (4,5).
PAIRED=(
    10000000000000000,3677949041197892,1693745371222088,368692046965227,
    153381350696100,52573923062331,31735161038925,15302388910037,
    8335110279037,3929790267040,2048459279352,1054784273533,
    543008962476,277945266872,144686054781,72909532775,
    37278089175,18898302754,9534918602,4794723280,2284488589,
    1307481556,548711100,178933396,
)
# Otherwise types 5 and 6 agree through deadline 4.
SEPARATE=(
    100000000000000,36962684269689,17140191258614,3920768357103,
    1524675195169,550654183455,326562009149,158206410584,
    86046985750,40586281741,21153370048,10892678895,5607547853,
    2870303442,1494153907,752928715,384967283,195161291,
    98466508,49514883,23591841,13502341,5666541,1847850,
)


def maximum(paired):
    W,Q,_,_=zip(*STRONG[2])
    b=len(W)
    weights=PAIRED if paired else SEPARATE
    if not (len(weights)==b and min(weights)>0 and W[0]==1):
        raise AssertionError('barrier.py failed at check 29')
    N,D=LIMIT.numerator,LIMIT.denominator
    # One comparison word per horizon. Counts are cumulative.
    counts=[]
    for j in range(b):
        x=list(Q)
        x[-1]=W[-1]
        if paired and j>=5:
            x[3]-=1
            x[4]+=1
        if j<b-1:
            x[j]-=1
        if not (all(a<=z<=w for a,z,w in zip([0]+x,x,W))):
            raise AssertionError('barrier.py failed at check 41')
        counts.append([0]+x)

    # Maximize the weighted margin over all nonempty zero-one level sets.
    # Row i of a level set consists of h initial ones. Its contribution is
    # the prefix sum of the individual column coefficients.
    for i,w in enumerate(W):
        value=[0]
        terms=[(weights[j],W[j],x[i],x[i+1]) for j,x in enumerate(counts)]
        for t in range(1,w+1):
            chosen=sum(y*(min(t,end)-start) for y,k,start,end in terms if start<t<=k)
            value.append(value[-1]+D*weights[i]*t-N*chosen)
        if i==0:
            prev=[None,value[1]]
            continue
        # For length h, all predecessor lengths >= min(h,W[i-1]) are legal.
        # Store their maximum while scanning from right to left.
        best=prev[-1]
        for h in range(w,-1,-1):
            if h<len(prev) and prev[h] is not None:
                best=max(best,prev[h])
            if not paired and i==5 and h<W[3]:
                value[h]+=prev[h]
            else:
                value[h]+=best
        prev=value
    result=max(prev)
    if not (result<0):
        raise AssertionError('barrier.py failed at check 68')
    return result


if __name__=='__main__':
    print('Certificate obstruction at',LIMIT)
    print('Pair (4,5) available:',maximum(True))
    print('Types 5 and 6 agree through column 13:',maximum(False))
