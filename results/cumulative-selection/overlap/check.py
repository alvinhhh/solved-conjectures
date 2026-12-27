"""Exact checks for overlapping deadline certificates. No third-party packages."""
from fractions import Fraction

# Each tuple gives the deadline, target count, cutoff and level.
# In the last tuple only the deadline and level are used.
SMALL = (133, 80, (
    (1, 1, 0, 1330000),
    (3, 2, 1, 800000),
    (6, 4, 3, 519049),
    (13, 7, 8, 286511),
    (20, 10, 11, 185971),
    (29, 14, 16, 135529),
    (41, 20, 23, 101654),
    (58, 29, 33, 75585),
    (83, 42, 48, 55083),
    (118, 60, 69, 40179),
    (165, 87, 100, 29807),
    (235, 136, 150, 21474),
    (383, 254, 297, 14257),
    (636, 637, 636, 8262),
))

STRONG = (831966027, 500000000, (
    (1, 1, 0, 1663932054000),
    (3, 2, 1, 1000000000000),
    (6, 4, 3, 647328138968),
    (13, 7, 8, 354740910536),
    (20, 10, 11, 227875143597),
    (29, 14, 16, 164026321434),
    (41, 20, 23, 120760593366),
    (58, 28, 32, 88009571184),
    (82, 40, 46, 64614861265),
    (117, 56, 65, 46799066952),
    (165, 79, 93, 34508435627),
    (231, 111, 131, 25428366290),
    (325, 156, 184, 18641838095),
    (455, 219, 259, 13729094507),
    (638, 309, 365, 10088160922),
    (896, 435, 513, 7391832799),
    (1255, 614, 724, 5434366377),
    (1760, 869, 1021, 3987990981),
    (2466, 1235, 1445, 2930432316),
    (3468, 1773, 2059, 2146019196),
    (4870, 2539, 2932, 1576016876),
    (6838, 3947, 4391, 1153736580),
    (11075, 7330, 8599, 765373526),
    (18370, 18371, 18370, 443663911),
))

def H(x):
    return x*(x+1)//2 if x>0 else 0


def verify(sample, show=True):
    N,D,rows=sample
    W,Q,C,V=zip(*rows)
    b=len(W)
    if not (all(type(x) is int for row in rows for x in row)):
        raise AssertionError('check.py failed at check 58')
    if not (W[0]>0 and Q[0]>0 and V[-1]>0):
        raise AssertionError('check.py failed at check 59')
    if not (Q[-1]==W[-1]+1 and C[-1]==W[-1]):
        raise AssertionError('check.py failed at check 60')
    if not (all(Q[i]-1<=C[i]<W[i] and W[i]<W[i+1] and V[i]>V[i+1]
               and C[i]<C[i+1] and Q[i]<Q[i+1] for i in range(b-1))):
        raise AssertionError('check.py failed at check 61')
    if not (N*6016847>D*10000000):
        raise AssertionError('check.py failed at check 63')
    if not (N*V[1]==D*V[0]):
        raise AssertionError('check.py failed at check 64')
    d=[V[i]-V[i+1] for i in range(b-1)]
    a=[(W[i+1]-C[i])*V[i+1]-(W[i]-C[i])*V[i] for i in range(b-1)]
    if not (min(a)>=0):
        raise AssertionError('check.py failed at check 67')

    def overlap(i):
        return i+2<b and W[i]>C[i+1]

    def E(i,k,x):
        return d[i]*(H(k-x)-H(min(k,C[i])-x))

    # Minimum cost of covering each prefix by allowed singletons and pairs.
    L=[0]
    for i in range(b-1):
        best=L[i]+a[i]*Q[i]
        if i and overlap(i-1):
            best=min(best,L[i-1]+a[i-1]*(Q[i-1]-1)+a[i]*(Q[i]+1))
        L.append(best)

    bonus=0
    gaps=[]
    benchmarks=[]
    for i,(w,q,c,v) in enumerate(rows):
        benchmark=v*H(w)+bonus
        benchmarks.append(benchmark)
        forced=L[i]
        if i<b-1:
            forced+=E(i,w,q-1)
            bonus+=d[i]*H(c)
            if overlap(i):
                if not (d[i]*(w-c)>=2*d[i+1]*(w-C[i+1])):
                    raise AssertionError('check.py failed at check 94')
                if not (2*a[i+1]>=a[i]):
                    raise AssertionError('check.py failed at check 95')
                forced+=E(i+1,w,Q[i+1])
        gaps.append(N*forced-(N-D)*benchmark)
    if not (gaps[0]==0 and min(gaps[1:])>0):
        raise AssertionError('check.py failed at check 98')
    if show:
        print(f'Ratio {Fraction(N,D)}, {b} types, {sum(W)} rows, last deadline {W[-1]}')
        print('Overlaps starting at:',[i+1 for i in range(b-1) if overlap(i)])
        print('Margins:',gaps)
        print('Minimum after the first:',min(gaps[1:]))
        print('Earlier ratio comparison numerator:',N*6016847-D*10000000)
    return benchmarks,L,gaps


if __name__=='__main__':
    for example in SMALL,STRONG:
        verify(example)
