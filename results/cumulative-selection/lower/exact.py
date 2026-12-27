"""Determine the exact best ratio of the 23-type example."""

from fractions import Fraction
from coupled import STRONG
from audit import H, margins


def exact():
    _, _, w, q, c, v, pairs = STRONG
    numerator, denominator = v[0], v[1]
    # At this ratio the first margin vanishes and all other margins stay positive.
    N,D = STRONG[:2]
    old, benchmarks = margins(*STRONG)
    caps = []
    for m,g in zip(benchmarks,old):
        if not ((D*m-g)%N == 0):
            raise AssertionError('exact.py failed at check 16')
        caps.append((D*m-g)//N)
    adjusted = [denominator*m-numerator*u for m,u in zip(benchmarks,caps)]
    if not (adjusted[0] == 0 and min(adjusted[1:])>0):
        raise AssertionError('exact.py failed at check 19')

    # Round one quarter of each deadline to the nearest whole slot, ties up.
    p = [(k+2)//4 for k in w[:-1]] + [w[-1]]
    if not (all(a <= b <= k for a,b,k in zip([0]+p,p,w))):
        raise AssertionError('exact.py failed at check 23')
    earned = optimum = 0
    maximum = (Fraction(0),0)
    runner_up = (Fraction(0),0)
    for j,k in enumerate(w):
        a = w[j-1] if j else 0
        old_optimum = optimum
        for t in range(1,k-a+1):
            column = a+t
            level = next((i for i,cut in enumerate(c) if cut>=column),len(w)-1)
            for i in range(j,len(w)):
                picked = min(column,p[i])-min(column,p[i-1] if i else 0)
                earned += picked*v[min(i,level)]
            # Only types j-1 and j can maximize an individual slot in this interval.
            optimum = old_optimum+H(t)*v[j]
            if j:
                diff = v[j-1]-v[j]
                m = a-c[j-1]
                count = min(m-1,t*v[j]//diff)
                optimum += count*t*v[j]-diff*H(count)
                optimum += (c[j-1]+1)*max(0,t*v[j]-m*diff)
            if not (numerator * earned >= denominator * optimum):
                raise AssertionError(column)
            current = (Fraction(optimum,earned),column)
            maximum = max(maximum,current)
            if column>1:
                runner_up = max(runner_up,current)
        if not (optimum == benchmarks[j]):
            raise AssertionError('exact.py failed at check 49')
    if not (maximum == (Fraction(numerator,denominator),1)):
        raise AssertionError('exact.py failed at check 50')
    print('Exact optimal ratio:',maximum[0],'at horizon',maximum[1])
    print('Worst ratio after horizon one:',runner_up[0],'at horizon',runner_up[1])
    print('Minimum adjusted margin after horizon one:',min(adjusted[1:]))


if __name__=='__main__':
    exact()
