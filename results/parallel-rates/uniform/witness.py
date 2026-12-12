"""Verify the first failing size directly from the exponential CDF at t=10^-8."""
from fractions import Fraction as Q
from math import factorial
import json

T = Q(1, 10**8)
B = 1_768_650_000
M = 1_166_904

def check(condition,why):
    if not condition:
        raise ArithmeticError(why)

def bounds(rate):
    x=rate*T
    check(0<x<18, 'series range')
    # At most 18/102 of the previous term after the first omitted one.
    low = sum(x**j / factorial(j) for j in range(1,101))
    high = low+2*x**101/factorial(101)
    return rate/high,rate/low

def score(a,b,m):
    l,L=bounds(a)
    r,R=bounds(b)
    s,S=l+m*r,L+m*R
    low=s-(L*(a+L)+m*R*(b+R))/s
    high=S-(l*(a+l)+m*r*(b+r))/S
    check(0<l<L<10**8 and 0<r<R<10**8,'hazard enclosure')
    check(0<high-low<Q(1,10**30),'precision')
    return low,high

def gap(m):
    l,L=score(1,B,m)
    r,R=score(2,B+1,m)
    return r-L,R-l

def prove():
    low,high=gap(M)
    check(Q(8493,10**12)<low<high<Q(8494,10**12),'counterexample')
    old,old_hi=gap(M-1)
    check(old<old_hi<0,'neighbor')
    return dict(firstDimension=M+1,rate=B,timeDenominator=T.denominator,
          floorScaledGap=low*10**12//1,
          floorScaledNeighbor=old*10**12//1,
          scale=10**12)

if __name__=='__main__':
    print(json.dumps(prove(),sort_keys=True))
