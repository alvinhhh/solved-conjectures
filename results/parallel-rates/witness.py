"""Independent integer certification by direct differentiation of the CDF polynomial."""
from collections import Counter
from fractions import Fraction as Q
from math import comb
import json

A=(1000,)+(1001,)*7+(1280,)*13
B=(1001,)*8+(1281,)*13


def check(ok):
    if not ok:
        raise ArithmeticError("21-component identity failed")


def polynomial(rates):
    coefficients={0:1}
    for r,m in Counter(rates).items():
        expanded=Counter()
        for degree,v in coefficients.items():
            for i in range(m+1):
                expanded[degree+r*i]+=v*(-1)**i*comb(m,i)
        coefficients=expanded
    return coefficients


def log_slope(rates):
    # For F(t) = sum c_j e^(-jt), compare F''/F' at t = log(100/99).
    c=polynomial(rates)
    check(c[0]==1 and sum(c.values())==0)
    degree=sum(rates)
    first=second=0
    for j,v in c.items():
        if j and v:
            part=j*v*99**j*100**(degree-j)
            first -= part
            second += j*part
    check(first>0)
    return second,first


def score(rates):
    r=Q(100,99)
    w={a:Q(a)/(r**a-1) for a in set(rates)}
    t=sum(w[a] for a in rates)
    return t-sum(w[a]*(a+w[a]) for a in rates)/t


def main():
    check(sorted(A)==list(A) and sorted(B)==list(B) and min(A)>0)
    check(len(A)==len(B)==21)
    check(tuple(b-a for a,b in zip(A,B))==(1,)+(0,)*7+(1,)*13)
    floors=[]
    for rates in [A,B]:
        n,d=log_slope(rates)
        h=score(rates)
        check(n*h.denominator==d*h.numerator)
        floors.append((n*10**9)//d)
    check(floors==[-1031695136863,-1031694303118])
    check(1200*(floors[0]+1-floors[1]) < -10**9)
    out=dict(t='log(100/99)',lambdaMultiplicities=Counter(A),muMultiplicities=Counter(B),
             floorTimesBillion=floors,strictUpperBound='-1/1200',
             exactlyAgreed=['direct CDF polynomial','logarithmic differentiation'])
    print(json.dumps(out))


if __name__=='__main__':main()
