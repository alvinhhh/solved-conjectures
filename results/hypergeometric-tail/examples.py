"""Exact optimizer and small checks independent of the Newton certificate."""
from fractions import Fraction
from itertools import combinations
from math import comb


def optimum(n, sample):
    """Return (minimum inclusive upper tail, one optimal marked size)."""
    if not 1 <= sample <= n:
        raise ValueError("require 1 <= sample <= n")
    if sample == n:
        return Fraction(1), 1
    k = min(sample, n-sample)

    def upper(i, threshold):
        return sum(Fraction(comb(k,t)*comb(n-k,i-t), comb(n,i))
                   for t in range(threshold,i+1)), i

    def lower(i, threshold):
        return sum(Fraction(comb(k,t)*comb(n-k,i-t), comb(n,i))
                   for t in range(threshold+1)), n-i

    if 4*k <= n or 3*k == n or 2*k == n:
        answer = upper(1, 1)
    elif 3*k < n:
        answer = min(upper(1, 1), lower(3, 0))
    elif 5*k < 2*n:
        answer = min(upper(3, 2), lower(5, 1))
    elif 5*k == 2*n:
        answer = upper(3, 2)
    else:
        answer = min(lower(2, 0), upper(5, 3))
    probability, marked = answer
    return probability, (marked if sample == k else n-marked)


def enumerate_small():
    # Directly enumerate subsets, checking inclusive ties by cross multiplication.
    cases = 0
    for n in range(1,13):
        for k in range(1,n+1):
            counts = [0]*(n+1)
            for subset in combinations(range(n),k):
                hits = 0
                for i in range(1,n+1):
                    hits += (i-1 in subset)
                    counts[i] += (hits*n >= i*k)
            value, m = optimum(n,k)
            if not (1 <= m <= n and
                    min(counts[1:]) == counts[m] == value*comb(n,k)):
                raise ArithmeticError((n,k,m,value,counts))
            cases += 1
    print(cases, 'pairs verified by explicit subset enumeration')


if __name__ == '__main__':
    enumerate_small()
    print('n  sample  optimizer  successful subsets  total subsets')
    for n,k in [(10,3),(11,3),(11,4),(18,7),(10,4),(12,5),(11,5),
                (18,11),(12,7),(101,40),(101,41)]:
        value,m = optimum(n,k)
        print(n,k,m,value*comb(n,k),comb(n,k))
