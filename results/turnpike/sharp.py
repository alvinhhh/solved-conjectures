"""Small independent Bellman check. A residual of zero is absent."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb


def trial(m, k, p):
    @lru_cache(None)
    def value(n, residuals):
        if not n:
            return Fraction(max(max(residuals, default=0), (sum(residuals)+m-1)//m))
        return min(costs(n, residuals).values())

    def costs(n, residuals):
        slots = min(m, n+len(residuals))
        best = {}
        for b in range(max(0, slots-len(residuals)), min(n, slots)+1):
            for run in combinations(range(len(residuals)), slots-b):
                left = [r-(i in run) for i,r in enumerate(residuals)]
                keep = [r for r in left if r]
                c = 1 + sum(comb(b,j)*(1-p)**j*p**(b-j) *
                            value(n-b, tuple(sorted(keep+[k]*j)))
                            for j in range(b+1))
                best[b] = min(c, best.get(b, c))
        return best

    boundary = k*(m-1)
    count = 0
    for n in [boundary+1, boundary+2]:
        for size in range(1, 4):
            for r in combinations_with_replacement(range(1, k+1), size):
                a = costs(n,r)
                if a[m] != min(a.values()):
                    raise ArithmeticError((m,k,p,n,r,a))
                count += 1
    if k == 1:
        for n in range(1,m):
            for d in range(m-n,m+2):
                a = costs(n,(1,)*d)
                if a[n] != min(a.values()):
                    raise ArithmeticError((m,k,p,n,d,a))
                count += 1
    elif p == 1-Fraction(1, 2*k*boundary):
        a = costs(boundary,(k,))
        if not a[m-1] <= k+Fraction(1,2) < k+1 <= a[m]:
            raise ArithmeticError((m,k,p,boundary,a))
        print(f'm={m} k={k} p={p} N={boundary} first tests and optimal costs: {a}')
    return count


if __name__ == '__main__':
    total = 0
    for m,k in [(2,1), (3,1), (4,1), (3,2), (3,3), (4,2)]:
        for p in [Fraction(1,5), Fraction(1,2), 1-Fraction(1,2*k*k*(m-1))]:
            total += trial(m,k,p)
    print(f'{total} LAT comparisons passed, 3 sharpness checks passed')
