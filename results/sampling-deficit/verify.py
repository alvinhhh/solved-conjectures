"""Exact subset checks for the finite-population standard deviation bounds."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, isqrt
from collections import Counter


def variance(xs):
    n = len(xs)
    return F(sum((x-y)**2 for x, y in combinations(xs, 2)), n*n)


def distribution(xs, n):
    # combinations of ordered positions preserve multiplicities of equal values.
    return Counter(variance(sub) for sub in combinations(xs, n))


@lru_cache(None)
def small_log(x):
    # log(x)=2 atanh((x-1)/(x+1)) with a geometric tail bound.
    if not (1 <= x <= 2):
        raise ArithmeticError('failed: 1 <= x <= 2')
    r = (x-1)/(x+1)
    lower = sum(2*r**j/j for j in range(1, 26, 2))
    return lower, lower + 2*r**27/(27*(1-r*r))


@lru_cache(None)
def log_bounds(x):
    if not (x >= 1):
        raise ArithmeticError('failed: x >= 1')
    power = 0
    while x > 2:
        power += 1
        x /= 2
    return tuple(a + power*b for a, b in zip(small_log(x), small_log(F(2))))


def gap_squared_upper(pop, sample):
    if not (0 <= sample <= pop):
        raise ArithmeticError('failed: 0 <= sample <= pop')
    scale = 10**8
    root = isqrt((pop*sample*scale**2)//1)
    return pop + sample - 2*F(root, scale)


def witnesses():
    pop = variance((0,)*9+(1,))
    counts = distribution((0,)*9+(1,), 9)
    if not (counts == {F(0): 1, F(8, 81): 9}):
        raise ArithmeticError('failed: counts == {F(0): 1, F(8, 81): 9}')
    if not (pop == F(9,100) and F(2,81)*log_bounds(F(32))[1] < pop):
        raise ArithmeticError('failed: pop == F(9,100) and F(2,81)*log_bounds(F(32))[1] < pop')
    if not (pop < F(8,81) and F(1,10) > F(3,32)):
        raise ArithmeticError('failed: pop < F(8,81) and F(1,10) > F(3,32)')
    print("N=10, one outlier, failure probability 1/10 > 3/32")
    if not (F(27,10)**7 > 32**2):
        raise ArithmeticError('failed: F(27,10)**7 > 32**2')
    for N in range(3,1001):
        lo, hi = log_bounds(F(3*N))
        lhs = F((N-1)**3, 2*N**2)
        if N < 10:
            if not (lhs < lo):
                raise ArithmeticError('failed: lhs < lo')
        else:
            if not (lhs > hi):
                raise ArithmeticError('failed: lhs > hi')
    for N in range(5,1001):
        left = (3*N)**(N-3)
        right = 2**(N-3)*(N-1)**(N-1)
        if not (left != right and ((left > right) == (N >= 14))):
            raise ArithmeticError('failed: left != right and ((left > right) == (N >= 14))')
    print("one-omission threshold 10 and two-omission transition 14 checked through N=1000")
    if not (sum(F(5**k, factorial(k)) for k in range(7)) > 96):
        raise ArithmeticError('failed: sum(F(5**k, factorial(k)) for k in range(7)) > 96')
    threshold_upper = F(2*5, 15**2)
    for xs in [(0,)*15+(1,), tuple(F(i, 10000) for i in range(15))+(1,)]:
        counts = distribution(xs, 15)
        pop = variance(xs)
        # For these examples all other sample variances exceed the population's.
        if not (counts[min(counts)] == 1 and sum(counts.values()) == 16):
            raise ArithmeticError('failed: counts[min(counts)] == 1 and sum(counts.values()) == 16')
        if not (all(v > pop for v in counts if v != min(counts))):
            raise ArithmeticError('failed: all(v > pop for v in counts if v != min(counts))')
        if not (pop > F(23,100)**2 and min(counts) < F(1,100)**2):
            raise ArithmeticError('failed: pop > F(23,100)**2 and min(counts) < F(1,100)**2')
        if not (F(22,100)**2 > threshold_upper):
            raise ArithmeticError('failed: F(22,100)**2 > threshold_upper')
        if not (F(1,16) > F(1,32)):
            raise ArithmeticError('failed: F(1,16) > F(1,32)')
        print('N=16, distinct values', len(set(xs)), 'failure probability 1/16 > 1/32')
    N, n, K = 10000, 7500, 25
    p = F(comb(N-n,K),comb(N,K))
    rho = F(N-n,N)*(1+F(1,n))
    if not (F(K*(N-K), N*N) > 2*rho*log_bounds(6/p)[1]/n):
        raise ArithmeticError('failed: F(K*(N-K), N*N) > 2*rho*log_bounds(6/p)[1]/n')
    print('f=3/4, N=10000, K=25, delta=P(miss)/2, violation certified')


def threshold():
    low, high = F(71533, 100000), F(71534, 100000)
    if not (low < 2*(1-low)*log_bounds(1/(1-low))[0]):
        raise ArithmeticError('failed: low < 2*(1-low)*log_bounds(1/(1-low))[0]')
    if not (high > 2*(1-high)*log_bounds(1/(1-high))[1]):
        raise ArithmeticError('failed: high > 2*(1-high)*log_bounds(1/(1-high))[1]')
    print('critical sampling fraction strictly between 0.71533 and 0.71534')


def check_bound():
    populations = tails = equalities = subsets = 0
    for N in range(2, 9):
        for middle in combinations_with_replacement([0, F(1,2), 1], N-2):
            xs = (0,)+middle+(1,)
            populations += 1
            pop = variance(xs)
            for n in range(1,N):
                q = F(N-n,N)
                counts = distribution(xs, n)
                subsets += sum(counts.values())
                if not (sum(counts.values()) == comb(N,n)):
                    raise ArithmeticError('failed: sum(counts.values()) == comb(N,n)')
                cumulative = 0
                for v in sorted(counts):
                    if v >= pop:
                        break
                    cumulative += counts[v]
                    p = F(cumulative,comb(N,n))
                    # Test every positive jump threshold with rational enclosures.
                    # Squaring the claimed inequality gives log(2/p^2) >= 2N t^2 L.
                    tails += 1
                    upper = gap_squared_upper(pop, v)
                    # Scaled deletion bound with optimized finite multiplier.
                    gamma = F(N-1, N)
                    if not (gamma*log_bounds(2/p)[0] > N*upper*log_bounds(1/q)[1] or (
                        N == 2 and p == 1 and upper == F(1, 4))):
                        raise ArithmeticError("scaled deletion bound")
                    if N == 2:
                        if not (q == F(1,2) and p == 1 and 2*N*upper == 1):
                            raise ArithmeticError('failed: q == F(1,2) and p == 1 and 2*N*upper == 1')
                        equalities += 1
                    else:
                        if not (log_bounds(2/p**2)[0] > 2*N*upper*log_bounds(1/q)[1]):
                            raise ArithmeticError('failed: log_bounds(2/p**2)[0] > 2*N*upper*log_bounds(1/q)[1]')
    print('populations',populations,'subsets',subsets,'positive tail thresholds',tails,
          'equalities',equalities)


if __name__ == '__main__':
    witnesses()
    threshold()
    check_bound()
