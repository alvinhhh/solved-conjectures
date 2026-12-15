"""Exact independent assignment checks. Standard library, Python 3.9+."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from math import comb, factorial


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


def best(n, scale):
    # Request coordinates in 1/scale units, destinations at scale*j.
    @lru_cache(None)
    def solve(xs, mask):
        if not xs:
            return 0
        x, rest = xs[0], xs[1:]
        candidates = []
        while_mask = mask
        while while_mask:
            bit = while_mask & -while_mask
            j = bit.bit_length() - 1
            d = abs(x - j * scale)
            candidates.append(min(d, n*scale - d) + solve(rest, mask ^ bit))
            while_mask -= bit
        return min(candidates)
    return lambda xs: solve(xs, (1 << n) - 1)


def multi(xs):
    ways = factorial(len(xs))
    for a in Counter(xs).values():
        ways //= factorial(a)
    return ways


def lattice(n):
    solve = best(n, 1)
    total = cases = visits = 0
    observed = [0]*n
    for xs in combinations_with_replacement(range(n), n):
        ways, counts = multi(xs), Counter(xs)
        heights = [0]
        for i in range(n-1):
            heights.append(heights[-1] + counts[i] - 1)
        z = sorted(heights)
        flow = [h - z[n//2] for h in heights]
        local = sum(flow[i] <= 0 <= flow[(i+1) % n] for i in range(n))
        high = max(Counter(z).values())
        require(local <= 2*high, (xs, flow))
        optimum = solve(xs)
        require(optimum == sum(map(abs, flow)), (xs, z, optimum))
        for k in range(1, n):
            observed[k] += ways * (z[k]-z[k-1])
        cases += ways
        total += ways * optimum
        visits += ways * high
    require(cases == n**n, cases)
    exact = 0
    for k in range(1, n):
        gap = comb(n, k) * k**k * (n-k)**(n-k)
        require(observed[k] == gap, (n, k, observed[k], gap))
        exact += min(k, n-k) * gap
    require(total == exact, (n, total, exact))
    return F(total, cases), F(visits, cases)


def fine(n, scale):
    solve = best(n, scale)
    total = cases = 0
    for xs in combinations_with_replacement(range(n*scale), n):
        ways = multi(xs)
        cases += ways
        total += ways * solve(xs)
    require(cases == (n*scale)**n, cases)
    return F(total, scale*cases)


def gap_control(xs):
    # The expectation identity also applies without closing the walk.
    m = len(xs)
    sums, gaps = [0]*(m+1), [0]*(m+1)
    for row in permutations(xs):
        z = [0]
        for j, step in enumerate(row, 1):
            z.append(z[-1] + step)
            sums[j] += max(0, z[-1])
        z.sort()
        for k in range(1, m+1):
            gaps[k] += z[k] - z[k-1]
    for k in range(1, m+1):
        j = m+1-k
        neg = sums[j] - factorial(m-1)*j*sum(xs)
        require(gaps[k] == F(sums[k],k) + F(neg,j), (xs,k))


if __name__ == "__main__":
    for n in range(3, 9):
        r, ell = lattice(n)
        print(n, comb(2*n-1, n), n**n, r)
        if n <= 5:
            # Evenly spaced finer inputs with symmetric nearest rounding.
            f = fine(n, 3)
            require(r <= f <= r + F(4, 9)*ell, (n, r, f, ell))
            print("  thirds:", f)
    for row in [(-3, -2, 1, 5), (0, 0, 3, -2, 1), (5, 0, -1, -1, -1, -2),
                (3, 7, -5, 0, 2, -5, 2), (1, 1, 1, 1)]:
        gap_control(row)
    print("finite assignment, finer grids and exchangeable gaps passed")
