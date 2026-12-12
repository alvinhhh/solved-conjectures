"""Exact arithmetic checks for Bernstein coefficients of the Bernoulli clock.

Run with Python 3.10+ and no dependencies. The finite sign certificate uses
only integer prefix sums. The independent cross-checks use rational arithmetic.
"""
from fractions import Fraction as Q
from itertools import accumulate, combinations
from math import comb, factorial


def require(test, *where):
    if not test:
        raise ArithmeticError(where)


def sign_certificate():
    # Row r stores (r+1)! times the degree-r Bernstein coefficients of B_r.
    row = [1]
    for r in range(1, 2048):
        prefixes = list(accumulate(row, initial=0))
        total = sum(prefixes)
        row = [(r + 1) * s - total for s in prefixes]
        if r % 2 == 0:
            t = r // 4
            sign = 1 if r % 4 == 2 else -1
            require(sign * row[t] > 0 > sign * row[t + 1], 'crossing', r)
        elif r > 1:
            peak = (3 * (r // 4) if r % 4 == 1 else r // 4 + 1)
            require(row[peak] == max(row) and row.count(row[peak]) == 1,
                    'peak', r)
    print('PASS  1023 even crossings (2..2046) and 1023 odd peaks (3..2047)')


def clock_step(counts, n):
    # Insert two new marks into every pair of final slots. The old hand
    # shifts right at each insertion at or before its current position.
    new = [0] * (2 * n)
    for i, count in enumerate(counts):
        for left, right in combinations(range(2 * n), 2):
            hand = i + (left <= i)
            hand += (right <= hand)
            target = left if hand < left or hand > right else right
            new[target] += count
    return new


def check_clock():
    # Invert the exponential series (exp(z)-1)/z.
    b = [Q(1)]
    counts = [1, 0]
    for n in range(1, 33):
        if n > 1:
            counts = clock_step(counts, n)
        total = factorial(2 * n) // 2**n
        require(sum(counts) == total, 'total', n)
        b.append(-sum(b[n-j] / factorial(j+1) for j in range(1, n+1)))
        for m in {n, 2*n-1}:
            a = [sum(b[n-j] * comb(k, j) / (factorial(j) * comb(m, j))
                     for j in range(min(k, n)+1)) for k in range(m+1)]
            # Reconstruct the entire power polynomial by finite differences.
            differences = a
            for j in range(m+1):
                want = b[n-j] / factorial(j) if j <= n else 0
                require(comb(m, j) * differences[0] == want, 'power', n, m, j)
                differences = [y-x for x, y in zip(differences, differences[1:])]
            if m == 2*n-1:
                for k, count in enumerate(counts):
                    require(2**n * a[k] == 1-Q(2*n*count, total), 'clock', n, k)
            if m == n:
                peak = (n//2, 1 if n == 1 else 3*(n//4), 0, n//4+1)[n % 4]
                c = 1 / a[peak]
                require(c > 0 and min(1-c*x for x in a) == 0, 'multiplier', n)
                if n <= 8:
                    print(f'n={n}  c_n={c}  maximizing k={[i for i,x in enumerate(a) if x == a[peak]]}')
    print('PASS  exact polynomial reconstruction, clock insertion and multipliers (1..32)')


def check_ratios():
    for m in range(1, 41):
        for k in range(m+1):
            q = Q(k, m)
            for j in range(2, m+1):
                pairs = comb(j, 2)
                error = Q(comb(k, j), comb(m, j)) - q**j
                require(-Q(pairs, m) <= error <= 0, 'rough', m, k, j)
                residual = error + Q(pairs, m)*q**(j-1)*(1-q)
                require(abs(residual)*m*m <= pairs**2 + 2*comb(pairs, 2),
                        'second order', m, k, j)
    print('PASS  collision bounds for every 0 <= k <= m, 2 <= j <= m <= 40')


def check_quarter():
    # Independently expand R_j/q^j as a formal series in h = 1/r.
    # Each new factor (1-4*l*h)/(1-l*h) has coefficients 1,-3*l,-3*l^2.
    linear = quadratic = 0
    for j in range(101):
        expected = 27*comb(j, 4) + 12*comb(j, 3) - 3*comb(j, 2)
        require(linear == -3*comb(j, 2) and quadratic == expected,
                'quarter series', j)
        quadratic -= 3*j*linear + 3*j*j
        linear -= 3*j
    # F_{r-d}(1/4) has principal harmonic -2*Re(i^(1+d)) for 4 | r.
    harmonics = [-2*(1, 0, -1, 0)[(1+d) % 4] for d in (2, 3, 4)]
    require(harmonics == [0, -2, 0], 'quarter phase')
    require(2*harmonics[1]*Q(1, 2)**3 == -Q(1, 2), 'pi cubed coefficient')

    # Compare the exact product with its two truncations, using the
    # bounds in (11) without constructing the sequence operator.
    for r in range(4, 101, 2):
        for k in (r//4, r//4 + 1):
            q = Q(k, r)
            for j in range(r+1):
                ratio = Q(comb(k, j), comb(r, j))
                pairs = comb(j, 2)
                err = ratio - q**j + (1-q)*q**(j-1)*pairs/r
                require(abs(err)*2*r*r <= q**(j-2)*pairs**2, 'D2', r, k, j)
                if q == Q(1, 4):
                    coeff = 27*comb(j, 4) + 12*comb(j, 3) - 3*pairs
                    err -= q**j*coeff/r**2
                    require(abs(err)*24*r**3 <= 7*q**(j-3)*pairs**3,
                            'D3', r, k, j)
    print('PASS  quarter series, harmonic sign and exact remainders through degree 100')


def check_constants():
    x = Q(8, 5)
    y = Q(17, 10)
    for z, limit in [(x, 5), (y, 6)]:
        upper = sum(z**j / factorial(j) for j in range(7))
        upper += z**7 / factorial(7) / (1-z/8)
        require(upper < limit, 'exp', z)
    require(5*(x**6 + 12*x**5 + 38*x**4 + 32*x**3 + 4*x**2)/8 < 334, 'L3')
    require(6*(y**4 + 4*y**3 + 2*y**2)/4 < 51, 'L2')
    require(4*64*Q(7, 24)*334 < 25000, 'third bound')
    require(2*51/Q(24, 100)**2 < 1800, 'second bound')
    require(25001 < Q(27, 2)*2048, 'quarter margin')
    print('PASS  rational bounds for the sign estimates')


if __name__ == '__main__':
    check_constants()
    check_clock()
    check_ratios()
    check_quarter()
    sign_certificate()
