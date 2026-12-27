"""Small exact checks for the density and correlation arguments. Standard library only."""
from fractions import Fraction as F
from math import comb


def det(m):
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


def mass(m, i, j):
    if min(i, j) < 0 or max(i, j) > m:
        return 0
    return sum(comb(m, i)*comb(i, k)*comb(m-i, j-k)
               * 4**k * 6**(i-k) * 4**(j-k) * 12**(m-i-j+k)
               for k in range(max(0, i+j-m), min(i, j)+1))


def limits(n, r, s):
    m, i, j = n-1, r-1, s-1
    p = mass(m, i, j)
    q = [[mass(m-1, i-a, j-b) for a in range(2)] for b in range(2)]
    h = [[1, 2], [1, 2]]
    u = [[4, 2], [6, 2]]
    v = [[2, 2], [4, 3]]
    g = [[n * (p*h[x][y] + m*sum(u[x][b]*q[b][a]*v[y][a]
                                 for b in range(2) for a in range(2)))
          for y in range(2)] for x in range(2)]
    if not (det(g) == 2*n*n*m*(4*m*det(q) - p*q[0][1])):
        raise ArithmeticError('failed check: det(g) == 2*n*n*m*(4*m*det(q) - p*q[0][1])')
    if not (det(g) < 0):
        raise ArithmeticError('failed check: det(g) < 0')
    return g


if not (limits(2, 2, 1) == [[28, 48], [36, 60]]):
    raise ArithmeticError('failed check: limits(2, 2, 1) == [[28, 48], [36, 60]]')
print('n = 2, (2,1) jump determinant:', F(det(limits(2, 2, 1)), 26**4))
print('Negative jump determinants checked:',
      sum(bool(limits(n, r, s)) for n in range(2, 11)
          for r in range(2, n+1) for s in range(1, n)))


def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def integral(a):
    return sum(F(x, i+1) for i, x in enumerate(a))


t, a = [1, -2], [0, 1, -1]
b = mul(t, a)
if not (integral(b) == 0 and integral([0]+b) == F(-1, 60)):
    raise ArithmeticError('failed check: integral(b) == 0 and integral([0]+b) == F(-1, 60)')
if not (integral(mul(a, b)) == 0):
    raise ArithmeticError('failed check: integral(mul(a, b)) == 0')
theta, eps, delta = F(1, 4), F(1, 100), F(1, 20000)
# K2 = uv + (1-u-v)H + H^2. Integrate K2 - uv by separability.
def rho2(alpha, beta):
    parts = [(1, [0, 1]), (alpha, a), (beta, b)]
    return 12*(sum(c*(integral(p)**2-2*integral([0]+p)*integral(p))
                   for c, p in parts)
               + sum(c*d*integral(mul(p, q))**2
                     for c, p in parts for d, q in parts))


gap = rho2(theta, eps)-rho2(theta+delta, 0)
if not (gap > 0 and gap == 12*(eps/1800 + eps**2/210**2
                              -delta/72-(2*theta*delta+delta**2)/900)):
    raise ArithmeticError('failed check: gap > 0 and gap == 12*(eps/1800 + eps**2/210**2 -delta/72-(2*theta*delta+delta**2)/900)')
print('Input rho1 - rho2:', -delta/3)
print('Matched rho1 - rho2, n = 2:', gap)
