"""Exact potential inequalities for the deadline problem. Python standard library."""

from fractions import Fraction as F
from math import comb

R = F(5188, 3125)
e = 1 - 1/R
L = F(3169, 2000)
M = -F(33, 500)
W = 512
small = (
    0, 16601600, 62971634, 146660168, 251555497, 416460352, 580375860,
    772468966, 1012323170, 1336116783, 1626089972, 1929958261, 2274971495,
    2672123605, 3108835937, 3577912425, 4120271011, 4696529044, 5208050959,
    5755081889, 6339046024, 6974195373, 7668262329, 8379355478, 9145736636,
    9952576461, 10799418858,
)


def potential(q):
    if q < len(small):
        return F(small[q], 10**7)
    return L*q*q + M*q


def triangle(t):
    return t*(t+1)//2


def check_finite():
    # G clears the denominators of e and every potential value.
    G = 10**7*R.numerator
    E = int(e*G)
    phi = [int(G*potential(i)) for i in range(W+1)]
    if not (F(E, G) == e):
        raise AssertionError('barrier.py failed at check 35')
    for i, u in enumerate(phi):
        if not (F(u,G) == potential(i) >= L*i*i+M*i):
            raise AssertionError('barrier.py failed at check 37')
        if 0 < i < len(small):
            if not (u-phi[i-1] <= W*G):
                raise AssertionError('barrier.py failed at check 39')
    count = 0
    for w in range(1,W+1):
        # At step q, k/G is the minimum D(w,p) over 0 <= p < q.
        k = E*triangle(w)
        for q in range(1,w+1):
            k = min(k, E*triangle(w)-G*w*(q-1)+phi[q-1])
            if not (k > 0):
                raise AssertionError('barrier.py failed at check 46')
            d = E*triangle(w)-G*w*q+phi[q]-k
            if d <= 0:
                continue
            # Twice the scaled gap has c^2 and c coefficients A and B.
            A = k*E+d*G
            B = k*(E-2*G*q)+d*G*(3-2*q)
            c = min(w-1, max(q-1, (-B+A)//(2*A)))
            h = triangle(w-q+1)-triangle(c-q+1)
            if not (k * (E * triangle(c) - G * c * q + phi[q]) >= G * d * h):
                raise AssertionError((w, q, c))
            count += 1
    print(f'Finite range w=1..{W} passed, {count} nontrivial quadratic minima.')


def K(z):
    return e*(1+z)/2-(1-M*z)**2/(4*L)


def discriminant_gap(x,z):
    k = K(z)
    j = (2*L*x+M*z-1)**2/(4*L)
    a = e*k+j
    b = (e*z-2*x)*k+(3*z-2*x)*j
    c = 2*k*(L*x*x+M*x*z)-(1-2*x+3*z)*j
    return 4*a*c-b*b


def bernstein(samples):
    """Coefficients of the interpolant at i/n in the degree-n Bernstein basis."""
    n = len(samples)-1
    out = [0]*(n+1)
    for i, v in enumerate(samples):
        # Homogenize the Lagrange factor (n*t-j)/(i-j) in 1-t and t.
        product = [v]
        for j in range(n+1):
            if i == j:
                continue
            a, b = F(-j,i-j), F(n-j,i-j)
            new = [0]*(len(product)+1)
            for h, coefficient in enumerate(product):
                new[h] += a*coefficient
                new[h+1] += b*coefficient
            product = new
        for h, coefficient in enumerate(product):
            out[h] += coefficient/comb(n,h)
    return out


def check_tail():
    if not (K(0) > 0 and K(1) > 0):
        raise AssertionError('barrier.py failed at check 95')
    if not (2*L*F(31,100) < 1 and M < 0):
        raise AssertionError('barrier.py failed at check 96')
    for lo,hi in [(31,54), (54,55), (55,100)]:
        table = []
        for i in range(7):
            x = F(6*lo+(hi-lo)*i, 600)
            table.append(bernstein([discriminant_gap(x,F(j,6*W)) for j in range(7)]))
        lower = min(min(bernstein(row)) for row in zip(*table))
        if not (lower > F(2,10**6)):
            raise AssertionError('barrier.py failed at check 103')
        print(f'x in [{lo}/100,{hi}/100], all 49 coefficients exceed 2/10^6.')


if __name__ == '__main__':
    check_finite()
    check_tail()
