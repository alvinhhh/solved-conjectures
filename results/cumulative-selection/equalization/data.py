"""Rational input for the 41/19 cumulative selection certificate."""
from bisect import bisect_right
from fractions import Fraction as Q

rho, r, p1 = Q(41, 19), Q(27, 8), Q('1.41')
j, c, s = 1 / r, Q('.281'), Q('1.7748')
v1 = Q('2.885')
n = 36  # number of windows
T0, K0 = 166, 564
Pscale, Wscale, G = 10**5, 10**10, 10**6


def check(test, *why):
    if not test:
        raise ArithmeticError(why)


def mesh():
    """Round the 18/25 power down by integer comparisons."""
    result = [Q(1), p1]
    for i in range(1, n - 1):
        lo, hi = int(p1 * Pscale), int(r * Pscale)
        while lo < hi:
            v = (lo + hi + 1) // 2
            if (Q(v, Pscale) - p1)**25 * (n - 1)**18 <= (r - p1)**25 * i**18:
                lo = v
            else:
                hi = v - 1
        result.append(Q(lo, Pscale))
    return result + [r]


p = mesh()


def weights():
    value = Q(1)
    slopes = [Q(0)] * (n + 1)
    for i in range(n - 1, 0, -1):
        d = p[i + 1] - p[i]
        bound = c - Q(1, 10**7) - (Q('.02') if p[i] >= Q('3.15') else 0)
        slopes[i] = ((r - 1) * value - p[i] + 1) / (bound * p[i] + (r - 1) * d)
        value -= slopes[i] * d
    slopes[0] = value / (p[1] - 1)
    return [int((x - y) * Wscale + Q(1, 2)) for x, y in zip(slopes, slopes[1:])]


raw = weights()
P = [int(x * Pscale) for x in p]
R = sum(z * (x - Pscale) for z, x in zip(raw, P[1:]))
w = [Q(v * Pscale, R) for v in raw]
L = [sum(w[i:], Q(0)) for i in range(n + 1)]
q = [Q(0)]
for x, y, slope in zip(p, p[1:], L):
    q.append(q[-1] + (y - x) * slope)
B = [1 + (x - 1) / v for x, v in zip(p[1:-1], q[1:-1])]
h = 1 / B[0]


def phi(x):
    if x <= 1:
        return Q(0)
    i = bisect_right(p, x) - 1
    return q[i] + L[i] * (x - p[i])


def early(t):
    """G times v_t in the proof."""
    if t <= 1:
        return int(t * v1 * G)
    bump = 40000 if t <= 6 else 16000 if t <= 17 else 5000 if t <= 32 else 0
    return s.numerator * G * (2 * t + 1) // (2 * s.denominator) + bump


def surplus(y, v):
    mass = r * y * y / 2 if y <= j else y - j / 2
    charge = rho * c * y * min(y, max(0, 1 - B[0] * y) / (r - B[0]))
    return (rho - 1) * mass - rho * y * y / 2 + y * v - (1 + j) * v * v / 2 - charge


def preprofile():
    """Initial linear pieces of f through b."""
    b = Q('.509808')
    check(surplus(b - Q(1, G), 1) <= 0 < surplus(b, 1), 'first crossing')
    points = [(Q(0), Q(0)), (j, s * j)]
    for a, u in [(j, h), (h, b)]:
        for t in range(1, 17):
            y = a + (u - a) * t / 16
            lo, hi = G // 2, G
            while lo < hi:
                z = (lo + hi + 1) // 2
                if surplus(y, Q(z, G)) > 0:
                    lo = z
                else:
                    hi = z - 1
            check(lo == G or surplus(y, Q(lo + 1, G)) <= 0, 'maximal ordinate', y)
            points.append((y, Q(lo, G)))
    return points


if __name__ == '__main__':
    print('Knot numerators including 1:', P)
    print('Integer weights:', raw)
    print('Normalization times 100000:', R)
    print('B and phi(2):', B[0], phi(2))
