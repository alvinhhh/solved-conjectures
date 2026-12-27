"""Small independent certificates for the envelope and the stated finite examples.

Run with python3 -IB peak.py. Only standard-library integer and rational
arithmetic is needed. All interval operations round outwards.
"""

from bisect import bisect_left, bisect_right
from fractions import Fraction as Q
from itertools import accumulate
from math import comb, floor, ceil



def require(condition, message='exact check failed'):
    if not condition:
        raise AssertionError(message)


SCALE = 10**35


class Box:
    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        require(Q(lo) <= Q(hi))
        self.lo = Q(floor(Q(lo)*SCALE), SCALE)
        self.hi = Q(ceil(Q(hi)*SCALE), SCALE)

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, other):
        other = box(other)
        return Box(self.lo+other.lo, self.hi+other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) + (-self)

    def __mul__(self, other):
        other = box(other)
        v = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Box(min(v), max(v))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = box(other)
        require(other.lo > 0)
        return self * Box(1/other.hi, 1/other.lo)

    def __rtruediv__(self, other):
        return box(other)/self

    def inside(self, a, b):
        require(Q(a) < self.lo <= self.hi < Q(b), (self.lo, self.hi, a, b))


def box(x):
    return x if isinstance(x, Box) else Box(x)


def log(x):
    """Use 2 atanh((x-1)/(x+1)), scaling by powers of 2 when needed."""
    x = box(x)
    require(x.lo > 0)
    if x.hi < 1:
        return -log(1/x)
    if x.hi > 3:
        return log(x/2) + L
    require(x.lo >= 1)
    t = (x-1)/(x+1)
    z = t*t
    term, result = t, Box(0)
    for j in range(50):
        result += 2*term/(2*j+1)
        term *= z
    return result + Box(0, (2*term/(101*(1-z))).hi)


def exp_minus(x):
    require(0 < x.lo <= x.hi < 1)
    term = total = Box(1)
    for i in range(1, 31):
        term = -term*x/i
        total += term
    return total + Box((-term*x/31).lo, 0)


def atan_inv(d):
    t = Q(1, d)
    total = sum((-1)**i*t**(2*i+1)/(2*i+1) for i in range(30))
    return Box(total, total+t**61/61)


L = log(2)
pi = 16*atan_inv(5) - 4*atan_inv(239)
L.inside('0.693', '0.694')
pi.inside('3.14159', '3.14160')
require((L - 1 - log(L)).hi < Q(61, 1000))
require((pi*L/(3*L-1)).lo > 2)


def H(s):
    return log(2/(2-s)) - s*L/(2-s)


def dH(s):
    return (2-s-2*L)/((2-s)*(2-s))


def certify(s, c):
    h, k = H(s), H(1-s)
    for v, sign in ((c.lo, 1), (c.hi, -1)):
        require((sign*(exp_minus(v*h)+exp_minus(v*k)-1)).lo > 0)
    a, b = exp_minus(c*h), exp_minus(c*k)
    f = log(pi*s*(1-s)*c/4)
    df = 1/s - 1/(1-s) - (a*dH(s)-b*dH(1-s))/(a*h+b*k)
    return h*df-f*dH(s), -1-f/(2*h)


def peak():
    left, right = '0.626728181349', '0.626728181350'
    t0, g0 = certify(Box(left), Box('12.996503930581219', '12.996503930581220'))
    t1, _ = certify(Box(right), Box('12.996503930593989', '12.996503930593990'))
    t0.inside('-3.58e-13', '-3.57e-13')
    t1.inside('6.45e-14', '6.46e-14')
    # T increases by the analytic argument. Thus |G'| <= max |T|/(2 min H^2).
    h = H(Box(left, right))
    require(h.lo > Q('0.059'))
    error = (Q(right)-Q(left))*max(-t0.lo, t1.hi)/(2*h.lo**2)
    g = g0 + Box(-error, error)
    g.inside('-8.300335706151', '-8.300335706150')
    print('Peak enclosed in', (left, right), 'with value in (-8.300335706151, -8.300335706150)')


def masses(n, p):
    u, d = p.numerator, p.denominator
    a = [comb(n, j)*u**j*(d-u)**(n-j) for j in range(n+1)]
    require(sum(a) == d**n)
    return a


def failures(m, p, n, q):
    """Locate both edges of every source interval among exact target cuts."""
    a, b = masses(m, p), masses(n, q)
    da, db = sum(a), sum(b)
    cuts = list(accumulate(w*da for w in b))
    bad = []
    left = 0
    for i, weight in enumerate(a):
        right = left + weight*db
        first, last = bisect_right(cuts, left), bisect_left(cuts, right)
        bad.extend((i, j) for j in range(first, last+1) if b[j]*da > weight*db)
        left = right
    require(left == cuts[-1])
    return bad


def examples():
    for m, p, q, n, j, upper, values in (
        (64, Q(396767, 10**6), Q(1, 6), 1286, 366, 1301,
         ('1347.984', '1347.918', '1261.333', '1300.541')),
        (32, Q(15059, 40000), Q(1, 10), 944, 170, 962,
         ('1020.515', '1017.721', '903.523', '961.307')),
    ):
        require(failures(m, p, n, q) == [(m, j)])
        for N in (n+1, upper):
            require(not failures(m, p, N, q))
        for i, (r, s) in enumerate(((p, q), (1-p, 1-q))):
            lead = -m*log(1-r)/H(Box(s))
            corrected = lead - log(m)/(2*H(Box(s)))
            for actual, rounded in ((lead, values[i]), (corrected, values[i+2])):
                actual.inside(Q(rounded)-Q(1, 2000), Q(rounded)+Q(1, 2000))
        print('Competing tails checked for m =', m)
    for m, n, p in (
        (24, 294, Q(271044236159, 500000000000)),
        (64, 784, Q(259945349881, 500000000000)),
        (96, 1175, Q(514081157809, 10**12)),
    ):
        j = n//3
        for d in (-1, 1):
            x = (j-Q(4, 3)-Q(d, 10))/n
            s = 2*x/(1+x)
            b = masses(n, s)
            if d < 0:
                require(sum(b[:j]) < (1-p)**m*sum(b) < b[j])
                require(failures(m, p, n, s) == [(0, j)])
            else:
                require(sum(b[:j]) > b[j])
        print('Both pivot signs checked for m =', m)


if __name__ == '__main__':
    peak()
    examples()
