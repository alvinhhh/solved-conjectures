"""Rational bounds on the optimal continuous tail surplus."""
from fractions import Fraction as Q
from check import b, j, s, p, q, w, L, rho, pieces, logbounds, phi, X, Y


def bracket():
    deficit = [Q(0), Q(0)]
    available = [Q(0), Q(0)]

    def add(bounds, lo, hi, constant, log_factor):
        a, z = logbounds(hi/lo)
        bounds[0] += constant+min(a*log_factor, z*log_factor)
        bounds[1] += constant+max(a*log_factor, z*log_factor)

    for x, y, slope, val in zip(p, p[1:], L, q):
        e = val-slope*x
        for a, z, A, M, D in pieces:
            lo, hi = max(a, 1/y), min(z, b, 1/x)
            if hi <= lo:
                continue
            if not (D == 0):
                raise AssertionError('optimum.py failed at check 21')
            C = M*((1-e)*(A*(hi-lo)+M*(hi**2-lo**2)/2)-slope*M*(hi-lo))
            add(deficit, lo, hi, C, -M*slope*A)
        lo, hi = max(b, 1/y), 1/x
        if hi > lo:
            C = rho*((e-slope)*(hi-lo)-e*(hi**2-lo**2)/2)
            add(available, lo, hi, C, rho*slope)
    for name, interval in [('Deficit', deficit), ('Available', available),
                           ('Surplus', [available[0]-deficit[1], available[1]-deficit[0]])]:
        print(name, 'x 10^9, outward', interval[0]*10**9//1, -((-interval[1]*10**9)//1))
    return available[0]-deficit[1], available[1]-deficit[0]


if __name__ == '__main__':
    lower, upper = bracket()
    if not (Q('.003354422') < lower <= upper < Q('.003354423')):
        raise AssertionError('optimum.py failed at check 36')
    early = s*sum(a*logbounds(x)[1] for a, x in zip(w, p[1:]))
    if not (early-1 < lower):
        raise AssertionError('optimum.py failed at check 38')
    if not (Q('.24')*rho < s*j and Y[X.index(Q('.32'))] > Q('.61')):
        raise AssertionError('optimum.py failed at check 39')
    if not ((Q('.61')*(Q('.61')-s*j)*(1-phi(1/Q('.32')))
            < Q('.10')*rho*Q('.30')*phi(1/Q('.70')))):
        raise AssertionError('optimum.py failed at check 40')
