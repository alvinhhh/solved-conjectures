"""Reconstruct integer row values from deadlines, cutoffs and count targets."""

from fractions import Fraction
from math import ceil

from coupled import PAIR, STRONG


def H(t):
    return t*(t+1)//2 if t>0 else 0


def levels(N, D, w, q, c, first_level, pairs):
    """Solve each group's one or two linear margin constraints in deadline order."""
    e = Fraction(N-D, N)
    v = [first_level]
    bonus = loss = 0
    j = 0
    while j < len(w)-1:
        k, p, r = w[j], q[j], c[j]
        value = v[j]
        y = e*(value*H(k)+bonus)-loss
        h = H(k-p+1)-H(r-p+1)
        if j not in pairs:
            drops = [y//h+1]
        else:
            u, t, s = w[j+1], q[j+1], c[j+1]
            extra = H(k-t)-H(min(k,s)-t)
            m = H(u-t+1)-H(s-t+1)
            y2 = y+value*(e*(H(u)-H(k))-p*(u-k))
            slope = p*(u-r)-H(p-r-1)-e*(H(u)-H(r))
            # h*d + extra*f > y and m*f > y2 + slope*d.
            determinant = h*m+extra*slope
            if not (determinant > 0):
                raise AssertionError('synthesis.py failed at check 34')
            d = ceil((y*m-extra*y2)/determinant)+1
            f = ceil((y2+slope*d)/m)+1
            drops = [d,f]
        for d in drops:
            if not (0 < d < v[-1]):
                raise AssertionError('synthesis.py failed at check 39')
            v.append(v[-1]-d)
            delta = (w[j+1]-c[j])*v[-1]-(w[j]-c[j])*v[-2]
            if not (delta >= 0):
                raise AssertionError('synthesis.py failed at check 42')
            loss += q[j]*delta + d*H(q[j]-c[j]-1)
            bonus += d*H(c[j])
            j += 1
    return tuple(v)


if __name__ == '__main__':
    for N,D,w,q,c,v,pairs in (PAIR,STRONG):
        if not (levels(N,D,w,q,c,v[0],pairs) == v):
            raise AssertionError('synthesis.py failed at check 51')
        print(f'Reconstructed all {len(v)} levels for {N}/{D}.')
