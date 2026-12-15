"""Independently reconstruct the quantitative certificate by interpolation.

Use the monic harmonic differential equation and exact triangular expansion,
then expand the cleared polynomial in T,S before the variable change.
The sparse certificate under comparison is imported only for its final rows.
"""

from collections import defaultdict
from fractions import Fraction
from math import comb, prod

from pathlib import Path
from runpy import run_path

certificate = run_path(str(Path(__file__).with_name("verify.py")))["certificate"]


def multiply(f, g):
    h = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i+j] += a*b
    return h


def monic(d, l):
    """Solve (1-u^2) H'' - (d-1) u H' + l(l+d-2) H = 0."""
    h = [Fraction(0)]*l + [Fraction(1)]
    for k in range(l-2, -1, -2):
        h[k] = -h[k+2]*(k+2)*(k+1)/((l-k)*(l+k+d-2))
    return h


def harmonics(H, f):
    f = list(f)
    c = [0]*len(f)
    for l in range(len(f)-1,-1,-1):
        c[l] = f[l]
        for j, h in enumerate(H[l]):
            f[j] -= c[l]*h
    if any(f):
        raise ArithmeticError('triangular expansion')
    return c


def as_integer(a):
    if a.denominator != 1:
        raise ArithmeticError(('nonintegral coefficient', a))
    return a.numerator


def angular_and_radial(d, p):
    H = [monic(d,l) for l in range(p+1)]
    m = p//2
    if p % 2:
        E = [(d+4)*v for v in monic(d+2,m)]
    else:
        # Scaled monic Christoffel transform at 1, divided by u-1.
        scale = (d+2) if p == 4 else (d+2)*(d+4)
        ratio = sum(H[m+1])/sum(H[m])
        q = [scale*(v-ratio*w) for v,w in zip(H[m+1], H[m]+[0])]
        E = [-sum(q[:i+1]) for i in range(m+1)]
        if multiply(E,[-1,1]) != q:
            raise ArithmeticError('Christoffel transform')
    K = multiply(multiply(E,E), [1,1] if p%2 else [1])
    Q = prod(d+2*i for i in range(p-1))
    b = harmonics(H, K)
    B = [[as_integer(Q*b[l]*v) for v in H[l]] for l in range(p)]

    # Expand every u^k separately to extract coefficients of (v+u)^p.
    powers = [harmonics(H,[0]*k+[1]) for k in range(p+1)]
    G = [[0]*p+[1]]
    for l in range(1,p):
        n = p-l
        factor = prod(d+2*l+2*j for j in range(n//2))
        G.append([as_integer(Fraction(factor*comb(p,k), comb(p,l))*powers[k][l])
                  for k in range(p,l-1,-1)])
    return B, G


def radial_polynomial(g, h, offset):
    """Return (TS)^offset h(T)h(S) ((g(T)-g(S))/(T-S))^2.

    Use keys (total degree, T degree). Squaring the difference quotient
    convolves two lists of ones of lengths i and j.
    """
    delta2 = defaultdict(int)
    for i, a in enumerate(g):
        for j, b in enumerate(g):
            if i and j and a and b:
                for k in range(i+j-1):
                    ways = min(k+1,i,j,i+j-1-k)
                    delta2[i+j-2,k] += a*b*ways
    for include_t in (True,False):
        out = defaultdict(int)
        for j, v in enumerate(h):
            if v:
                for (t,k), w in delta2.items():
                    out[t+j,k+(j if include_t else 0)] += v*w
        delta2 = out
    return {(t+2*offset,k+offset):v for (t,k),v in delta2.items()}


def at_dimension(d, p):
    B, G = angular_and_radial(d,p)
    rows = defaultdict(lambda:[0]*p)
    for l in range(p):
        h = [1]
        for k in range(1,p):
            if k != l:
                h = multiply(h,G[k])
        r = radial_polynomial(G[l],h,p if l else 0)
        # Substitute T=(1+x)S and remove S^(2(p-1+floor(p/2))).
        temp = defaultdict(int)
        for (t,k), v in r.items():
            y_degree = t//2 - (p-1+p//2)
            if t%2 or y_degree < 0:
                raise ArithmeticError(('S power',t))
            for i in range(k+1):
                temp[i,y_degree] += v*comb(k,i)
        # Convert powers of S^2 into powers of y=S^2-1.
        rxy = defaultdict(int)
        for (i,m), v in temp.items():
            for j in range(m+1):
                rxy[i,j] += v*comb(m,j)
        weight = 8 if l else 7
        for key, v in rxy.items():
            row = rows[key]
            for a, b in enumerate(B[l]):
                row[a] += weight*v*b
    return {key:r for key,r in rows.items() if any(r)}


def check_intervals(p, rows):
    # Use u=(a+b*t)/(m*(1+t)), t >= 0, and clear the denominator.
    intervals = [(-2,-1,2), (-1,0,2), (0,1,1)]
    if p == 7:
        intervals[1:2] = [(-2,-1,4), (-2,-1,8), (-1,0,8)]
    if (0,0,0) not in rows:
        raise ArithmeticError('missing constant row')
    checked = 0
    zero = 0
    for a, b, m in intervals:
        powers = []
        for k in range(p):
            v = [1]
            for j in range(p-1):
                v = multiply(v, [a,b] if j < k else [m,m])
            powers.append(v)
        for v in zip(*powers):
            for key, w in rows.items():
                t = sum(x*y for x,y in zip(v,w))
                if t < 0 or (key == (0,0,0) and t == 0):
                    raise ArithmeticError(('interval',p,key,a,b,m))
                checked += 1
                zero += t == 0
    return checked, zero


def crosscheck(p):
    e = 2 if p == 6 else 1
    degree = p-1+2*e+2*sum(n//2 for n in range(1,p))
    rows = certificate(p)
    if max(k for i,j,k in rows) > degree:
        raise ArithmeticError('degree exceeds interpolation bound')
    for d in range(2,degree+3):
        zpow = [(d-2)**k for k in range(degree+1)]
        value = defaultdict(lambda:[0]*p)
        for (i,j,k), v in rows.items():
            out = value[i,j]
            for a, b in enumerate(v):
                out[a] += b*zpow[k]
        got = {key:r for key,r in value.items() if any(r)}
        if got != at_dimension(d,p):
            raise ArithmeticError(('mismatch',p,d))
    checked, zero = check_intervals(p, rows)
    print(f'p={p}  degree bound={degree}  d=2..{degree+2}  all rows agree  '
          f'interval entries={checked}  zero={zero}')


if __name__ == '__main__':
    for p in (4,6,7):
        crosscheck(p)
