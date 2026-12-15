"""Integer certificates for M_p > 1/8 in degrees 4, 6, 7.

Variables are x=T/S-1, y=S^2-1, z=d-2 and u=cos(angle).
Run with Python 3.8 or newer. No external packages or input files.
"""

from collections import defaultdict
from math import comb, factorial


def require(condition, details):
    if not condition:
        raise ArithmeticError(details)


def a(n, j):
    return factorial(n) // (2**j * factorial(j) * factorial(n - 2*j))


def factors(indices):
    """Ascending z-coefficients of product(d+2i), for d=2+z."""
    v = [1]
    for i in indices:
        v = [r + (2+2*i)*s for r, s in zip([0]+v, v+[0])]
    return v


def convolution(v, w):
    r = [0]*(len(v)+len(w)-1)
    for i, s in enumerate(v):
        for j, t in enumerate(w):
            r[i+j] += s*t
    return r


def angular(p):
    """Return B_l=Q times the l-th harmonic component of K*, in u,z."""
    E = {
        4: [[-1], [2], [4, 1]],
        6: [[-3], [-12, -3], [12, 3], [24, 10, 1]],
        7: [[0], [-3], [0], [6, 1]],
    }[p]
    K = defaultdict(int)
    for i, v in enumerate(E):
        for j, w in enumerate(E):
            for h, c in enumerate(convolution(v, w)):
                for e in range(1+p%2):
                    K[i+j+e, h] += c

    # In u^k the H_l coefficient is a(k,j)/prod_{i=l}^{l+j-1}(d+2i),
    # l=k-2j. In H_l the u^(l-2r) coefficient is
    # (-1)^r a(l,r)/prod_{i=l-1-r}^{l-2}(d+2i).
    # These denominator index sets are disjoint subsets of I.
    I = set(range(p-1))
    B = [defaultdict(int) for _ in range(p+1)]
    target = defaultdict(int)
    for (k, h), c in K.items():
        for t, v in enumerate(factors(I)):
            target[k, h+t] += c*v
        for j in range(k//2+1):
            l = k-2*j
            for r in range(l//2+1):
                omit = set(range(l, l+j)) | set(range(l-1-r, l-1))
                require(omit <= I and len(omit) == j+r, (k,j,r))
                scalar = c*a(k,j)*(-1)**r*a(l,r)
                for t, v in enumerate(factors(I-omit)):
                    B[l][l-2*r, h+t] += scalar*v

    # Check the reconstruction, the normalization, and K(1)=D(d,p).
    D = {
        4: ([10, 7, 1], 2),        # d(d+3)/2
        6: ([42, 41, 12, 1], 6),  # d(d+1)(d+5)/6
        7: ([24, 26, 9, 1], 3),   # d(d+1)(d+2)/3
    }[p]
    for b in B:
        for key, c in b.items():
            target[key] -= c
    require(not any(target.values()), 'harmonic reconstruction')
    require(all(k == 0 and c >= 0 for (k,h),c in B[0].items())
            and B[0][0,0] > 0, 'constant component')
    at_one = defaultdict(int)
    for b in B:
        for (k,h), c in b.items():
            at_one[h] += c*D[1]
    for (k,h), c in B[0].items():
        for i, v in enumerate(D[0]):
            at_one[h+i] -= c*v
    require(not any(at_one.values()), 'Fisher bound')
    return B


def product(fs):
    """Sparse multiplication in the three variables x,y,z."""
    result = {(0,0,0): 1}
    for f in sorted(fs, key=len):
        r = defaultdict(int)
        for (i,j,k), a0 in result.items():
            for (h,m,n), b in f.items():
                r[i+h, j+m, k+n] += a0*b
        result = r
    return result


def radial(p, l):
    """Return C_l(x), proportional to G_l(S(1+x)) with x-independent factor."""
    if l == 0:
        return {(i,0,0): comb(p,i) for i in range(p+1)}
    n = p-l
    m = n//2
    C = defaultdict(int)
    for j in range(m+1):
        for k, v in enumerate(factors(range(l+j, l+m))):
            for h in range(m-j+1):
                for i in range(n-2*j+1):
                    C[i,h,k] += a(n,j)*v*comb(m-j,h)*comb(n-2*j,i)
    return C


def certificate(p):
    B = angular(p)
    C = [radial(p,l) for l in range(p)]
    Czero = [{key:v for key,v in f.items() if key[0] == 0} for f in C]
    rows = defaultdict(lambda: [0]*p)
    for l in range(p):
        delta = {(i-1,j,k):v for (i,j,k),v in C[l].items() if i > 0}
        fs = [delta, delta]
        if l:
            fs.append(C[0])
        for h in range(1,p):
            if h != l:
                fs.extend([C[h], Czero[h]])
        R = product(fs)
        # Subtract one eighth of the degree-zero contribution, then scale by 8.
        weight = 7 if l == 0 else 8
        for (k,t), v in B[l].items():
            if v:
                for (i,j,h), c in R.items():
                    rows[i,j,h+t][k] += weight*c*v
    return {key:r for key,r in rows.items() if any(r)}


def bernstein_matrix(n, a0, b, m):
    """Degree n on [a0/m,b/m], with positive scaling n! m^n."""
    return [
        [m**(n-k)*sum(
            comb(k,i)*a0**(k-i)*(b-a0)**i*comb(j,i)*(factorial(n)//comb(n,i))
            for i in range(min(j,k)+1)
        ) for k in range(n+1)]
        for j in range(n+1)]


def check(p):
    rows = certificate(p)
    points = [-8, -4, -2, -1, 0, 8] if p == 7 else [-8, -4, 0, 8]
    zeros = 0
    checked = 0
    for left, right in zip(points, points[1:]):
        for j, v in enumerate(bernstein_matrix(p-1, left, right, 8)):
            for key, w in rows.items():
                t = sum(x*y for x,y in zip(v,w))
                if t < 0 or (key == (0,0,0) and t == 0):
                    raise ArithmeticError((p,left,right,j,key,t))
                checked += 1
                zeros += t == 0
    require((0,0,0) in rows, 'constant term')
    degrees = tuple(max(col) for col in zip(*rows))
    print(f'p={p}  degrees={degrees}  rows={len(rows)}  '
          f'Bernstein={checked}  zero={zeros}  positive={checked-zeros}')


if __name__ == '__main__':
    for degree in (4,6,7):
        check(degree)
