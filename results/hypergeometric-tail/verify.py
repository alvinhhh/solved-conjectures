"""Exact checks for the hypergeometric minimum. Python 3.10+, no packages."""
from fractions import Fraction as F
from math import ceil, comb, floor

# Each row is (left endpoint, right endpoint, upper bound on candidate).
BANDS = (
    (F(1, 4), F(13, 50), F(13, 50)),
    (F(13, 50), F(11, 40), F(11, 40)),
    (F(11, 40), F(3, 10), F(3, 10)),
    (F(3, 10), F(1, 3), F(8, 25)),
    (F(1, 3), F(3, 8), F(317, 1000)),
    (F(3, 8), F(39, 100), F(338, 1000)),
    (F(39, 100), F(2, 5), F(352, 1000)),
    (F(2, 5), F(21, 50), F(9, 25)),
    (F(21, 50), F(9, 20), F(337, 1000)),
    (F(9, 20), F(1, 2), F(303, 1000)),
)
WIDE = ((F(1, 4), F(1, 2), F(9, 25)),)


def exempt(i, upper, h):
    if h <= F(1, 3):
        return i == (1 if upper else 3)
    if h <= F(2, 5):
        return i == (3 if upper else 5)
    return i in ((3, 5) if upper else (2,))


def products(x, d, length):
    values = [1]
    for t in range(length):
        values.append(values[-1] * (x - t*d))
    return values


def numerator(n, i, j, upper, q, step, c):
    a, d = q.numerator, q.denominator
    w = a*n + (step if upper else -step)
    good = products(w, d, j)
    bad = products(n*d-w, d, i)
    total = products(n*d, d, i)[-1]
    lower = sum(comb(i, t)*good[t]*bad[i-t] for t in range(j+1))
    tail = total - lower if upper else lower
    return c.denominator*tail - c.numerator*total


def check_polynomials():
    count = differences = 0
    for i in range(1, 65):
        start = max(60, 2*i)
        for l, h, c in (BANDS if i < 20 else WIDE):
            for upper in (False, True):
                if i < 20 and exempt(i, upper, h):
                    continue
                first = ceil(i*l)-1 if upper else floor(i*l)
                last = ceil(i*h)-1 if upper else floor(i*h)
                for j in range(first, last+1):
                    boundary = F(j if upper else j+1, i)
                    q = max(l, boundary) if upper else min(h, boundary)
                    step = int(q == boundary)
                    row = [numerator(n, i, j, upper, q, step, c)
                           for n in range(start, start+i+1)]
                    count += 1
                    for order in range(i+1):
                        if row[0] <= 0:
                            raise ArithmeticError((i, l, h, upper, j, order))
                        differences += 1
                        row = [y-x for x,y in zip(row, row[1:])]
    print(count, 'polynomials,', differences, 'positive Newton coefficients')


def cdf_count(n, k, m):
    return sum(comb(m,t)*comb(n-m,k-t) for t in range(m*k//n + 1))


def choices(n, k):
    if 3*k < n:
        return (n-1, 3)
    if 5*k == 2*n:
        return (n-3,)
    if 5*k < 2*n:
        return (n-3, 5)
    return (2, n-5)


def check_pair(n, k):
    vals = {m: cdf_count(n,k,m) for m in range(1,n)}
    cand = choices(n,k)
    if min(vals.values()) != min(vals[m] for m in cand):
        raise ArithmeticError((n,k))
    return [(m, vals[m]) for m in cand], comb(n,k)


def check_small():
    count = 0
    for n in range(2,60):
        for k in range(1,n):
            if 2*k < n < 4*k and 3*k != n:
                check_pair(n,k)
                count += 1
    print(count, 'small pairs checked by direct counts')
    for n,k in [(10,3),(11,3),(11,4),(18,7),(10,4),(12,5),(11,5),
                (100,31),(100,32),(101,40),(101,41)]:
        print((n,k), check_pair(n,k))


if __name__ == '__main__':
    check_small()
    check_polynomials()
