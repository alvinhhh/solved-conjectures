"""Exact counts by port permutations, formal logarithms, and unlabelled words."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial as fact

N = 20


def multiply(a, b):
    out = Counter()
    for (i, j), u in a.items():
        for (k, l), v in b.items():
            if i + k <= N:
                out[i + k, j + l] += u*v
    return out


def fixed(partial):
    """Burnside by cycle multiplicity. Use the distinguished-cycle recurrence."""
    d = 1 if partial else 2
    total = {(i, 0): 1 for i in range(0, N + 1, d)}
    for ell in range(1, N + 1):
        b = int(partial) + int(ell % 2 == 0)
        # The power of z records which free cycles use an extra hook.
        u = [Counter({0: 1}), Counter({0: b, 1: int(partial)})]
        for k in range(2, N//ell + 1):
            row = Counter()
            for j, count in u[k-1].items():
                row[j] += b*count
                if partial:
                    row[j+1] += count
            for j, count in u[k-2].items():
                row[j] += (k-1)*ell*count
            u.append(row)
        factor = {}
        for c in range(N//ell + 1):
            for h in range(c + 1):
                size = ell*(2*c-h)
                if size > N:
                    continue
                base = Q(comb(c,h)**2 * fact(h) * ell**h, ell**c * fact(c))
                for i, a in u[c-h].items():
                    for j, bcount in u[c-h].items():
                        degree = size + ell*(i+j)
                        if degree <= N and a*bcount:
                            key = (degree, ell*c)
                            factor[key] = factor.get(key, Q(0)) + a*bcount*base
        total = multiply(total, factor)
    return total


def closed(partial):
    """Expand log F by geometric series, then solve xF'=(x log(F)')F."""
    d = 1 if partial else 2
    log = Counter({(d*t, 0): Q(1,t) for t in range(1, N//d + 1)})
    for ell in range(1, N + 1):
        b = int(partial) + int(ell % 2 == 0)
        for t in range(1, N//ell + 1):
            log[ell*t, ell*t] += Q(1,t)
        # v^j = (x^2 y)^(ell*j) (1-(xy)^ell)^(-j)
        for j in range(1, N//(2*ell) + 1):
            weights = [Q(b*b,ell) + (Q(1,j) if j%2 == 0 else 0)]
            if partial:
                weights.extend((Q(2*b,ell), Q(1,ell)))
            for extra, weight in enumerate(weights):
                if weight:
                    for t in range(N//ell - 2*j - extra + 1):
                        log[ell*(2*j+t+extra),ell*(j+t)] += weight * comb(j+t-1,t)
    f = [Counter({0: Q(1)})]
    for n in range(1, N + 1):
        row = Counter()
        for (i,j), coeff in log.items():
            if i <= n:
                for r, a in f[n-i].items():
                    row[j+r] += Q(i,n)*coeff*a
        f.append(row)
    return {(n,r): a for n,row in enumerate(f) for r,a in row.items()}


def components(partial):
    """Enumerate connected binary words of cost <= N, then take multisets."""
    types = Counter({(1 if partial else 2, 0): 1})
    for r in range(1, N + 1):
        for s in range(min(r-1,N-r) + 1):
            for breaks in combinations(range(1,r),s):
                starts = (0,) + breaks
                ends = breaks + (r,)
                for first in (0,1):
                    w = ''.join(str((first+i)%2)*(b-a)
                                for i,(a,b) in enumerate(zip(starts,ends)))
                    rev = ''.join('1' if a=='0' else '0' for a in reversed(w))
                    if w > rev:
                        continue
                    if partial and r+s+1 <= N:
                        # Two free ends, each plain or hooked, modulo reversal
                        # when the word equals its reversed complement.
                        for extra, mult in enumerate((1, 1 if w == rev else 2, 1)):
                            if r+s+1+extra <= N:
                                types[r+s+1+extra,r] += mult
                    size = r+s+(w[0] != w[-1])
                    if size <= N and all(w <= z[i:]+z[:i]
                                         for z in (w,rev) for i in range(1,r)):
                        types[size,r] += 1
    a = {(0,0):1}
    for (size,r), count in sorted(types.items(),reverse=True):
        b = {(size*k,r*k):comb(count+k-1,k) for k in range(N//size+1)}
        a = multiply(a,b)
    return a


if __name__ == '__main__':
    for partial in (True,False):
        f, g, h = fixed(partial), closed(partial), components(partial)
        if dict(f) != g or dict(h) != g:
            raise ValueError('series mismatch')
        small = ([1, 2, 5, 12] if partial else [1, 1, 3, 4])
        if any(sum(h[i,r] for r in range(i+1)) != count for i, count in enumerate(small)):
            raise ValueError('direct small conjugacy counts disagree')
        print('partial' if partial else 'ordinary', 'Burnside = closed = words')
        print('degree total ranks_0_through_n')
        for n in range(N+1):
            row = [h[n,r] for r in range(n+1)]
            print(n,sum(row),','.join(map(str,row)))
