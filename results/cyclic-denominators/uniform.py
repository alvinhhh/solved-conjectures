"""Exact word certificates and grid tests for the one-word construction."""
from itertools import product
from math import gcd, lcm

C = (2, 3, 4, 5, 6, 3)


def require(test, *details):
    if not test:
        raise ValueError(*details)


def word(i):
    n, r = divmod(i, 6)
    return (C[r] << n) - 2 - i + 4 * ((i + 1) // 6)


def convolution(a, b):
    return [min(a[i] + b[k-i] for i in range(max(0, k-len(b)+1), min(k+1, len(a))))
            for k in range(len(a) + len(b) - 1)]


FIRST = {
    (2, True):  (0,) * 7 + (1, 2, 3, 4, 5),
    (2, False): (0, -4, -3, -2, -1, 0, 0, 1, 2, 4, 5, 5),
    (3, True):  (0,) * 13 + (1, 2, 3, 4, 5),
    (3, False): (0, -4, -2, -1, -1, 0, -4, -3, -2, -1, 0, 0, 0, 1, 4, 5, 5, 5),
}


def hand_cost(h, index):
    """The scalar minima in WORD.md, independent of tuple enumeration."""
    n, t = divmod(index, 6*h)
    if n == 0:
        return 0
    x, y = (1 << n)-1, (1 << (n-1))-1
    best = (t-4*min(h, t//5))*x
    for z in range(1, h):
        m, deficit = h-z, 5*z-t
        if 0 <= deficit <= 6*m:
            blocks = (max(0, deficit-m)+4)//5
            best = min(best, z*x + y*(4*blocks-deficit))
    return h*(2*x-2*n) + best


def certificate():
    # Normalized tuple costs equal (2**n * v + 4*256*j)/256
    # up to a constant common to the whole row.
    for size in (2, 3):
        for initial in (True, False):
            low = 0 if initial else -23 * (size-1)
            index = range(low, 24)
            scaled = {e: C[e % 6] << (8 + e//6) for e in index}
            table = []
            for d in range(6 * size + 1):
                items = []
                for prefix in product(index, repeat=size-1):
                    last = d - sum(prefix)
                    if last in index:
                        p = prefix + (last,)
                        v = sum(scaled[e] for e in p)
                        j = sum((e+1)//6 for e in p)
                        items.append((v, 4*256*j + (1 if initial else 2)*v, p))
                intercept = min(row[1] for row in items)
                slope = min(row[0] for row in items)
                keep = {p for v, z, p in items if z == intercept and
                        (initial or v == slope) and min(p) >= -6 and max(p) <= 6}
                require(keep, 'no common minimizer', size, initial, d)
                require(all(sum(scaled[x] for x in p) <= 18 * 256 for p in keep))
                table.append(keep)
            digits = FIRST[size, initial]
            require(len(digits) == 6*size)
            for d, digit in enumerate(digits):
                require(any(p[0] == digit and (digit+1,) + p[1:] in table[d+1]
                            for p in table[d]),
                        'transfer', size, initial, d)
            if size == 2:
                for i in range(4):
                    require((i, 5) in table[i+5] and
                            {(i+1, 5), (i, 6)} <= table[i+6], 'lower', i)
                require({(4, 5), (5, 4)} <= table[9] and (5, 5) in table[10], 'upper')
                require((5, 5) in table[10] and {(5, 6), (6, 5)} <= table[11])
                if not initial:
                    require({(0, 1), (-4, 5)} <= table[1], 'first recurrence')
                    # The last tie uses 11, which was deliberately excluded above.
                    require((4, 5) in table[9] and
                            scaled[-2]+scaled[11] == scaled[4]+scaled[5] and
                            (-2+1)//6 + (11+1)//6 == (4+1)//6 + (5+1)//6)
    a = [word(i) for i in range(36)]
    b = convolution(a, a)
    for j in range(36):
        require(max(b[:j+1]) <= a[j], 'prefix', j)
    a = [word(i) for i in range(6*40+1)]
    b = convolution(a, a)
    d = convolution(b, a)
    for h, costs in [(2, b), (3, d)]:
        for i, value in enumerate(costs):
            require(hand_cost(h, i) == value, 'word minimum', h, i)
    print('64 rows, 60 transfers, input triangles, ties, 36 prefix bounds '
          f'and {len(b)+len(d)} hand costs passed.')


def vertex(q, F, N):
    """Return integer ordinates in the t coordinate and their common denominator."""
    require(1 <= F <= q//2 and N >= 8 and q >= 320*N)
    H, L = q-F, 6*N
    K = 32 + (H-32) % 3
    D = K+3*L
    p = (H-D)//3
    m = p+L
    require(p >= 2*D and H == 3*m+K, 'room')
    a = [word(i) for i in range(L+1)]
    b = convolution(a, a)
    c = convolution(b, a)
    g = 2**(N-1)-1
    ell = 3*a[L]+K*g
    v = [None]*(H+1)

    def put(i, height):
        require(v[i] in (None, height), 'seam', i)
        v[i] = height

    for t in range(K+1):
        put(t, g*t)
    for j, x in enumerate(c):
        put(D-j, ell-x)
    for t in range(D, p+1):
        put(t, ell)
    for i, x in enumerate(a):
        put(p+i, ell+x)
    for i in range(K+1):
        put(m+i, ell+a[L]+g*i)
    for j, x in enumerate(b):
        put(H-2*p-j, 2*ell-x)
    for t in range(p+D, 2*p+1):
        put(t, 2*ell)
    for i in range(2*p+1):
        put(H-i, 4*ell-v[i])
    # Under reflection, an overwrap triple has argument sum H-F.
    bound = max(v[i]+v[j]+v[H-F-i-j]
                for i in range(H-F+1) for j in range(H-F-i+1))-8*ell
    z = max(3*g*F-4*ell, bound)
    require(z == max(-3*ell, 3*g*F-4*ell), 'tilt', q, F, N)
    total = 4*ell*q + H*z
    u = [q*y+z*i for i, y in enumerate(v)]
    require(u[-1] == total and total > 0)
    require(total % F == 0 or z == bound)
    u = [F*y for y in u] + [total*(q-i) for i in range(H+1, q)]
    unit = gcd(*u)
    den = F*total//unit
    require(den == lcm(F, total//gcd(q, z)), 'least denominator')
    numerators = [x//unit for x in u]
    increments = {x-y for x, y in zip(numerators[1:] + [0], numerators)}
    require(len(increments) == 2*N-1 + (3*g*F < ell), 'slope count')
    return numerators, den, z == bound


def verify(q, F, N):
    """Enumerate every subadditivity inequality and propagate face coverage."""
    require(1 <= F < q)
    u, total, wrap = vertex(q, min(F, q-F), N)
    if F <= q//2:
        u = [u[0], *reversed(u[1:])]
    require(len(u) == q and u[0] == 0 and min(u) == 0 and max(u) == total)
    require(all(u[i]+u[(F-i) % q] == total for i in range(q)))
    require(total >= 2**(N-1), 'size')
    doubled = u + u
    direct = set()
    for i, x in enumerate(u):
        slope = doubled[i+1]-x
        for j, y in enumerate(u):
            delta = x+y-doubled[i+j]
            if delta < 0:
                raise ValueError('subadditivity', q, F, i, j)
            if delta == 0 and doubled[i+j+1]-doubled[i+j] == slope:
                k = (i+j) % q
                if doubled[j+1]-y == slope:
                    direct.update((i, j, k))
                if y-u[j-1] == slope:
                    direct.update((i, (j-1) % q, k))
    missing = set(range(q))-direct
    count = len(missing)
    while missing:
        hits = set()
        for i in missing:
            slope = doubled[i+1]-u[i]
            for j, y in enumerate(u):
                k = (i+j) % q
                if k not in missing and doubled[k+1]-u[k] == slope and u[i]+y == u[k]:
                    hits.add(i)
                    break
                k = (i-j) % q
                if k not in missing and doubled[k+1]-u[k] == slope and u[k]+y == u[i]:
                    hits.add(i)
                    break
        require(hits, 'uncovered', sorted(missing))
        missing -= hits
    print(f'q={q}, F={F}, N={N}, denominator={total}, overwrap active={wrap}, '
          f'direct intervals={len(direct)}, transferred intervals={count}', flush=True)


if __name__ == '__main__':
    certificate()
    for sample in [(2560, 1, 8), (2560, 2, 8), (2560, 3, 8),
                   (2560, 14, 8), (2560, 15, 8), (2560, 16, 8),
                   (2560, 1280, 8), (2560, 2559, 8), (3201, 141, 10)]:
        verify(*sample)
