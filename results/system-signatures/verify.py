"""Exact finite checks of the support and order counterexamples. Python 3.10+."""
from fractions import Fraction as Q
from itertools import permutations
from math import comb, factorial


def system(n, j, k):
    r = n - k + 1
    B = (1 << r) - 1
    J = 1 | (((1 << (j - 1)) - 1) << r)
    return [a & B == B or (a.bit_count() > r and bool(a & J))
            for a in range(1 << n)]


def by_permutation(n, works):
    counts = [0] * n
    for order in permutations(range(n)):
        live = (1 << n) - 1
        for i, bit in enumerate(order):
            live ^= 1 << bit
            if not works[live]:
                counts[i] += 1
                break
    return [Q(c, factorial(n)) for c in counts]


def by_boundary(n, works):
    """Count all directed pivotal edges and their permutation multiplicities."""
    seen = 0
    counts = [0] * n
    for a, state in enumerate(works):
        for e in range(n):
            if a & (1 << e):
                continue
            above = works[a | (1 << e)]
            assert above >= state
            if above > state:
                seen |= 1 << e
                counts[n - a.bit_count() - 1] += 1
    assert seen == (1 << n) - 1
    p = [Q(c, n * comb(n - 1, i)) for i, c in enumerate(counts)]
    assert sum(p) == 1
    return p


def reliability(n, works):
    poly = [0] * (n + 1)
    for a, state in enumerate(works):
        if state:
            m = a.bit_count()
            for i in range(n - m + 1):
                poly[m + i] += (-1)**i * comb(n - m, i)
    return poly


def phi_by_signature(p):
    """The coefficient formula on p. 164, omitting the out-of-range term."""
    n = len(p)
    phi = [Q(0)] * (n + 1)
    for j in range(n):
        for i in range(j, n):
            phi[n - j] += (p[i] * (-1)**(i - j) * comb(n - j - 1, n - i - 1)
                           * comb(n, j) * (n - j))
    return phi


def compare(p, q, u):
    """Survival and density via a mixture of order statistics."""
    n = len(p)

    def values(signature, s, density):
        alive = Q(0)
        pdf = Q(0)
        for i, weight in enumerate(signature, 1):
            alive += weight * sum(comb(n, a) * (1-s)**a * s**(n-a)
                                  for a in range(i))
            pdf += weight * i * comb(n, i) * (1-s)**(i-1) * s**(n-i) * density
        return alive, pdf

    w, f = (5*u-u**3)/4, (5-3*u**2)/4
    y, fy = values(p, u, Q(1))
    x, fx = values(p, w, f)
    # Direct evaluation of the dual at reflected time u.
    dy, dfy = values(q, 1-u, Q(1))
    dx, dfx = values(q, 1-w, f)
    assert Q(1)/u > f/w
    assert dfy/(1-dy) < dfx/(1-dx)
    assert (1-dy, dfy, 1-dx, dfx) == (y, fy, x, fx)
    return (fx/x)/(fy/y), fx/fy


def check(n, j, k):
    works = system(n, j, k)
    dual = [not value for value in reversed(works)]
    p = by_boundary(n, works)
    q = by_boundary(n, dual)
    assert q == p[::-1]
    assert [i for i, z in enumerate(p, 1) if z] == list(range(j, k+1))
    H = [(n-i) * p[i] / sum(p[i:]) for i in range(k)]
    D = [(i+1) * q[i] / sum(q[:i+1]) for i in range(n-k, n)]
    assert H == D[::-1] and H[-2] > H[-1]
    r = n-k+1
    R = reliability(n, works)
    assert R[:r] == [0]*r and R[r] == 1 and R[r+1] > 0
    assert phi_by_signature(p) == [i*c for i, c in enumerate(R)]
    if n <= 6:
        assert by_permutation(n, works) == p
        assert by_permutation(n, dual) == q
    if (n,j,k) in [(4,1,3), (6,1,3), (6,3,4), (7,4,5)]:
        print(f'n={n} support=[{j},{k}]')
        print('p =', *p, '    H =', *H, '    R =', R)
        ratios = [compare(p, q, Q(1, a)) for a in (32, 64)]
        print('HR, LR at t=31/32:', *ratios[0])
        print('HR, LR at t=63/64:', *ratios[1])
        assert all(hr > 1 for hr, _ in ratios)
        assert ratios[0][1] > ratios[1][1]
        if (n, j, k) == (6, 1, 3):
            assert ratios[0][0] == Q(743534853991531, 740828158068905)
        if (n, j, k) == (6, 3, 4):
            assert ratios[0][1] > Q(209, 100) > Q(205, 100) > ratios[1][1]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so assertions remain enabled.")
    total = 0
    for n in range(4, 11):
        for k in range(3, n):
            for j in range(1, k):
                check(n, j, k)
                total += 1
    print(f'PASS for {total} systems and their duals, 4 <= n <= 10.')
