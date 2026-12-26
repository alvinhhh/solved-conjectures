"""Rational construction audit. Run with python3 -IB verify.py."""
from fractions import Fraction as F
from math import comb, lcm


def profiles(caps, k):
    if len(caps) == 1:
        if 0 <= k <= caps[0]:
            yield (k,)
        return
    for i in range(max(0, k - sum(caps[1:])), min(k, caps[0]) + 1):
        for tail in profiles(caps[1:], k - i):
            yield (i,) + tail


def check(b, q):
    global families, tested
    p, k = len(b), sum(b) + q
    d = tuple(k - 1 - 2*t for t in b)
    m = tuple((p - 2)*t + q - 1 for t in b)
    D = sum(m)
    if not (min(d) > 0 and D == sum(d) and all(u > t for u, t in zip(m, b))):
        raise AssertionError("Failed check at original line 22")
    weights = [lcm(*d)//s for s in d]

    # Unnormalized columns D e_i - m in the metric diag(lcm(d)/d_i).
    def norm(z):
        return sum(w*t*t for w, t in zip(weights, z))

    def vector(t):
        return tuple(D*u - sum(t)*v for u, v in zip(t, m))

    one, = {norm(vector(tuple(int(i == j) for j in range(p)))) for i in range(p)}
    if not (one > 0 and norm(vector(m)) == 0):
        raise AssertionError("Failed check at original line 33")
    H = sum(F(D, s) for s in d)
    B = (H - (p - 2*q)**2)/(H - (p - 2)**2)
    a, j = divmod(k - q, p)
    c = k - 2*a - 1
    L = F(q*(p - q), p - 1)
    optimum = L if j == 0 else 1 + (L - 1)/(1 + F(j*(p - j), (p - 1)*c*(c - 2)))
    if not (B <= optimum and (B == optimum) == (max(b) - min(b) <= 1)):
        raise AssertionError("Failed check at original line 40")

    for exceptional in range(1 + (2*q == p + 1)):
        cap = tuple(2*t + 1 for t in b) if exceptional else m
        w = tuple(-v for v in vector(cap))  # forced by zero sum
        if exceptional:
            if not (sum(cap) == 2*k - 1 and norm(w) <= one):
                raise AssertionError("Failed check at original line 46")
            if not (tuple((p - 2)*v for v in w) == vector((1,)*p)):
                raise AssertionError("Failed check at original line 47")
            if not ((norm(w) == 0) == (max(b) == min(b))):
                raise AssertionError("Failed check at original line 48")
        families += 1
        spectrum = set()
        for eta in range(exceptional + 1):
            hits = 0
            for t in profiles(cap, k - eta):
                num = norm(tuple(u + eta*v for u, v in zip(vector(t), w)))
                gap = num*B.denominator - one*B.numerator
                if not (gap >= 0 and (gap == 0) == all(x-y in (0, 1) for x, y in zip(t, b))):
                    raise AssertionError("Failed check at original line 56")
                hits += gap == 0
                tested += 1
                spectrum.add(num)
            if not (hits == comb(p, q - eta)):
                raise AssertionError("Failed check at original line 60")
        if exceptional and (p, k) == (5, 4):
            if not ({F(z, one) for z in spectrum} == {F(11, 8), F(25, 4)}):
                raise AssertionError("Failed check at original line 62")
    return B


families = tested = 0
for p in range(4, 8):
    r = p//2
    for k in range(4, p + 4):  # all residues
        vals = {}
        for q in sorted({r, p-r}):
            a, j = divmod(k - q, p)
            vals[q] = check((a + 1,)*j + (a,)*(p - j), q)
        h = k % p
        if not ({q for q, v in vals.items() if v == max(vals.values())} == (
            {r, p-r} if h == 0 else {r if h <= r else p-r})):
            raise AssertionError("Failed check at original line 75")
for b, q in [((0,)*4, 2), ((0,)*5, 3), ((2,1,1,0), 2), ((2,1,0,0,0), 3)]:
    check(b, q)
print(f"PASS: {families} families, {tested} feasible count profiles")
