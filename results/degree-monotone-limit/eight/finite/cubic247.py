"""Exact checks of the local bounds in CUBIC.md. No graph search."""
from fractions import Fraction as F
from itertools import product


def require(ok, *data):
    if not ok:
        raise ArithmeticError(data)


limit = 12 * 247
left = 140
reserve, low = F(1827, 2), F(431, 2)
require(reserve - 609 >= low, "direct high")
require(4 * 1857 - 2 * 3684 + 2 * 401 - 2 * 431 == 0, "row")

# Isolated entrances on induced cubic paths. The cases of Z and Y are separate.
direct = reserve - 609 + 431
require(60 + 3*431 + reserve + direct == 3002 > limit, "three cubic path")
require(60 + 3*431 + 2*direct == limit - left, "two direct highs")
costs = {}
for n in range(1, 7):
    for a, b in ((0, 0), (1, 0), (1, 1)):
        if (n <= 2 and a + b == 2) or (n == 6 and a + b):
            continue
        raw, extra = -(a + b) * reserve, (a + b) * low
        for j in range(n):
            i = a * (j == 0) + b * (j == n - 1)
            h = 3 - (j > 0) - (j < n - 1) - i
            g = max(j + 1 + a, n - j + b)
            raw += 624 + 1233 * h - 1842 * i
            if g == 6:
                raw -= 1293 * h
            else:
                extra += (401 if g == 5 else 431) * h
        costs[n, a+b] = raw, raw + extra
for n in range(3, 7):
    require(n * (1857 - 1293 * (n == 6)) > limit, "cycle", n)
require({k: v for k, v in costs.items() if v[0] <= limit} == {
    (1, 1): (F(669, 2), 1412), (2, 1): (F(4383, 2), 3700),
    (3, 2): (60, 1784), (4, 2): (1917, 4012), (5, 2): (1188, 2852)
}, "path costs", costs)
require(limit - 2852 == 112 and limit - 2 * 1412 == left
        and 1412 + 1784 > limit and 3 * 1412 > limit, "coexistence")

require(1293 == 3 * 431 and 2 * 401 + 431 == 1233, "peaks")
require(2 * 1827 - 2466 == 1188 and 2466 - 2 * 1129 > left, "two highs")
require(3 * 1827 - 1233 == 4248 and 3 * 1129 - 1233 == 2154
        and 2 * 1827 + 683 - 1233 == 3104, "end peaks")

sides = []
for b in range(1, 5):
    for t in range(5 - b):
        for h in range(5 - b - t):
            k = 4 - b - h - t
            budget = 3081 * b + 1233 * (t + h)
            if t == 0:
                r = budget - k * 431 - 2154 * h
                require(r == 3512 * b - 490 * h - 1724 and r >= 318, "short", b, h)
                continue
            if h == 0:
                for m in range(t + 1):
                    r = budget - 2132 * m - 1188 * (t - m) - (431 if m == t else 1307) * k
                    if m < t:
                        require(r == 4388*b + 1352*t - 944*m - 5228 and r >= 512, "center", b, t, m)
                    else:
                        require(r == 3512*b - 468*t - 1724 and r >= 384, "all arms", b, t)
            r = budget - 3223*k - 4248*h - 1188*t
            require(r == 6304*b + 208*h + 3268*t - 12892, "six", b, t, h)
            if b >= 2 or t >= 3:
                require(r >= 2984, "large", b, t, h)
            elif t == 2:
                require(r == -52 + 208*h and
                        r + (0 if h else min(1188, 3223-1827)) > left, "two", h)
            else:
                require(r + 1188 == -2132 + 208*h, "arm", h)
            if t == 1:
                for d, u in product(range(k+1), range(h+1)):
                    if d + u == 0:
                        continue
                    c = budget - 431*d - 1827*(k-d) - 3104*u - 4248*(h-u)
                    sides.append((b, h, d, u, c))

small_pairs = set()
for x, y in product(sides, repeat=2):
    if x[2:4] == y[2:4] == (0, 1):  # forbidden unique suppliers
        continue
    value = x[-1] + y[-1]
    require(value >= 0, "deficit", x, y)
    if value <= left:
        small_pairs.add(tuple(sorted((x, y))))
require(small_pairs == {((1, 2, 0, 1, -572), (1, 2, 0, 2, 572))}, small_pairs)
require(min(615-431, 2*431, 683-431, 1827-1307, reserve-low-349,
            683-(349-15), 431) > left, "slack")

# In each case Q=3J+q. Check the two congruences and, independently,
# the weaker count 3M >= 2Q-2 via the affine degree identities.
for path, a, f, q, const in [(True, 2, 5, 3, 10), (False, 0, 4, -4, 817)]:
    require(q == 4*a-f and (2*q-2) % 3 != 0, "congruence", q)
    for R, J, M in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)):
        Z = 4*(R+a) + 3*J - 4*R - f + 9*M
        Y = 3*M
        n2 = 2*R + Z + F(Y+2, 2)
        n3 = 4*R + Z + Y + (5 if path else 2)
        n4 = R + a + J + 6*M
        n5 = F(2*M, 5)
        D = -307*n2 + 52*n3 + 411*n4 + 770*n5
        require(D == 5*(R-J) + const + F(349, 2)*(M-2*J), "count", path, R, J, M)
    diff = -((2-2*q)//3)  # ceiling of (2q-2)/3
    bound = -5*int(path) + const + F(349, 2)*diff
    require(bound == (354 if path else F(587, 2)) and 12*bound > limit, "degree bound", path, bound)
print("PASS: path and cycle costs, high budgets, paired nonpeaks, both counts")
