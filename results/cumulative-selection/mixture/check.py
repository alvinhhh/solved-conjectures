"""Exact finite checks for the twelve-window factor 11/5 theorem.

Run with Python 3.9 or later. Only the standard library is needed.
"""
from bisect import bisect_right
from fractions import Fraction as Q
from itertools import accumulate
from math import lcm

rho = Q(11, 5)
C = Q(".279")
s = Q(7, 4)
boost = Q(".04")
b = Q(".51")
half = Q(1, 2)
one = Q(1)
p = list(map(Q, ["1", "1.5", "2", "2.25", "2.44", "2.60", "2.73",
                 "2.84", "2.94", "3.03", "3.115", "3.195", "3.275"]))
r = p[-1]
j = 1 / r
raw_weights = [48, 7, 9, 10, 14, 14, 17, 18, 20, 22, 24, 28]
normalizer = sum(w * (x - 1) for x, w in zip(p[1:], raw_weights))
weight = [w / normalizer for w in raw_weights]


def phi(y):
    """Score from the twelve literal windows."""
    return sum(w * max(0, min(y, x) - 1) for w, x in zip(weight, p[1:]))


q = [phi(x) for x in p]
L = [sum(weight[i:]) for i in range(len(weight))]
B = [1 + (x - 1) / v for x, v in zip(p[1:-1], q[1:-1])]
h = 1 / B[0]
nodes = [
    (Q(0), Q(0)), (j, s * j), (Q(".31"), Q(".55376")), (Q(".32"), Q(".59252")),
    (Q(".33"), Q(".62941")), (Q(".34"), Q(".66484")), (Q(".35"), Q(".69909")),
    (Q(".36"), Q(".73236")), (Q(".37"), Q(".76481")), (h, Q(".80450")),
    (Q(".40"), Q(".83461")), (Q(".42"), Q(".86740")), (Q(".44"), Q(".89886")),
    (Q(".46"), Q(".92912")), (Q(".48"), Q(".95825")), (Q(".50"), Q(".98634")),
    (b, one),
]


def f(y):
    for (u, v), (x, z) in zip(nodes, nodes[1:]):
        if y <= x:
            return v + (z - v) * (y - u) / (x - u)
    return 1 + rho / 2 * ((1 - b)**2 - (1 - y)**2)


def surplus(y, v):
    """Surplus in (9) at y <= b."""
    area = r * y * y / 2 if y <= j else y - j / 2
    cost = rho * C * y * min(y, max(0, 1 - B[0] * y) / (r - B[0]))
    return (rho - 1) * area - rho * y * y / 2 + y * v - (1 + j) * v * v / 2 - cost


def loglb(x):
    u = (x - 1) / (x + 1)
    if not (0 <= u < 1):
        raise AssertionError('check.py failed at check 61')
    return 2 * sum(u**i / i for i in range(1, 26, 2))


def energy(z):
    """Lower bound on I(z) by splitting the integral at both sets of knots."""
    total = 0
    for x, u, slope in zip(p, p[1:], L):
        for (a, c), (a1, c1) in zip(nodes, nodes[1:] + [(one, f(one))]):
            lo, hi = max(z / u, a), min(z / x, a1)
            if hi <= lo:
                continue
            if a == b:
                A, K, D = 1 + rho / 2 * ((1 - b)**2 - 1), rho, -rho / 2
            else:
                K = (c1 - c) / (a1 - a)
                A, D = c - K * a, 0
            if not (K >= 0):
                raise AssertionError('check.py failed at check 78')
            total += slope * (A * (1 / lo - 1 / hi) + K * loglb(hi / lo) + D * (hi - lo))
    return total


# Caps and comparison weights use a grid with denominator G.
# R clears the denominators of every score slope and intercept.
G = 10**6
R = int(normalizer * 200)
Qv = [int(R * v) for v in q]
Lv = [int(R * v) for v in L]
Pv = [int(200 * x) for x in p]


def score(n, t):
    """Return R*t*phi(n/t) for integers n >= 0 and t >= 1."""
    i = bisect_right(Pv, 200 * n // t) - 1
    if i < 0:
        return 0
    if i == len(p) - 1:
        return R * t
    return Qv[i] * t + Lv[i] * n - (Lv[i] * Pv[i] // 200) * t


def terms(a):
    """For m = G*m_a, the charge G*D_a is the maximum of 0 and (A*m-P)/Z."""
    triples = []
    for i in range(1, len(p) - 1):
        t = 200 * (a - 1)
        gain = Q(score(Pv[i] * a, t), R * t) - q[i]
        if not (gain > 0):
            raise AssertionError('check.py failed at check 108')
        multiplier = rho * q[i] / gain
        offset = multiplier * B[i - 1] * a * G
        Z = lcm(5, multiplier.denominator, offset.denominator)
        triples.append((int(multiplier * Z), int(offset * Z), Z))
    return triples


def cost(v, t, k, m, pre):
    """First two costs of (5) in grid units, using sorted caps."""
    n = min(k, v // G)
    z = bisect_right(m, v, 1, t + 1) - 1
    return n * v - G * n * (n + 1) // 2 + pre[t] - pre[z] - (t - z) * v


def basic(t):
    return max(3 * G, 7 * (2 * t + 1) * (G // 8) + G // 25)


def makecaps(limit):
    """Apply (7) and verify that it returns the full cap from step 64."""
    m = [0, int(B[0] * G)]
    pre = [0, m[1]]
    for a in range(2, limit + 1):
        t = a - 1
        v = basic(t)
        # Keep five times the available budget to preserve fractional grid units.
        rem5 = 11 * (pre[t] - G * t * (t + 1) // 2) - 5 * cost(v, t, v // G, m, pre)
        if not (rem5 >= 0):
            raise AssertionError('check.py failed at check 136')
        full = int(r * a * G)
        ma = min([full] + [(rem5 * (Z // 5) + P) // A for A, P, Z in terms(a)])
        if not (ma > m[-1] and ma >= G * a):
            raise AssertionError('check.py failed at check 139')
        if not (a <= 63 or ma == full):
            raise AssertionError('check.py failed at check 140')
        m.append(ma)
        pre.append(pre[-1] + ma)
    return m


def table(N):
    """Clear denominators separately for each cutoff x."""
    den = [1]
    rows = [[0]]
    for x in range(1, N + 1):
        den.append(lcm(den[-1], x))
        rows.append([0] + [score(x, t) * (den[x] // t) for t in range(1, x)])
    return rows, den


def finite_weights(K, caps, factors):
    """Choose a feasible monotone vector for one K<300 by integer bisection."""
    k = K - 1
    m = [min(v, K * G) for v in caps[:K]]
    pre = list(accumulate(m))
    V = [0]
    limits = [0]
    # Second argument of the minimum in (8), in grid units.
    threshold = 35 * K * (G // 32) + G // 25
    for t in range(1, K):
        g5 = 11 * (pre[t] - G * t * (t + 1) // 2)
        target = g5 // 5
        if t < k:
            ma = m[t + 1]
            for A, P, Z in factors[t + 1]:
                if A * ma > P:
                    target = min(target, (g5 * (Z // 5) - A * ma + P) // Z)
        limits.append(target)
        low = min(basic(t), threshold)
        high = 2 * K * G
        if not (low >= t * G and cost(low, t, k, m, pre) <= target):
            raise AssertionError((K, t))
        while low < high:
            mid = (low + high + 1) // 2
            if cost(mid, t, k, m, pre) <= target:
                low = mid
            else:
                high = mid - 1
        V.append(low)
    for t in range(k - 1, 0, -1):
        V[t] = min(V[t], V[t + 1])
    if not (V[1] >= 3 * G):
        raise AssertionError('check.py failed at check 186')
    slacks = []
    for t in range(1, K):
        if not (V[t] >= min(basic(t), threshold)):
            raise AssertionError('check.py failed at check 189')
        if not (V[t] >= V[t - 1]):
            raise AssertionError('check.py failed at check 190')
        slack = limits[t] - cost(V[t], t, k, m, pre)
        if not (slack >= 0):
            raise AssertionError((K, t))
        slacks.append(slack)
    return V, min(slacks)


def finite():
    N = 299
    U, den = table(N)
    caps = makecaps(90) + [int(G * r * t) for t in range(91, N + 1)]
    factors = [None, None] + [terms(a) for a in range(2, N + 1)]
    minmass = (Q(1000),)
    mincost = (1000,)
    count = 0
    for K in range(3, N + 1):
        V, min_slack = finite_weights(K, caps, factors)
        mincost = min(mincost, (min_slack, K))
        count += K - 1
        dV = [0] + [V[t] - V[t - 1] for t in range(1, K)]
        for x in range(3, K + 1):
            D = R * den[x] * G
            slack = sum(dV[t] * U[x][t] for t in range(1, x)) - x * D
            if not (slack >= 0):
                raise AssertionError((K, x, Q(slack, D)))
            if slack * minmass[0].denominator <= minmass[0].numerator * D:
                minmass = min(minmass, (Q(slack, D), K, x))
    if not (count == 44550 and minmass[0] > Q(".01927") and minmass[1:] == (26, 8)):
        raise AssertionError('check.py failed at check 216')
    print("Finite prefix budgets checked", count, "minimum rounded slack", mincost[0])
    print("Minimum mass slack in millionths (floor), K, x", int(minmass[0] * G), *minmass[1:])


def audit_early():
    """Reconstruct the first 89 budgets using rational sums and literal window scores."""
    caps = makecaps(90)
    if not (caps[1] == int(G * B[0])):
        raise AssertionError('check.py failed at check 224')
    m = [Q(v, G) for v in caps]
    if not (all((a <= v <= r * a for a, v in enumerate(m)))):
        raise AssertionError('check.py failed at check 226')
    if not (all((m[a] == r * a for a in range(64, 91)))):
        raise AssertionError('check.py failed at check 227')
    loss = sum((r * a - v for a, v in enumerate(m)))
    if not (loss == Q(30169011, G)):
        raise AssertionError('check.py failed at check 229')
    for t in range(1, 90):
        a = t + 1
        v = max(3, s * (t + half) + boost)
        if not (v == Q(basic(t), G)):
            raise AssertionError('check.py failed at check 233')
        budget = rho * sum((m[i] - i for i in range(1, t + 1))) - sum((max(0, m[i] - v) for i in range(1, t + 1))) - sum((max(0, v - i) for i in range(1, int(v) + 1)))
        if not (budget >= 0):
            raise AssertionError('check.py failed at check 235')
        factors = terms(a)
        fees = []
        for i in range(1, len(p) - 1):
            gain = phi(p[i] * a / t) - q[i]
            if not (gain > 0):
                raise AssertionError('check.py failed at check 240')
            fees.append(rho * q[i] * max(0, m[a] - B[i - 1] * a) / gain)
            A, P, Z = factors[i - 1]
            if not (max(0, Q(A * caps[a] - P, Z * G)) == fees[-1]):
                raise AssertionError('check.py failed at check 243')
        if not (max(fees) <= budget):
            raise AssertionError('check.py failed at check 244')
        if not (a <= 63 or m[a] == r * a):
            raise AssertionError('check.py failed at check 245')
    if not (Q('89.5') / 300 < j and r * 90 < 300):
        raise AssertionError('check.py failed at check 246')
    if not (rho * loss + rho * (r - 1) / 8 + Q(1, 8) < Q('67.13')):
        raise AssertionError('check.py failed at check 247')
    if not (Q('.46') * s * Q('90.5') > 72 and Q('.46') * s * j * 300 > 72):
        raise AssertionError('check.py failed at check 248')
    print('Total cap reduction', loss)


def partial_credit():
    """Check (3) from the first floor(5a/8) comparisons."""
    small = []
    for a in range(2, 40):
        for i in range(1, len(p) - 1):
            extra = 0
            for t in range(1, 5 * a // 8 + 1):
                mass = basic(t) - (basic(t - 1) if t > 1 else 0)
                extra += mass * (Q(score(Pv[i] * a, 200 * t), 200 * R * t) - q[i])
            small.append((extra / G - (1 - q[i]) * a, a, i))
    if not (min(small) == (0, 3, 1)):
        raise AssertionError('check.py failed at check 262')
    ts = [p[1] / r, Q('.50'), Q('.55'), Q('.59'), Q('.625')]
    lam = s * sum(((y - x) * (phi(p[1] / y) - q[1]) for x, y in zip([0] + ts, ts))) / (1 - q[1])
    if not (lam > Q('1.029') and (lam - 1) * 40 - s / 2 + boost > 0):
        raise AssertionError('check.py failed at check 265')
    if not (Q('.6') * r <= p[2] and (s * Q('.6') - 1) * 40 - s / 2 + boost > 0):
        raise AssertionError('check.py failed at check 266')
    print('Partial comparisons', len(small), 'large-step multiplier in millionths (floor)', int(lam * G))


def scalar():
    """Check the score, continuous budget, integral bounds and rounding error."""
    if not (normalizer == Q(18649, 50)):
        raise AssertionError('check.py failed at check 272')
    if not (p == sorted(p) and q == sorted(q)):
        raise AssertionError('check.py failed at check 273')
    if not (all((a > 0 for a in weight)) and sum((weight[i] * (x - 1) for i, x in enumerate(p[1:]))) == 1):
        raise AssertionError('check.py failed at check 274')
    if not (phi(2) == q[2] > half and all((phi(x) == v for x, v in zip(p, q)))):
        raise AssertionError('check.py failed at check 275')
    if not (all((z.denominator == 1 for z in [x * 200 for x in p] + [x * R for x in q + L]))):
        raise AssertionError('check.py failed at check 276')
    if not (all((l * x * R == int(l * x * R) for l, x in zip(L, p)))):
        raise AssertionError('check.py failed at check 277')
    if not (B == sorted(B) and B[-1] < r):
        raise AssertionError('check.py failed at check 278')
    if not (all((q[i] * (r - B[i - 1]) < C * p[i] * L[i] for i in range(1, len(p) - 1)))):
        raise AssertionError('check.py failed at check 279')
    if not (max((x / (y - x) for x, y in zip(p[1:], p[2:]))) == Q(639, 16)):
        raise AssertionError('check.py failed at check 280')
    if not (all((x <= 1 and v <= min(1, r * x) for x, v in nodes))):
        raise AssertionError('check.py failed at check 281')
    if not (all((x < y for (x, v), (y, z) in zip(nodes, nodes[1:])))):
        raise AssertionError('check.py failed at check 282')
    slopes = [(z - v) / (y - x) for (x, v), (y, z) in zip(nodes, nodes[1:])]
    P = max(slopes)
    if not (slopes[0] == s < P and slopes[1:] == sorted(slopes[1:], reverse=True)):
        raise AssertionError('check.py failed at check 285')
    if not (slopes[-1] >= rho * (1 - b) > 0 and b * rho * (1 - b) < 1):
        raise AssertionError('check.py failed at check 286')
    gr = [v / x for x, v in nodes[1:]]
    ix = [x for x, v in nodes[1:]].index(h)
    if not (gr[:ix + 1] == sorted(gr[:ix + 1]) and gr[ix:] == sorted(gr[ix:], reverse=True)):
        raise AssertionError('check.py failed at check 289')
    if not (f(Q('.625')) >= s * Q('.625')):
        raise AssertionError('check.py failed at check 290')
    vals = [surplus(x, v) for x, v in nodes[1:]]
    if not (min(vals) > Q(1, G)):
        raise AssertionError('check.py failed at check 292')
    if not ([int(x * G) for x in vals] == [223, 15, 44, 74, 104, 134, 169, 206, 112, 3, 2, 6, 1, 2, 1, 12]):
        raise AssertionError('check.py failed at check 293')
    if not (all((-rho + 2 * l - (1 + j) * l * l + 2 * rho * C * B[0] / (r - B[0]) < -4 for (x, v), l in zip(nodes, slopes) if j <= x < h))):
        raise AssertionError('check.py failed at check 294')
    if not (rho * (1 + j) > 1):
        raise AssertionError('check.py failed at check 295')
    print('Knot slacks in millionths (floor)', [int(x * G) for x in vals])
    I = [energy(z) for z in (j, one)]
    if not (I[0] > Q('1.001210') and I[1] > Q('1.001088')):
        raise AssertionError('check.py failed at check 298')
    print('Integral lower bounds in billionths (floor)', [int(x * 10 ** 9) for x in I])
    M = max((x * x * l for x, l in zip(p[1:], L)))
    J = sum((x * x * w for x, w in zip(p[1:], weight)))
    if not ((P * J + (2 * P - s) * M) / 8 < Q('4.8')):
        raise AssertionError('check.py failed at check 302')
    if not (Q('.001') * 60 + boost > Q('4.8') / 60 and Q('58.5') / 300 < j):
        raise AssertionError('check.py failed at check 303')
    v = [0] + [max(3, s * (t + half) + boost) for t in range(1, 59)]
    small = min(((sum(((v[t] - v[t - 1]) * phi(Q(x, t)) for t in range(1, x))) - x, x) for x in range(3, 60)))
    if not (small[0] > Q('.01927') and small[1] == 8):
        raise AssertionError('check.py failed at check 306')
    print('Small-cutoff minimum in millionths (floor) and cutoff', int(small[0] * G), small[1])

if __name__ == '__main__':
    scalar()
    partial_credit()
    audit_early()
    finite()
    print('All exact checks passed.')
