"""Finite rational checks for the local comparison certificate."""
from fractions import Fraction as Q
from math import lcm
from functools import lru_cache
one = Q(1)
half = Q(1, 2)
p = list(map(Q, ['1.92', '2.56', '2.88', '3.2']))
w = [7, 7, 9, 15]
rho = Q('2.25')
C = Q('.254')
s = Q('1.78')
bonus = Q('.04')
r = p[-1]
j = 1 / r
norm = sum((a * (x - 1) for a, x in zip(w, p)))

@lru_cache(maxsize=None)

def phi(y):
    return sum((a * max(0, min(y, x) - 1) for x, a in zip(p, w))) / norm
q = [phi(x) for x in p[:-1]]
B = [1 + (x - 1) / v for x, v in zip(p, q)]
L = [Q(sum(w[i:])) / norm for i in range(len(w))]
h = 1 / B[0]
b = Q('.51')
nodes = [(Q(0), Q(0)), (j, s * j), (h, Q('.766')), (Q('.4'), Q('.836')), (Q('.44'), Q('.901')), (Q('.48'), Q('.961')), (b, one)]


def f(y):
    for (x, v), (z, u) in zip(nodes, nodes[1:]):
        if y <= z:
            return v + (u - v) * (y - x) / (z - x)
    return 1 + rho / 2 * ((1 - b) ** 2 - (1 - y) ** 2)


def G(y, v):
    A = r * y * y / 2 if y <= j else y - j / 2
    D = rho * C * y * min(y, max(0, 1 - B[0] * y) / (r - B[0]))
    return (rho - 1) * A - rho * y * y / 2 + y * v - (1 + j) * v * v / 2 - D


def loglb(x):
    z = (x - 1) / (x + 1)
    if not (0 <= z < 1):
        raise AssertionError('four_check.py failed at check 44')
    return 2 * sum((z ** a / a for a in range(1, 26, 2)))


def energy(z):
    total = 0
    for x, u, l in zip([one] + p, p, L):
        for (a, c), (a1, c1) in zip(nodes, nodes[1:] + [(one, f(one))]):
            lo, hi = (max(z / u, a), min(z / x, a1))
            if hi <= lo:
                continue
            if a == b:
                A, K, D = (1 + rho / 2 * ((1 - b) ** 2 - 1), rho, -rho / 2)
            else:
                K = (c1 - c) / (a1 - a)
                A = c - K * a
                D = 0
            if not (K >= 0):
                raise AssertionError('four_check.py failed at check 61')
            total += l * (A * (1 / lo - 1 / hi) + K * loglb(hi / lo) + D * (hi - lo))
    return total


def V(K, t):
    if not t:
        return 0
    return max(3, K * f((t + half) / K) + bonus + (Q('.10') if (t + half) / K >= j else 0))

@lru_cache(maxsize=None)

def fee(a, m):
    if a == 1:
        if not (m <= B[0]):
            raise AssertionError('four_check.py failed at check 75')
        return Q(0)
    return rho * max((max(0, v * (m - u * a)) / (phi(x * a / (a - 1)) - v) for x, v, u in zip(p, q, B)))


def budget(t, v, m, k=None):
    if k is None:
        k = int(v)
    return rho * sum((m[a] - a for a in range(1, t + 1))) - sum((max(0, m[a] - v) for a in range(1, t + 1))) - sum((max(0, v - i) for i in range(1, k + 1)))
caps = list(map(Q, ['0', '2.770', '5.929', '9.092', '12.339', '15.516', '18.736', '21.995', '25.294', '28.648']))


def mcap(a):
    return caps[a] if a < len(caps) else r * a


def check_all(N=69):
    U = [[0] + [phi(Q(x, t)) for t in range(1, x)] for x in range(N + 1)]
    den = [lcm(*(a.denominator for a in u)) for u in U]
    ui = [[int(a * D) for a in u] for u, D in zip(U, den)]
    M1 = M2 = M3 = M4 = (1000,)
    for K in range(3, N + 1):
        k = K - 1
        W = [V(K, t) for t in range(K)]
        m = [min(K, mcap(a)) for a in range(K)]
        VD = lcm(*(a.denominator for a in W))
        vi = [int(a * VD) for a in W]
        for x in range(3, K + 1):
            lhs = Q(sum(((vi[t] - vi[t - 1]) * ui[x][t] for t in range(1, x))), VD * den[x])
            M1 = min(M1, (lhs - x, K, x))
        for T in range(1, K):
            slack = budget(T, W[T], m, k) - (fee(T + 1, m[T + 1]) if T < k else 0)
            M2 = min(M2, (slack, K, T))
            if T >= 2:
                M3 = min(M3, (W[int(p[0] * T / r)] - T, K, T))
            M4 = min(M4, (W[T] - W[T - 1], K, T))
    print('Finite minima (mass, budget, earlier comparison, increment)', M1, M2, M3, M4)
    return (M1, M2, M3, M4)


def scalar():
    if not (norm == Q(1682, 25) and phi(2) == Q(468, 841) > half):
        raise AssertionError('four_check.py failed at check 116')
    if not (B == sorted(B) and B[0] == Q(1316, 475) and (B[-1] < r)):
        raise AssertionError('four_check.py failed at check 117')
    if not (p[0] / r == Q(3, 5) and phi(r) == 1):
        raise AssertionError('four_check.py failed at check 118')
    if not (all((x * 10 <= 9 * y for x, y in zip(p, p[1:])))):
        raise AssertionError('four_check.py failed at check 119')
    ratios = [v * (r - u) / (x * l) for x, v, u, l in zip(p, q, B, L[1:])]
    if not (ratios == [Q(391, 1550), Q(1219, 4800), Q(857, 3375)] and max(ratios) < C):
        raise AssertionError('four_check.py failed at check 121')
    if not (all((a <= m <= r * a for a, m in enumerate(caps)))):
        raise AssertionError('four_check.py failed at check 122')
    if not (mcap(1) <= B[0]):
        raise AssertionError('four_check.py failed at check 123')
    slopes = [(z - v) / (u - x) for (x, v), (u, z) in zip(nodes, nodes[1:])]
    P = slopes[1]
    if not (slopes[0] == s < P and slopes[1:] == sorted(slopes[1:], reverse=True)):
        raise AssertionError('four_check.py failed at check 126')
    if not (slopes[-1] >= rho * (1 - b) > 0 and b * rho * (1 - b) < 1):
        raise AssertionError('four_check.py failed at check 127')
    gr = [v / y for y, v in nodes[1:]]
    if not (gr[0] == s < gr[1] and gr[1:] == sorted(gr[1:], reverse=True)):
        raise AssertionError('four_check.py failed at check 129')
    if not (1 / p[0] < Q('.6') and f(Q('.6')) > Q('.6') * s):
        raise AssertionError('four_check.py failed at check 130')
    if not (s > Q(5, 3) and s * (4 + half) + bonus >= Q(24, 3)):
        raise AssertionError('four_check.py failed at check 131')
    if not (s * (2 + half) + bonus >= 4 and s * (3 + half) + bonus >= 6):
        raise AssertionError('four_check.py failed at check 132')
    if not (all((y <= 1 and v <= min(r * y, 1) for y, v in nodes))):
        raise AssertionError('four_check.py failed at check 133')
    if not (-rho + 2 * P - (1 + j) * P ** 2 + 2 * rho * C * B[0] / (r - B[0]) < -10):
        raise AssertionError('four_check.py failed at check 134')
    if not (rho * (1 + j) > 1):
        raise AssertionError('four_check.py failed at check 135')
    vals = [G(x, v) for x, v in nodes[1:]]
    if not ([int(10 ** 6 * x) for x in vals] == [413, 724, 437, 583, 706, 3325]):
        raise AssertionError('four_check.py failed at check 137')
    if not (vals[-1] == Q('.003325')):
        raise AssertionError('four_check.py failed at check 138')
    loss = sum((r * a - x for a, x in enumerate(caps)))
    if not (loss == Q('3.681')):
        raise AssertionError('four_check.py failed at check 140')
    if not (rho * loss + rho * (r - 1) / 8 + Q(1, 8) == Q('9.026')):
        raise AssertionError('four_check.py failed at check 141')
    if not (Q('.46') * s * (12 + half) > 10 and Q('.36') * s * j * 70 > 14):
        raise AssertionError('four_check.py failed at check 142')
    if not ((11 + half) / 70 < j and 12 * r < 70):
        raise AssertionError('four_check.py failed at check 143')
    m = [mcap(a) for a in range(13)]
    early = min(((budget(t, max(3, s * (t + half) + bonus), m) - fee(t + 1, m[t + 1]), t) for t in range(1, 12)))
    if not (early == (Q(9, 2600), 2)):
        raise AssertionError('four_check.py failed at check 146')
    print('Knot slacks in millionths (floor)', [int(10 ** 6 * x) for x in vals])
    print('Minimum early budget slack and step', early)
    energies = [energy(z) for z in (j, one)]
    if not (energies[0] > Q('1.00835') and energies[1] > Q('1.00211')):
        raise AssertionError('four_check.py failed at check 150')
    print('Integral lower bounds in billionths (floor)', [int(x * 10 ** 9) for x in energies])
    M0 = max((x * x * l for x, l in zip(p, L)))
    J0 = sum((x * x * a / norm for x, a in zip(p, w)))
    if not ((P * J0 + (2 * P - s) * M0) / 8 < Q('5.1')):
        raise AssertionError('four_check.py failed at check 154')
    if not (Q('.002') * 42 + bonus >= Q('5.1') / 42 and Q('40.5') / 70 < Q('.6')):
        raise AssertionError('four_check.py failed at check 155')
    W = [0] + [max(3, s * (t + half) + bonus) for t in range(1, 41)]
    small = min(((sum(((W[t] - W[t - 1]) * phi(Q(x, t)) for t in range(1, x))) - x, x) for x in range(3, 42)))
    if not (small == (Q(39173, 504600), 7)):
        raise AssertionError('four_check.py failed at check 158')
    print('Minimum small-cutoff slack and cutoff', small)

if __name__ == '__main__':
    scalar()
    A, D, E, F = check_all()
    if not (A[0] > Q('.0308') and A[1:] == (8, 8)):
        raise AssertionError('four_check.py failed at check 164')
    if not (D == (Q(9, 2600), 10, 2)):
        raise AssertionError('four_check.py failed at check 165')
    if not (E[0] >= 0 and F[0] >= 0):
        raise AssertionError('four_check.py failed at check 166')
    if not (all((V(K, 1) >= 3 for K in range(3, 70)))):
        raise AssertionError('four_check.py failed at check 167')
    print('All exact checks passed.')
