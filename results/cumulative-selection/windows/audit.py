"""Directly test (2), (3), and small instances of (4) using the literal windows.

Only the knot data for f and the proposed early caps are taken from check.py.
The proof does not rely on these extra tests.
"""
from bisect import bisect_right
from fractions import Fraction as Q
from math import lcm
import check

windows = [(50, 11978), (100, 1480), (125, 1879), (145, 2518),
           (162, 3216), (176, 3724), (188, 4210), (199, 4868),
           (209, 5451), (218, 5913), (227, 6958), (235, 7271)]
R = sum(d*w for d, w in windows)
G = 10**6
if not (R == 9999957):
    raise AssertionError('audit.py failed at check 16')


def score(z, t):
    """R*t times the score for cutoff z/100."""
    return sum(w*min(d*t, max(0, z-100*t)) for d, w in windows)


def charges(K, m, g):
    """Return 40*g times each charge as a rational number."""
    fees = [Q(0)]*(K+1)
    for a in range(1, K):
        for d, _ in windows[:-1]:
            q = score(100+d, 1)
            lack = 87*((m[a]-a*g)*q - g*d*a*R//100)
            if lack <= 0:
                continue
            if not (a > 1):
                raise AssertionError('audit.py failed at check 33')
            gain = score((100+d)*a, a-1) - q*(a-1)
            if not (gain > 0):
                raise AssertionError('audit.py failed at check 35')
            fees[a] = max(fees[a], Q(lack*(a-1), gain))
    return fees


def finite_weights(K, m, fees):
    # Invert the piecewise affine cost by scanning its slope changes.
    k = K-1
    F = [0]
    for t in range(1, K):
        budget = 87*sum(m[a]-G*a for a in range(1, t+1))-fees[t+1]
        # Each event contributes one to the slope after its location.
        events = sorted([i*G for i in range(1, K)]+m[1:t+1])
        at = t*G
        slack = int(budget//40)-sum(max(0, at-i*G) for i in range(1, K))
        slack -= sum(max(0, z-at) for z in m[1:t+1])
        slope = bisect_right(events, at)-t
        if not (slope >= 0 and slack >= 0):
            raise AssertionError('audit.py failed at check 52')
        for v in events[slope+t:]+[2*K*G]:
            if slope*(v-at) > slack:
                at += slack//slope
                break
            slack -= slope*(v-at)
            at = v
            slope += 1
        F.append(at)
    F = [min(F[t:]) for t in range(K)]
    V, Z = [0], [None]*K
    for t in range(1, K):
        e = max(0, F[t]-max(F[t-1], K*G))
        n = k
        if K >= 20:
            for d in range(13):
                if Q(2*t+1, 2*K) >= Q(55+3*d, 100):
                    n = min(k, (K*(965-30*d)+999)//1000)
        if e:
            for i in range(n+1, K):
                if Z[i] is None:
                    Z[i] = max(K*G, V[-1])
        V.append(V[-1]+F[t]-F[t-1]-e+k*e//n)
    return V, [z if z is not None else max(K*G, V[-1]) for z in Z]


def f(y):
    for x, xx, z, zz in zip(check.X, check.X[1:], check.Y, check.Y[1:]):
        if y <= xx:
            return z+(zz-z)*(y-x)/(xx-x)
    a, v, h = Q('.509'), Q(1), Q(1)
    for lo in range(55, 95, 3):
        b = min(y, Q(lo, 100) if lo < 94 else Q(1))
        v += Q(87, 80)*((1-a)**2-(1-b)**2)/h
        if b == y:
            return v
        a, h = b, Q(1515-10*lo, 1000)
    raise AssertionError(y)


def witness(K, caps):
    if K < 320:
        m = [min(K*G, z) for z in caps[:K]]
        fees = charges(K, m, G)
        V, Z = finite_weights(K, m, fees)
        return m, V, Z, fees, G
    V = [Q(0)]+[max(Q(3), K*f(Q(2*t+1, 2*K))+Q(1, 25)) for t in range(1, K)]
    Z = [V[-1]]*K
    for i in range(1, K):
        for d in range(13):
            if 1000*i > (965-30*d)*K:
                Z[i] = K*f(Q(55+3*d, 100))
                break
    g = lcm(G, *(u.denominator for u in V+Z))
    m = [min(K*g, caps[a]*(g//G) if a < 70 else 335*g*a//100) for a in range(K)]
    return m, [int(u*g) for u in V], [int(u*g) for u in Z], charges(K, m, g), g


def audit(K, caps):
    m, V, Z, fees, g = witness(K, caps)
    if not (V[0] == 0 and V == sorted(V) and min(Z) >= K*g):
        raise AssertionError('audit.py failed at check 112')
    for t in range(1, K):
        reward = sum(m[a]-a*g for a in range(1, t+1))
        cost = sum(max(0, min(V[t], Z[i])-i*g) for i in range(1, K))
        cost += sum(max(0, m[a]-V[t]) for a in range(1, t+1))
        if not (87 * reward - 40 * cost >= fees[t + 1]):
            raise AssertionError((K, t))
    h = lcm(*range(1, K))
    for x in range(2, K+1):
        u = [0]+[score(100*x, t)*(h//t) for t in range(1, x)]
        prefix = [0]
        for t in range(1, x):
            prefix.append(prefix[-1]+u[t]*(V[t]-V[t-1]))

        def value(z):
            end = bisect_right(V, z, 0, x)-1
            return prefix[end]+((z-V[end])*u[end+1] if end+1 < x else 0)

        for i in range(1, x):
            if not (value(Z[i]) - value(i * g) >= (x - i) * g * R * h):
                raise AssertionError((K, x, i))
    rows = 0
    if K <= 27:
        for x in range(1, (335*(K-1)+99)//100+1):
            X = min(K, x)
            u = [0]+[score(x*100, t)*(h//t) for t in range(1, K)]
            for i in range(1, K+1):
                cumulative = last = 0
                for a in range(1, K+1):
                    margin = (87*max(0, X-a)-40*max(0, X-i))*g*R*h
                    if a < K:
                        A = max(0, min(V[a], Z[i])-i*g) if i < K else 0
                        cumulative += 40*(A-last)*u[a]
                        last = A
                        multiplier = 87*(m[a]-a*g)-40*max(0, m[a]-i*g-A)
                        margin -= multiplier*u[a]
                        margin += fees[a].numerator*(u[a-1]-u[a])//fees[a].denominator
                    if not (cumulative + margin >= 0):
                        raise AssertionError((K, x, i, a))
                    rows += 1
    return rows


if __name__ == '__main__':
    fees = [None, None]+[check.factors(a) for a in range(2, 96)]
    caps = check.caps_and_small(fees)
    cases = [3, 8, 19, 20, 25, 26, 27, 69, 319, 320, 321, 401]
    rows = sum(audit(K, caps) for K in cases)
    print('Checked', sum(K*(K-1)//2 for K in cases), 'position-cutoff pairs,',
          sum(K-1 for K in cases), 'prefixes, and', rows, 'unit-row inequalities.')
