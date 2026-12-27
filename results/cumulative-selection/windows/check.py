"""Rational checks for the 87/40 cumulative selection theorem. Python 3.9+."""
from bisect import bisect_right
from fractions import Fraction as Q
from itertools import accumulate
from math import lcm

rho, c, s, eps, b = map(Q, ['2.175', '.279', '1.776', '.04', '.509'])
G = 10**6
P = [100, 150, 200, 225, 245, 262, 276, 288, 299, 309, 318, 327, 335]
raw = [11978, 1480, 1879, 2518, 3216, 3724, 4210, 4868, 5451, 5913, 6958, 7271]
R = sum(a * (x - 100) for a, x in zip(raw, P[1:]))
p = [Q(x, 100) for x in P]
w = [Q(100 * a, R) for a in raw]
L = [sum(w[i:]) for i in range(len(w))]
r = p[-1]
j = 1/r


def phi(x):
    return sum(v * max(0, min(x, y)-1) for y, v in zip(p[1:], w))


q = list(map(phi, p))
B = [1 + (x-1)/v for x, v in zip(p[1:-1], q[1:-1])]
h = 1/B[0]
X = [0, j, *map(Q, ['.31', '.32', '.33', '.34', '.35', '.36']), h,
     *map(Q, ['.40', '.42', '.44', '.46', '.48', '.50']), b]
Y = [0, s*j, *map(Q, ['.57609', '.61349', '.64934', '.68395', '.71753', '.75027',
                      '.79147', '.83784', '.87038', '.90163', '.93169', '.96067', '.98862', '1'])]
stops = [(Q(55+3*i, 100), Q(965-30*i, 1000)) for i in range(13)]
pieces = []
for x, y, u, v in zip(X, X[1:], Y, Y[1:]):
    m = (v-u)/(y-x)
    pieces.append((x, y, u-m*x, m, Q(0)))
v = Q(1)
for (x, a), (y, _) in zip([(b, Q(1))] + stops, stops + [(Q(1), 0)]):
    m = rho/a
    pieces.append((x, y, v-m*x*(1-x/2), m, -m/2))
    v += m*((1-x)**2-(1-y)**2)/2


def logbounds(x):
    z = (x-1)/(x+1)
    if not (0 <= z < 1):
        raise AssertionError('check.py failed at check 44')
    lo = 2*sum(z**k/k for k in range(1, 26, 2))
    return lo, lo+2*z**27/(27*(1-z*z))


def energy(z):
    val = 0
    for x, y, slope in zip(p, p[1:], L):
        for a, b1, A, M, D in pieces:
            lo, hi = max(a, z/y), min(b1, z/x)
            if hi > lo:
                if not (M >= 0):
                    raise AssertionError('check.py failed at check 55')
                val += slope*(A*(1/lo-1/hi)+M*logbounds(hi/lo)[0]+D*(hi-lo))
    return val


def mass_upper(u, v):
    # Integral of f'(y) phi(1/y) over [u,v].
    if not (j <= u <= v <= 1):
        raise AssertionError('check.py failed at check 62')
    val = 0
    for x, y, slope, value in zip(p, p[1:], L, q):
        e = value-slope*x
        for a, b1, A, M, D in pieces:
            lo, hi = max(u, 1/y, a), min(v, 1/x, b1)
            if hi > lo:
                if not (slope*M >= 0):
                    raise AssertionError('check.py failed at check 69')
                val += (M*e+2*D*slope)*(hi-lo)+M*slope*logbounds(hi/lo)[1]+D*e*(hi**2-lo**2)
    return val


def scalar():
    if not (R == 9999957 and q[-1] == 1 and phi(2) > Q(1, 2)):
        raise AssertionError('check.py failed at check 75')
    if not (all((R*y).denominator == 1 for y in q)):
        raise AssertionError('check.py failed at check 76')
    if not (all(z > 0 for z in raw) and all(x < y for x, y in zip(p, p[1:]))):
        raise AssertionError('check.py failed at check 77')
    if not (B == sorted(B) and B[-1] < r):
        raise AssertionError('check.py failed at check 78')
    for i in range(1, len(p)-1):
        if not (q[i]*(r-B[i-1]) <= c*p[i]*L[i]):
            raise AssertionError('check.py failed at check 80')
        if not (p[i]*96 <= p[i+1]*95):
            raise AssertionError('check.py failed at check 81')
        for y in p:
            if not (phi(p[i]*y) >= q[i]+(1-q[i])*phi(y)):
                raise AssertionError('check.py failed at check 83')
    slopes = [row[3] for row in pieces if row[-1] == 0]
    if not (slopes[0] == s and slopes[1:] == sorted(slopes[1:], reverse=True)):
        raise AssertionError('check.py failed at check 85')
    if not (slopes[-1] >= rho*(1-b)):
        raise AssertionError('check.py failed at check 86')
    ratios = [v/x for x, v in zip(X[1:], Y[1:])]
    a = X.index(h)
    if not (ratios[:a] == sorted(ratios[:a]) and ratios[a-1:] == sorted(ratios[a-1:], reverse=True)):
        raise AssertionError('check.py failed at check 89')
    if not (rho/4 < stops[-1][1]):
        raise AssertionError('check.py failed at check 90')
    if not (rho*(1+j) > 1):
        raise AssertionError('check.py failed at check 91')
    for x, y, A, m, D in pieces:
        if not (x < y):
            raise AssertionError('check.py failed at check 93')
        if j <= x < h:
            if not (-rho+2*m-(1+j)*m*m+2*rho*c*B[0]/(r-B[0]) < 0):
                raise AssertionError('check.py failed at check 95')
    vals = []
    for y, v in zip(X[1:], Y[1:]):
        if not (v <= min(r*y, 1)):
            raise AssertionError('check.py failed at check 98')
        J = rho*c*y*min(y, max(0, 1-B[0]*y)/(r-B[0]))
        gap = (rho-1)*(y-j/2)-rho*y*y/2+y*v-(1+j)*v*v/2-J
        if not (gap > 0):
            raise AssertionError('check.py failed at check 101')
        vals.append(int(gap*10**8))
    print('Budget margins x 10^8, floor', vals)
    vals = [energy(z) for z in (j, Q(1))]
    if not (vals[0] > Q('1.0007874') and vals[1] > Q('1.0013153')):
        raise AssertionError('check.py failed at check 105')
    print('Energy bounds x 10^8, floor', [int(v*10**8) for v in vals])
    gains = []
    for end, alpha in stops:
        idx = bisect_right(Y, alpha)-1
        a, _, A, M, D = pieces[idx]
        start = (alpha-A)/M
        if not (D == 0 and j <= start <= b):
            raise AssertionError('check.py failed at check 112')
        gain = alpha-s*j-mass_upper(j, start)-mass_upper(end, Q(1))
        if not (gain > Q('.00020')):
            raise AssertionError('check.py failed at check 114')
        gains.append(int(gain*10**6))
    print('Truncation margins x 10^6, floor', gains)
    peak = max(slopes)
    ups = sum(rho*(1-y)*(1/a-1/old) for (y, a), (_, old) in zip(stops, [(b, Q(1))]+stops))
    A = sum(z*x*x for z, x in zip(w, p[1:]))
    M = max(z*x*x for z, x in zip(L, p[1:]))
    err = (peak*A+2*(peak+ups)*M)/8
    if not (all(M+2*D*x <= peak for x, _, _, M, D in pieces)):
        raise AssertionError('check.py failed at check 122')
    if not (peak < 4 and ups < Q('.341') and err < Q('5.5')):
        raise AssertionError('check.py failed at check 123')
    if not (Q('.00078')*95**2 > Q('5.5')):
        raise AssertionError('check.py failed at check 124')
    if not (Q('94.5')/320 < j and 95*r <= 320):
        raise AssertionError('check.py failed at check 125')
    print('Rounding bound x 10^6, ceiling', -int((-err*G)//1))


def basic(t):
    return max(3*G, 1776*(2*t+1)*500+40000) if t else 0


def cost(v, t, k, m, pre):
    n = min(k, v//G)
    ell = bisect_right(m, v, 1, t+1)-1
    return n*v-G*n*(n+1)//2+pre[t]-pre[ell]-(t-ell)*v


def factors(a):
    triples = []
    for x, y, z in zip(p[1:-1], q[1:-1], B):
        gain = phi(x*a/(a-1))-y
        if not (gain > 0):
            raise AssertionError('check.py failed at check 143')
        A = rho*y/gain
        C = A*z*a*G
        d = lcm(40, A.denominator, C.denominator)
        triples.append((int(A*d), int(C*d), d))
    return triples


def caps_and_small(fees):
    m = [0, int(B[0]*G)]
    pre = [0, m[1]]
    for a in range(2, 96):
        t = a-1
        v = basic(t)
        credit = 87*(pre[t]-G*t*(t+1)//2)-40*cost(v, t, v//G, m, pre)
        if not (credit >= 0):
            raise AssertionError('check.py failed at check 158')
        full = int(r*a*G)
        ma = min([full]+[(credit*(d//40)+C)//A for A, C, d in fees[a]])
        if not (ma >= G*a and ma >= m[-1] and (a <= 69 or ma == full)):
            raise AssertionError('check.py failed at check 161')
        if not (all(40*(A*ma-C) <= credit*d for A, C, d in fees[a])):
            raise AssertionError('check.py failed at check 162')
        m.append(ma)
        pre.append(pre[-1]+ma)
    loss = sum(r*a-Q(v, G) for a, v in enumerate(m))
    if not (loss == Q('34.145664')):
        raise AssertionError('check.py failed at check 166')
    if not (rho*loss+rho*(r-1)/8+Q(1, 8)+eps**2 < 76 < 77 < (Q('.5')-eps)*s*Q('95.5')):
        raise AssertionError('check.py failed at check 167')
    if not (s*Q('95.5') <= s*j*320):
        raise AssertionError('check.py failed at check 168')
    margins = []
    for x in range(3, 96):
        v = sum((basic(t)-basic(t-1))*phi(Q(x, t)) for t in range(1, x))/G-x
        margins.append((v, x))
    if not (min(margins)[0] > Q('.0133')):
        raise AssertionError('check.py failed at check 173')
    print('Cap loss', loss, 'small margin x 10^6, floor', int(min(margins)[0]*G))
    return m+[int(r*a*G) for a in range(96, 320)]


def finite(fees, caps):
    # Integer lookup with a common denominator R*lcm(1,...,x) for each x.
    den = [1]
    U = [[0]]
    for x in range(1, 320):
        den.append(lcm(den[-1], x))
        u = [0]
        for t in range(1, x):
            i = bisect_right(P, 100*x//t)-1
            num = R*t if i >= len(L) else int(R*q[i])*t+sum(raw[i:])*(100*x-P[i]*t)
            u.append(num*(den[x]//t))
        U.append(u)
    worst = (Q(999),)
    count = groups = 0
    for K in range(3, 320):
        k = K-1
        m = [min(z, K*G) for z in caps[:K]]
        pre = list(accumulate(m))
        F = [0]
        budgets = [0]
        for t in range(1, K):
            total = 87*(pre[t]-G*t*(t+1)//2)
            aim = total//40
            if t < k:
                for A, C, d in fees[t+1]:
                    aim = min(aim, (total*(d//40)-A*m[t+1]+C)//d)
            budgets.append(aim)
            lo, hi = t*G, 2*K*G
            if not (cost(lo, t, k, m, pre) <= aim):
                raise AssertionError('check.py failed at check 206')
            while lo < hi:
                mid = (lo+hi+1)//2
                if cost(mid, t, k, m, pre) <= aim:
                    lo = mid
                else:
                    hi = mid-1
            F.append(lo)
        for t in range(k-1, 0, -1):
            F[t] = min(F[t], F[t+1])
        if not (F[1] >= 3*G):
            raise AssertionError('check.py failed at check 216')
        V = [0]
        cuts = []
        for t in range(1, K):
            count += 1
            if not (t*G <= F[t] and F[t-1] <= F[t]):
                raise AssertionError('check.py failed at check 221')
            if not (cost(F[t], t, k, m, pre) <= budgets[t]):
                raise AssertionError('check.py failed at check 222')
            z = max(0, F[t]-max(F[t-1], K*G))
            active = k
            if K >= 20 and z:
                for d in range(13):
                    if 50*(2*t+1) >= K*(55+3*d):
                        active = min(k, (K*(965-30*d)+999)//1000)
            if active < k and (not cuts or cuts[-1][0] != active+1):
                cuts.append((active+1, max(K*G, V[-1])))
            V.append(V[-1]+F[t]-F[t-1]-z+z*k//active)
        if not (V[1] >= 3*G and (V[k] >= K*G or not cuts)):
            raise AssertionError('check.py failed at check 232')
        dif = [0]+[V[t]-V[t-1] for t in range(1, K)]
        margins = [Q(0)]*3
        for x in range(3, K+1):
            mass = sum(dif[t]*U[x][t] for t in range(1, x))
            surplus = Q(mass, G*R*den[x])-x
            if not (surplus >= 0):
                raise AssertionError((K, x, float(surplus)))
            margins.append(surplus)
            worst = min(worst, (surplus, K, x))
        for i, ceiling in cuts:
            groups += 1
            if not (ceiling >= K*G and V[k] >= i*G):
                raise AssertionError('check.py failed at check 243')
            lost = sum(U[K][t]*(max(0, min(i*G, V[t])-V[t-1])
                               +max(0, V[t]-max(ceiling, V[t-1]))) for t in range(1, K))
            gain = i-Q(lost, G*R*den[K])
            slack = gain+min(margins[max(3, i+1):])
            if not (slack >= 0):
                raise AssertionError((K, i, float(slack)))
            worst = min(worst, (slack, K, i))
    if not (count == 50720 and groups == 3804 and worst[0] > Q('.0133')):
        raise AssertionError('check.py failed at check 250')
    if not (worst[1:] == (26, 8)):
        raise AssertionError('check.py failed at check 251')
    print('Finite prefixes and groups', count, groups, 'minimum slack x 10^6, floor', int(worst[0]*G), worst[1:])


if __name__ == '__main__':
    scalar()
    fees = [None, None]+[factors(a) for a in range(2, 320)]
    caps = caps_and_small(fees)
    finite(fees, caps)
    print('All exact checks passed.')
