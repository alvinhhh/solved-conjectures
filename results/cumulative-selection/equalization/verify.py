"""Exact 41/19 certificate. Run with python3 -B -O verify.py."""
from bisect import bisect_right
from fractions import Fraction as Q
from itertools import accumulate
from math import lcm
from operator import mul

from data import (
    rho, r, j, n, p, w, c, s, h, q, B, L, v1, phi, early, preprofile, surplus,
    raw, P, Pscale, R, G, T0, K0, check,
)


def logs(x):
    z = (x - 1) / (x + 1)
    check(0 <= z < 1, 'log domain')
    lo = 2 * sum(z**i / i for i in range(1, 40, 2))
    return lo, lo + 2 * z**41 / (41 * (1 - z*z))


def profile():
    check(p[0] == 1 and p[-1] == r and min(w) > 0, 'score')
    check(all(x < y for x, y in zip(p, p[1:])), 'knot order')
    check(R == 999999999950974 and q[-1] == 1, 'normalization')
    check(B == sorted(B) and B[-1] < r, 'B order')
    check((v1 - 1) * phi(2) > 1 and rho * phi(2) > 1 and v1 <= 3, 'first horizon')
    for i in range(1, n):
        check(q[i] * (r - B[i-1]) <= c * p[i] * L[i], 'charge', i)
        for z, v in zip(p, q):
            check(phi(p[i] * z) >= q[i] + (1 - q[i]) * v, 'shape', i, z)

    pts = preprofile()
    b = pts[-1][0]
    check(pts[-1][1] == 1 and j < h < b < Q('.6') and rho*(1+j) > 1, 'crossing')
    slopes = []
    H = J = Q(0)
    for (x, u), (y, v) in zip(pts, pts[1:]):
        check(x < y and u < v <= min(1, r*y) and surplus(y, v) > 0, 'knot', y, v)
        M = (v - u) / (y - x)
        A = u - M*x
        slopes.append(M)
        check(u*y <= x*v if y <= h else u*y >= x*v, 'ratio', x, y)
        if y <= j:
            continue
        if x < h:
            curvature = -rho + 2*M - (1+j)*M*M + 2*rho*c*B[0]/(r-B[0])
            check(curvature < 0, 'budget concavity')
        # Upper bound for H(1) from f f' (1-U).
        for a, z, lam, value in zip(p, p[1:], L, q):
            l, d = max(x, 1/z), min(y, 1/a)
            if l >= d:
                continue
            e = value - lam*a
            coeff = -M*A*lam
            H += M*(A*(1-e) - M*lam)*(d-l) + M*M*(1-e)*(d*d-l*l)/2
            H += coeff * logs(d/l)[int(coeff > 0)]

    # Lower bound for J(b) from rho (1-y) U.
    for a, z, lam, value in zip(p, p[1:], L, q):
        l, d = max(b, 1/z), 1/a
        if l >= d:
            continue
        e = value - lam*a
        J += rho * ((e-lam)*(d-l) - e*(d*d-l*l)/2 + lam*logs(d/l)[0])
    I = s*sum(v*logs(x)[0] for v, x in zip(w, p[1:]))
    a0 = s*j
    check(Q('.24')*rho < a0 < Q('.6') and rho/4 < Q('.6'), 'tail ratio')
    check(any(x <= Q('.32') and v >= Q('.60') for x, v in pts), 'inverse')
    check(Q('.6')*(Q('.6')-a0)*(1-phi(Q(25, 8))) < Q('.03')*rho*phi(Q(10, 7)),
          'tail minimum')
    peak = max(slopes + [rho*(1-b)/a0])
    rise = slopes[0] + sum(max(0, z-x) for x, z in zip(slopes, slopes[1:]))
    check(slopes[-1] >= rho*(1-b), 'tail join')
    rise += rho*(1-b)*(1/a0-1)
    jumps = sum(v*x*x for v, x in zip(w, p[1:]))
    lipschitz = max(z*x*x for z, x in zip(L, p[1:]))
    err = (peak*jumps + 2*rise*lipschitz)/8
    check(I >= Q('1.000214') and J-H >= Q('.000207'), 'continuous mass')
    check(J >= Q('.077753') and H <= Q('.077547'), 'tail integrals')
    check(err <= Q('5.669312') < Q('.000207')*T0*T0, 'rounding')
    print('Lower I-1, J-H, J and upper H, rounding coefficient in millionths:',
          (I-1)*G//1, (J-H)*G//1, J*G//1, H*G//1+1, err*G//1+1, flush=True)


rn, rd = rho.numerator, rho.denominator
Qn = [int(R*v) for v in q]
suffix = list(reversed(list(accumulate(reversed(raw))))) + [0]


def unorm(x, t):
    """R*t times phi(x/(Pscale*t)) for x >= Pscale*t."""
    z = bisect_right(P, x//t) - 1
    return Qn[z]*t + suffix[z]*(x - P[z]*t)


def fees(a):
    """Each contribution to G*D_a before clipping is (A*(G*m_a)-C)/(rd*d)."""
    t = a - 1
    for i in range(1, n):
        d = unorm(P[i]*a, t) - Qn[i]*t
        check(d > 0, 'positive charge denominator', a, i)
        A = rn*t*Qn[i]
        C = rn*t*a*(Qn[i]*G + R*(P[i]-Pscale)*(G//Pscale))
        yield A, C, d


def cost(v, t, k, m, pre):
    """Left side of (8), with v and caps in units of 1/G."""
    z = min(v//G, k)
    ell = bisect_right(m, v, 1, t+1) - 1
    return z*v - G*z*(z+1)//2 + pre[t] - pre[ell] - (t-ell)*v


def caps():
    check(G % Pscale == 0 and (s*G/2).denominator == (r*G).denominator == 1, 'grid')
    check(all(R*v == z for v, z in zip(q, Qn)), 'integral ordinates')
    check(all(Pscale*x == z for x, z in zip(p, P)), 'integral knots')
    m = [0, int(B[0]*G)]
    pre = [0, m[-1]]
    check(G <= m[1] <= r*G and m[1] <= B[0]*G, 'first cap')
    for t in range(1, T0+1):
        v = early(t)
        check(v >= early(t-1) and v >= s*(2*t+1)*G/2, 'basic weights', t)
        bal = rn*(pre[t] - G*t*(t+1)//2) - rd*cost(v, t, v//G, m, pre)
        check(bal >= 0, 'early cost', t)
        full = int(r*(t+1)*G)
        z = min([full] + [(bal*d+C)//A for A, C, d in fees(t+1)])
        check(max(m[-1], (t+1)*G) <= z <= full, 'cap recurrence', t)
        check(all(A*z-C <= bal*d for A, C, d in fees(t+1)), 'early charges', t)
        m.append(z)
        pre.append(pre[-1] + z)

    loss = sum(r*a - Q(z, G) for a, z in enumerate(m))
    check(loss == Q('65.820501') and m[-1] == r*(T0+1)*G, 'cap loss')
    check(rho*(loss+(r-1)/8)+Q(1, 8) < s*(T0+Q(1, 2))/2, 'half-cell cost')
    check(r*(T0+1) <= K0 and early(T0) < K0*G, 'threshold')
    check(all(x*(T0+1) <= y*T0 for x, y in zip(p[1:], p[2:])), 'slope intervals')
    margin = G
    for x in range(3, T0+2):
        # Downward rounding of each contribution to millionths of a unit of value.
        mass = sum((early(t)-early(t-1))*unorm(x*Pscale, t)//(R*t) for t in range(1, x))
        margin = min(margin, mass-x*G)
    check(margin >= 5478, 'small mass', margin)
    print('T0, K0, loss and lower small margin in millionths:', T0, K0, loss*G, margin,
          flush=True)
    return m + [int(r*a*G) for a in range(len(m), K0)]


D = 10**8


def finite(caps):
    check(D % G == 0, 'finite grid')
    U = [[0]]
    mult = 1
    minmass, minend, minfirst = (D*D,), G, 10*G
    lookup = [None, None] + [list(fees(a)) for a in range(2, K0)]
    count = 0
    for K in range(1, K0):
        mult = lcm(mult, K)
        den = R*mult
        u = [0] + [unorm(K*Pscale, t)*(mult//t) for t in range(1, K)]
        U.append([v*D//den for v in u])
        if K < 3:
            continue
        k = K-1
        m = [min(K*G, z) for z in caps[:K]]
        pre = list(accumulate(m))
        F, bud = [0], [0]
        for t in range(1, K):
            total = rn*(pre[t]-G*t*(t+1)//2)
            aim = total//rd
            if t < k and m[t+1]*B[0].denominator > (t+1)*G*B[0].numerator:
                for A, C, d in lookup[t+1]:
                    aim = min(aim, (total*d+C-A*m[t+1])//(d*rd))
            check(cost(G*t, t, k, m, pre) <= aim, 'lower budget', K, t)
            # Above K the left side is affine with slope k.
            if aim >= G*K*k//2:
                lo = min(2*K*G, (aim + G*K*k//2)//k)
            else:
                lo, hi = G*t, G*K
                while lo < hi:
                    v = (lo+hi+1)//2
                    if cost(v, t, k, m, pre) <= aim:
                        lo = v
                    else:
                        hi = v-1
            check(lo == 2*K*G or cost(lo+1, t, k, m, pre) > aim, 'maximality', K, t)
            F.append(lo)
            bud.append(aim)
        for t in range(k-1, 0, -1):
            F[t] = min(F[t], F[t+1])
        minfirst = min(minfirst, F[1])
        check(F[1] >= early(1) and F[k] >= K*G, 'start/end', K)

        # Endpoint values in units of 1/(G*den). C tracks the first K units.
        C, tail, base = [0], [0], [0]
        for t in range(1, K):
            count += 1
            check(F[t] >= max(F[t-1], t*G) and cost(F[t], t, k, m, pre) <= bud[t],
                  'budget', K, t)
            z = min(K*G, F[t])-min(K*G, F[t-1])
            base.append(z)
            C.append(C[-1] + z*u[t])
            tail.append(k*(F[t]-F[t-1]-z)*u[t])
        E = [0]
        for i in range(1, K+1):
            t = bisect_right(F, i*G)-1
            E.append(i*G*den - C[t] - ((i*G-F[t])*u[t+1] if t < k else 0))
        demand = [E[K]-v for v in E[1:K]]
        extra = sum(tail)-sum(demand)
        check(extra >= 0, 'endpoint', K)
        minend = min(minend, extra//(den*k))
        targets = [k*v+extra for v in demand]
        check(targets == sorted(targets, reverse=True) and targets[-1] >= 0,
              'ordered payments')

        # Level = left / (k * G * den * active). Keep the residual exactly.
        active, left, old, prev = k, 0, 0, k
        dif = [0]
        for t in range(1, K):
            left += k*tail[t]
            while active > 1 and left > active*targets[active-1]:
                left -= targets[active-1]
                active -= 1
            num = left*prev - old*active
            check(num >= 0 and left <= active*targets[active-1] and u[t] > 0,
                  'water level', K, t)
            dif.append((D//G)*base[t] + (D//G)*num//(k*active*prev*u[t]))
            old, prev = left, active
        check(left == active*targets[0], 'final level', K)
        for x in range(3, K+1):
            slack = sum(map(mul, dif, U[x])) - x*D*D
            check(slack >= 0, 'cutoff', K, x)
            minmass = min(minmass, (slack, K, x))

    check(count == (K0-2)*(K0-1)//2-1 == 158202, 'coverage')
    check(minmass[1:] == (27, 8) and minmass[0]*G//D**2 >= 5483, 'cutoff margin')
    check(minend >= 5626, 'endpoint margin')
    print('Prefixes, minimum first, endpoint, total margin in millionths and location:',
          count, minfirst, minend, minmass[0]*G//D**2, minmass[1:])


if __name__ == '__main__':
    profile()
    finite(caps())
    print('Exact certificate passed.')
