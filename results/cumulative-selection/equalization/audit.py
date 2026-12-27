"""Cross-checks from the printed integer windows and unscaled rational definitions."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path

import data
import verify

check = data.check
table = Path(__file__).with_name('PROOF.md').read_text().split(
    r'\begin{array}{rr|rr|rr|rr}')[1].split(r'\end{array}')[0]
rows = [[int(v) for v in row.strip('\\').split('&')] for row in table.strip().splitlines()]
pairs = [(row[i], row[i+1]) for i in range(0, 8, 2) for row in rows]
check(pairs == list(zip(data.P[1:], data.raw)) and len(pairs) == 36, 'printed score')
G = 10**6
scale = 10**5
norm = sum((p-scale)*w for p, w in pairs)
rho = Q(41, 19)
r = Q(27, 8)


def direct(numerator, t):
    return sum(w*(min(numerator, p*t)-scale*t) for p, w in pairs)


@lru_cache(None)
def score(x, t):
    return Q(direct(scale*x, t), t*norm) if x > t else Q(0)


def integrate():
    """Use a different log series and integrate by parts in both tail integrals."""
    def low(a, b):
        z = (b-a)/b
        check(0 <= z < 1, 'log ratio')
        return sum(z**i/i for i in range(1, 25))

    pts = data.preprofile()
    end = pts[-1][0]
    knots = [Q(1)] + [Q(p, scale) for p, w in pairs]
    I = J = Q(0)
    H = (1 - score(end.denominator, end.numerator))/2
    for x, y in zip(knots, knots[1:]):
        lam = Q(sum(w*scale for p, w in pairs if p >= scale*y), norm)
        I += data.s*lam*low(x, y)
        u, v = max(1/y, end), 1/x
        if u < v:
            J += rho*lam*(low(u, v) - (v-u)/2 - (end-end*end/2)*(1/u-1/v))
        # H = (1-U(b))/2 - int f(y)^2 lambda/(2 y^2) dy.
        for (a, f), (d, g) in zip(pts, pts[1:]):
            u, v = max(1/y, a), min(1/x, d)
            if u >= v:
                continue
            m = (g-f)/(d-a)
            b = f-a*m
            z = (v-u)/v
            log = low(u, v)
            if b*m < 0:
                log += z**25/(25*(1-z))
            H -= lam*(b*b*(1/u-1/v) + 2*b*m*log + m*m*(v-u))/2
    check(I >= Q('1.000214') and J-H >= Q('.000207'), 'independent integral bounds')
    print('Integral margins in millionths:', (I-1)*G//1, (J-H)*G//1, flush=True)


def charges(caps):
    """Compare every charge coefficient to the direct sum of window lengths."""
    for a in range(2, 564):
        t = a-1
        for (p, _), (A, C, d) in zip(pairs[:-1], verify.fees(a)):
            num = direct(p, 1)
            dx = direct(p*a, t) - num*t
            check(dx > 0 and d == dx and A == 41*t*num, 'gain', a, p)
            check(C*scale == 41*t*a*G*(num*scale + norm*(p-scale)), 'offset', a, p)
    # Test the small-prefix inequalities without the cost formula.
    for t in range(1, 167):
        v = verify.early(t)
        credit = rho*sum(caps[i]-G*i for i in range(1, t+1))
        credit -= sum(max(0, v-i*G) for i in range(1, v//G+1))
        credit -= sum(max(0, z-v) for z in caps[1:t+1])
        check(credit >= 0 and all(19*d*credit >= A*caps[t+1]-C
                                  for A, C, d in verify.fees(t+1)), 'early', t)
    print('Direct charge and small-prefix checks passed.', flush=True)


def payment(K, caps):
    """Invert the cost by walking its breakpoints and pay the positions directly."""
    k = K-1
    m = [min(Q(z, G), K) for z in caps[:K]]
    D = [Q(0), Q(0)]
    for a in range(2, K):
        values = [Q(0)]
        for p, _ in pairs[:-1]:
            value = Q(direct(p, 1), norm)
            gain = Q(direct(p*a, a-1), (a-1)*norm)-value
            values.append(rho*((m[a]-a)*value-a*(Q(p, scale)-1))/gain)
        D.append(max(values))
    D.append(Q(0))
    F = [0]
    for t in range(1, K):
        budget = rho*sum(m[a]-a for a in range(1, t+1))-D[t+1]
        cost = Q(t*(t-1), 2)+sum(max(0, z-t) for z in m[1:t+1])
        check(cost <= budget, 'breakpoint', K, t)
        left = Q(t)
        breaks = set(m[1:t+1]) | set(range(t+1, K)) | {2*K}
        for right in sorted(v for v in breaks if v > t):
            slope = min(k, int(left))-sum(z > left for z in m[1:t+1])
            if cost+slope*(right-left) > budget:
                left += (budget-cost)/slope
                break
            cost += slope*(right-left)
            left = Q(right)
        F.append(Q(left*G//1, G))
    F = [min(F[t:]) for t in range(K)]
    check(F[k] >= K, 'endpoint mass', K)
    # Direct demands at the endpoint and tail values by time.
    def base(i, t):
        return max(0, min(F[t], K)-i)
    def increment(i, t):
        return base(i, t)-base(i, t-1)
    dem = [K-i-sum(increment(i, t)*score(K, t) for t in range(1, K))
           for i in range(1, K)]
    tail = [k*max(0, F[t]-max(K, F[t-1]))*score(K, t) for t in range(1, K)]
    delta = (sum(tail)-sum(dem))/k
    check(delta >= Q('.005626'), 'surplus', K)
    debt = [v+delta for v in dem]
    W = [[Q(0)]*K for _ in range(k)]
    V = [Q(0)]
    for t in range(1, K):
        # Share current endpoint value equally until a demand is filled, then repeat.
        amount = tail[t-1]
        given = [Q(0)]*k
        while amount:
            active = [i for i, z in enumerate(debt) if z > 0]
            check(active and amount > 0, 'allocation', K, t)
            each = min(amount/len(active), min(debt[i] for i in active))
            for i in active:
                given[i] += each
                debt[i] -= each
            amount -= each*len(active)
        V.append(V[-1]+increment(0, t)+given[0]/score(K, t))
        for i in range(k):
            W[i][t] = increment(i+1, t)+given[i]/score(K, t)
        paid = sum(sum(row[1:t+1]) for row in W)
        charge = sum(max(0, m[a]-V[t]) for a in range(1, t+1))
        check(paid+charge+D[t+1] <= rho*sum(m[a]-a for a in range(1, t+1)),
              'direct budget', K, t)
    check(not any(debt), 'unpaid demand', K)
    for i, row in enumerate(W, 1):
        ceiling = i+sum(row)
        check(ceiling >= K, 'ceiling', K, i)
        A = [max(0, min(z, ceiling)-i) for z in V]
        check(row[1:] == [v-u for u, v in zip(A, A[1:])], 'realization', K, i)
        for x in range(i+1, K+1):
            total = sum(row[t]*score(x, t) for t in range(1, x))
            check(total >= x-i and (x < K or total == x-i+delta), 'direct mass', K, i, x)
    if K <= 8:
        # All positions through K, including one outside the horizon.
        for a in range(1, K+1):
            for i in range(1, K+1):
                row = W[i-1] if i < K else [Q(0)]*K
                C = rho*(m[a]-a)-max(0, m[a]-i-sum(row[1:a+1])) if a < K else 0
                for x in range(2, int(r*K)+3):
                    X = min(x, K)
                    lhs = max(0, X-i)+C*score(x, a)
                    rhs = rho*max(0, X-a)+sum(row[t]*score(x, t)
                                             for t in range(1, min(a,k)+1))
                    if a > 1:
                        rhs += D[a]*(score(x, a-1)-score(x, a))
                    check(lhs <= rhs, 'direct row', K, a, i, x)
    print('All direct position checks passed at K =', K, flush=True)


if __name__ == '__main__':
    integrate()
    bounds = verify.caps()
    charges(bounds)
    for K in [3, 4, 5, 8, 27, 51, 75]:
        payment(K, bounds)
