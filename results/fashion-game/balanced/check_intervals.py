"""Independent checks on the interval construction and critical deviations."""

from collections import Counter
from fractions import Fraction as F
from math import ceil, log
from check import extreme_weights


def verify_block(p, paired, j, s):
    """Match piece multisets, without expanding exponentially many rows."""
    r = p*(p+1)
    L, B = (p-1)*(r-2), p*(r-1)
    S = sum(L**i for i in range(j))
    b = F((p-1)*S, 1+(p-1)*(r-1)*S)
    h = p*ceil(F(s)/(p*(paired+F(1,p)+b)))
    if paired and h >= s:
        return 0
    u = h//p
    v = s-paired*h-u
    if v <= 0:
        return 0

    rows = Counter()
    cols = Counter()
    m = k = 0

    def add_rows(copies, *pieces):
        nonlocal m
        parts = ([h] if paired else []) + list(pieces)
        if not (all(isinstance(x,int) and x >= 0 for x in parts)):
            raise AssertionError('check_intervals.py failed at check 30')
        if not (sum(parts) == s):
            raise AssertionError('check_intervals.py failed at check 31')
        m += copies
        for x in parts:
            if x:
                rows[x] += copies

    def add_colors(copies, *pieces):
        nonlocal k
        cells = [x for x in pieces if x]
        if cells:
            k += copies
            if not (sum(cells)-min(cells) <= h):
                raise AssertionError('check_intervals.py failed at check 42')
            for x in cells:
                cols[x] += copies

    leaves = r*B**j
    add_rows(leaves,u,v)
    if not (leaves % (p+1) == 0):
        raise AssertionError('check_intervals.py failed at check 48')
    add_colors(leaves//(p+1), *([u]*(p+1)))
    pending = v
    # Work with absolute cell sizes. Fill a new r-row column to its budget
    # subject to the pending cells, then maximize the large group entry.
    for i in range(j):
        copies = r*B**(j-1-i)
        leftover = min(h-(r-2)*pending, v+ceil(F(v,p-1)))
        small = s-paired*h-leftover
        large = min(s-paired*h,h-(p-1)*small)
        new = s-paired*h-large
        add_rows(copies,large,new)
        add_rows(p*copies,small,leftover)
        add_colors(copies,large,*([small]*p))
        add_colors(p*copies,leftover,*([pending]*(r-1)))
        pending = new
    if not (pending == 0):
        raise AssertionError('check_intervals.py failed at check 64')
    if paired:
        if not (m % 2 == 0):
            raise AssertionError('check_intervals.py failed at check 66')
        add_colors(m//2,h,h)
    if not (rows == cols):
        raise AssertionError('check_intervals.py failed at check 68')
    if not (k <= (F(paired,2)+F(1,p))*m-1):
        raise AssertionError('check_intervals.py failed at check 69')
    if not (m == r*(B**j + (p+1)*sum(B**i for i in range(j)))):
        raise AssertionError('check_intervals.py failed at check 70')
    return m


def test_power(p):
    """Numerical checks for the two critical supports. No external solvers."""
    r = p*(p+1)
    a, b = 1/p, 1/(r-1)
    L, B = (p-1)*(r-2), p*(r-1)
    alpha = log(B,L)
    c = ((p-1)/p + min(p/(p+1),1/alpha))/2
    if not ((p-1)/p < c < min(p/(p+1),1/alpha)):
        raise AssertionError('check_intervals.py failed at check 81')
    tau = 1e-3/(r-1)
    eta = tau*tau/2
    d = p*eta/(L-1)
    t0 = (r-1)*(r-2)*tau
    t1 = (a-b-eta)/2
    if not t0 < t1:
        return 0

    def P(x):
        return tau*(x/tau)**alpha/alpha if x < tau else tau/alpha+x-tau

    def Q(x):
        return P(x+d)-P(d)

    def V(x):
        return (r-1)*Q(x/(r-2))

    def J(x):
        if x <= t0:
            return min(V(x),c*x)
        return c*t0+(x-t0)*(((p+1)*b/2-b)-c*t0)/(t1-t0)

    if not (abs(J(t1)-(p-1)*b/2) < 1e-13):
        raise AssertionError('check_intervals.py failed at check 104')
    if not (c < (J(t1)-J(t0))/(t1-t0) < 1):
        raise AssertionError('check_intervals.py failed at check 105')
    tol = 1e-13
    count = 0
    for f in (0, 0.25, 0.75, 1, 1.25, 2, 3, 5, 10):
        for scale in [eta,d,tau,(r-2)*tau,t0,b/100]:
            t = f*scale
            if t > min(b/4,(a-b)/8):
                continue
            # A single high cell shifts by t, and all others just compensate.
            if not (J(t) <= (r-1)*Q(t/(r-2))+tol):
                raise AssertionError('check_intervals.py failed at check 114')
            u = t/(p-1)
            primary = Q(t+eta) + p*(Q(max(eta-u,0)) - J(max(u-eta,0)))
            if not (primary <= ((p+1)*Q(eta)+Q(p*eta)+(B-1)*P(d))+tol):
                raise AssertionError('check_intervals.py failed at check 117')
            # Mix several positive deviations of the same size.
            for high in range(1,p):
                u = high*t/(p-high)
                if u > min(b/4,(a-b)/8):
                    continue
                gain = high*Q(t+eta) + (p+1-high)*(Q(max(eta-u,0))-J(max(u-eta,0)))
                if not (gain <= (p+1)*Q(eta)+Q(p*eta)+(B-1)*P(d)+tol):
                    raise AssertionError('check_intervals.py failed at check 124')
                count += 1
    return count


def threshold(p, paired, s):
    r = p*(p+1)
    gamma = paired + F(1,p) + F(1,r-1)
    h = int(s/gamma) + 1
    u,e = divmod(h,p)
    v = s-paired*h-u
    if not (v >= 4*(p+1)**2):
        raise AssertionError('check_intervals.py failed at check 135')
    score = h-(r-1)*v+p*e
    return h, bool(e and score <= 1)


def threshold_block(p, paired, s):
    """Verify the admissible cap by direct integer pattern accounting."""
    r = p*(p+1)
    h0, extra = threshold(p,paired,s)
    h = h0 + extra
    u,e = divmod(h,p)
    v = s-paired*h-u
    d = (r-1)*v-h
    if d <= 0:
        m = pending = r
        rows = Counter({(u,v):m})
        colors = Counter({(u,)*(p+1):p})
        left = v
    else:
        m = r*(r-d-1)
        a = m//(p+1)*e
        rows = Counter({(u+1,v-1):a, (u,v):m-a})
        colors = Counter({(u+1,)*e + (u,)*(p+1-e):m//(p+1),
                          (v-1,)*(d+1)+(v,)*(r-d-1):r-p*e})
        pending = a - (d+1)*(r-p*e)
        left = v-1
    if not (pending > 0 and pending % r == 0):
        raise AssertionError('check_intervals.py failed at check 161')
    while left:
        # Compute each next column directly from its available budget.
        copies = p*(r-1)
        rows = Counter({k:n*copies for k,n in rows.items()})
        colors = Counter({k:n*copies for k,n in colors.items()})
        m = m*copies + (p+1)*pending
        new_res = min(h-(r-2)*left, v+max(0,ceil(F(v-e,p-1))))
        low = s-paired*h-new_res
        high = min(s-paired*h,h-(p-1)*low)
        goal = s-paired*h-high
        if not (0 <= goal < left):
            raise AssertionError('check_intervals.py failed at check 172')
        rows[(low,new_res)] += p*pending
        rows[(high,goal)] += pending
        colors[(high,)+(low,)*p] += pending
        colors[(new_res,)+(left,)*(r-1)] += p*pending
        left = goal
    if not (sum(rows.values()) == m):
        raise AssertionError('check_intervals.py failed at check 178')
    if paired:
        rows = Counter({(h,)+k:n for k,n in rows.items()})
        colors[(h,h)] += m//2
    have = Counter()
    need = Counter()
    for parts, qty in rows.items():
        if not (min(parts) >= 0 and sum(parts) == s):
            raise AssertionError('check_intervals.py failed at check 185')
        for size in parts:
            if size:
                have[size] += qty
    for parts, qty in colors.items():
        if not (qty >= 0 and min(parts) > 0):
            raise AssertionError('check_intervals.py failed at check 190')
        if not (sum(parts)-min(parts) <= h):
            raise AssertionError('check_intervals.py failed at check 191')
        for size in parts:
            need[size] += qty
    if not (have == need):
        raise AssertionError('check_intervals.py failed at check 194')
    if not (sum(colors.values()) < (F(paired,2)+F(1,p))*m):
        raise AssertionError('check_intervals.py failed at check 195')
    return d > 0, extra


def threshold_lower(p,paired,s):
    """Exact partition minima and maxima at rejected rounded caps."""
    h,extra = threshold(p,paired,s)
    if not (extra):
        raise AssertionError('check_intervals.py failed at check 202')
    r = p*(p+1)
    u,e = divmod(h,p)
    v = s-paired*h-u
    cap = r*v-p*e
    lam = F(u-p*v+e, u-v)
    z = F(u+v,h)
    if p == 3:
        mu = F(2,3)
        off = (mu*(1+z) - F(1,2) - F(1,p))/2
    else:
        mu = (F(1,2)+F(1,p))/(1+z)
        off = F(0)
    def w(x):
        if x <= u+v:
            return (x-lam*min(max(x-v,0),u-v))/cap
        return min(F(1,2),max(F(1,p),mu*x/h-off))
    weights = [w(i) for i in range(min(h,s)+1)]
    row,col = extreme_weights(s,h,weights)
    if not (col <= 1 and row >= F(paired, 2) + F(1, p)):
        raise AssertionError((p, s, row, col))


if __name__ == '__main__':
    cases, total, largest = 0, 0, 0
    for p in range(2,10):
        r = p*(p+1)
        L = (p-1)*(r-2)
        for paired in (0,1):
            for j in range(1,6):
                T = (p-1)*sum(L**i for i in range(j))
                h = p*(1+(r-1)*T)
                s = paired*h+h//p+p*T
                for offset in [0,-1,-2,-p,1,p+1]:
                    m = verify_block(p,paired,j,s+offset)
                    if m:
                        cases += 1
                        largest = max(largest,m)
        total += test_power(p)
    print('integer interval blocks:',cases,'largest multiplicity:',largest)
    print('critical deviation inequalities (floating point):',total)

    stats = Counter()
    for p in range(2,10):
        r = p*(p+1)
        for paired in (0,1):
            gamma = paired + F(1,p) + F(1,r-1)
            period = gamma.numerator
            start = ceil(gamma*(r-1)*(4*(p+1)**2+4))
            extra_residues = []
            for s in range(start,start+period):
                finding = threshold_block(p,paired,s)
                stats[finding] += 1
                if finding[1]:
                    extra_residues.append(s%period)
            if not (len(extra_residues) == (r-2)//2):
                raise AssertionError('check_intervals.py failed at check 256')
            if p==3 and paired:
                if not (sorted(extra_residues) == [7,24,27,37,44]):
                    raise AssertionError('check_intervals.py failed at check 258')
    print("integer first-saving blocks by (mixed seed, extra unit):",dict(stats))
    cases = 0
    for p in (2,3):
        for paired in (0,1):
            r = p*(p+1)
            gamma = paired + F(1,p) + F(1,r-1)
            start = ceil(gamma*(r-1)*(4*(p+1)**2+4))
            for s in range(start,start+gamma.numerator):
                if threshold(p,paired,s)[1]:
                    threshold_lower(p,paired,s)
                    cases += 1
                    break
    print("exact interval obstruction certificates:", cases)
