"""Exact integer checks for the equal-part defect formulas. Standard library only."""

from fractions import Fraction as F
from functools import lru_cache
from math import ceil, lcm, log


def extreme_weights(s, h, weights):
    """Row minimum and column maximum over all integer partitions.

    Only nonprivate colors are relevant. Columns may have arbitrarily many
    entries. For a specified minimum u, remove one copy, leaving pieces of
    size at least u with total at most h.
    """
    limit = min(s, h)
    den = lcm(*(F(w).denominator for w in weights))
    w = [int(den * x) for x in weights]
    if not (len(w) == limit + 1):
        raise AssertionError('check.py failed at check 18')
    lo = [0]
    for j in range(1, s + 1):
        lo.append(min(w[i] + lo[j-i] for i in range(1, min(limit, j) + 1)))
    hi = [0] * (h + 1)
    cols = []
    for u in range(limit, 0, -1):
        for j in range(u, h + 1):
            hi[j] = max(hi[j], w[u] + hi[j-u])
        cols.append(hi[h] + w[u])
    return F(lo[s], den), F(max(cols), den)


def exact_first_cap(s):
    return 10*s//17 + 1 + int(s % 17 == 5 or (s % 17 == 15 and s > 15))


def check_obstruction(s):
    h = exact_first_cap(s) - 1
    if h == 0:
        return
    if 17*h <= 10*s:
        # The real endpoint h'=10s/17 is a valid cap for every tested column.
        # Scale the entry weights to avoid rational parameters.
        w = [min(18*s, 51*x - min(max(17*x - 2*s, 0), 3*s))
             for x in range(h+1)]
        cap = 36*s
    else:
        a = h//2
        v = s-h-a
        if not (h in (5*v-1, 5*v-2)):
            raise AssertionError('check.py failed at check 48')
        if not (h != 5*v-1 or v >= 4):
            raise AssertionError('check.py failed at check 49')
        slope = F(1, 3) if h == 5*v-2 else F(v, 3*v-2)
        cap = 6*v-2
        w = [min(cap//2, x - slope*min(max(x-v, 0), a-v)) for x in range(h+1)]
    row, col = extreme_weights(s, h, w)
    if not (row >= cap >= col):
        raise AssertionError((s, h, row, cap, col))


def check_interval(p, paired, h, rem):
    """h is a multiple of p, s = paired*h + h/p + rem."""
    if not (h % p == 0 and 0 <= rem*(p*p+p-1) <= h):
        raise AssertionError('check.py failed at check 59')
    b = F(rem, h)
    z = F(1, p) + b
    s = paired*h + h//p + rem
    A = F(1, p+1) + b/(1+b)
    floor = F(paired, 2) + A
    if paired:
        if p == 2:
            mu = (F(1, 2)-A)/(1-z)
            d = mu*z - A
        elif p == 3:
            mu = F(2, 3)
            d = (mu*(1+z)-floor)/2
        else:
            mu = floor/(1+z)
            d = 0

    def weight(i):
        x = F(i, h)
        if x <= z:
            return (x - min(max(x-b, F(0)), z-2*b)/(p+1))/(1+b)
        return min(F(1, 2), max(A, mu*x-d))

    w = [weight(i) for i in range(1+min(s,h))]
    row, col = extreme_weights(s, h, w)
    if not (row == floor and col == 1):
        raise AssertionError((p, paired, h, s, row, floor, col))


class Matrix:
    """Accumulate actual color columns, checking defect and row sums."""
    def __init__(self, m, s, h):
        self.m, self.s, self.h = m, s, h
        self.rows = [0]*m
        self.used = 0
        self.worst = 0

    def color(self, counts):
        counts = list(counts)
        if not (all(0 <= i < self.m and type(x) is int and x >= 0 for i,x in counts)):
            raise AssertionError('check.py failed at check 97')
        if not (len(set(i for i,x in counts)) == len(counts)):
            raise AssertionError('check.py failed at check 98')
        total = sum(x for i,x in counts)
        if not total:
            return
        self.used += 1
        for i, x in counts:
            if x:
                self.worst = max(self.worst, total-x)
                self.rows[i] += x
        if not (self.worst <= self.h):
            raise AssertionError((self.s, self.h, counts))

    def fixed(self, ids, size, count):
        ids = list(ids)
        if not (len(ids) % size == 0):
            raise AssertionError('check.py failed at check 111')
        for j in range(0, len(ids), size):
            self.color((i, count) for i in ids[j:j+size])

    def finish(self, budget):
        if not (self.used <= budget):
            raise AssertionError('check.py failed at check 116')
        if not (all(v == self.s for v in self.rows)):
            raise AssertionError('check.py failed at check 117')
        if not (self.worst == self.h):
            raise AssertionError('check.py failed at check 118')


def first_example(s):
    h = exact_first_cap(s)
    if s == 15:
        X = Matrix(130, 15, 9)
        X.fixed(range(130), 2, 9)
        for i in range(40):
            X.color([(i,5), (40+2*i,4), (41+2*i,4)])
        for i in range(20):
            X.color([(120+i%10,3)] + [(40+4*i+j,2) for j in range(4)])
        X.fixed(range(40), 10, 1)
        X.finish(129)
        return 130
    a, e = divmod(h, 2)
    v = s-h-a
    if v <= 0:
        X = Matrix(6, s, h)
        X.fixed(range(6), 2, h)
        X.fixed(range(6), 3, s-h)
        X.finish(5)
        return 6
    # Determine counts using the unfilled amounts directly. Five blocks
    # supply each of two new columns. Keep the third new row for the next level.
    amounts = [v]
    while amounts[-1]:
        free = amounts[-1]
        y = min(s-h, h-4*free)
        small = s-h-y
        large = min(s-h, h-small)
        if not (0 <= small <= large and 0 <= s-h-large < free):
            raise AssertionError('check.py failed at check 149')
        amounts.append(s-h-large)
    levels = len(amounts)-1
    m = 8*10**levels-2
    X = Matrix(m, s, h)
    X.fixed(range(m), 2, h)
    count = 6*10**levels
    X.fixed(range(count), 3, a)
    pending = list(range(count))
    for old, new in zip(amounts, amounts[1:]):
        if not (len(pending) % 10 == 0):
            raise AssertionError('check.py failed at check 159')
        following = []
        for start in range(0, len(pending), 10):
            i = count
            count += 3
            current = pending[start:start+10]
            if not (all(s-X.rows[r] == old for r in current)):
                raise AssertionError('check.py failed at check 165')
            high = s-h-new
            low = h-high
            X.color([(i, high), (i+1, low), (i+2, low)])
            for j in range(2):
                group = [i+1+j] + current[5*j:5*j+5]
                X.color((r, s-X.rows[r]) for r in group)
            following.append(i)
        pending = following
    if not (count == m and len(pending) == 6):
        raise AssertionError('check.py failed at check 174')
    X.finish(m-1)
    return m


def example_294():
    weights = [0] + [6*i for i in range(1,9)] + [51,54,57,60,64,70,76,82,
               86,89,92,95,98] + [98+6*i for i in range(1,9)] + [146]*6 + [147]*7
    if not (extreme_weights(71,42,weights) == (293,294)):
        raise AssertionError('check.py failed at check 182')
    X = Matrix(294,71,42)
    X.fixed(range(294),2,42)
    X.fixed(range(168),3,21)
    X.fixed(range(252,294),7,7)
    for i in range(42):
        X.color([(252+i,22), (168+2*i,20), (169+2*i,20)])
        X.color([(168+2*i,9),(169+2*i,9)] + [(4*i+j,8) for j in range(4)])
    X.finish(293)


def unpaired_examples():
    X = Matrix(65,6,9)
    for i in range(20):
        X.color([(i,5),(20+2*i,4),(21+2*i,4)])
    for i in range(10):
        X.color([(60+i%5,3)] + [(20+4*i+j,2) for j in range(4)])
    X.fixed(range(20),10,1)
    X.finish(32)
    X = Matrix(147,29,42)
    X.fixed(range(84),3,21)
    X.fixed(range(126,147),7,7)
    for i in range(21):
        X.color([(126+i,22),(84+2*i,20),(85+2*i,20)])
        X.color([(84+2*i,9),(85+2*i,9)] + [(4*i+j,8) for j in range(4)])
    X.finish(73)
    for s in range(1,501):
        h = 10*s//7+1+int(s%7 == 2 or (s%7 == 6 and s>6))
        if not (exact_first_cap(s+h) == h):
            raise AssertionError('check.py failed at check 210')
        if not (exact_first_cap(s+h-1) >= h):
            raise AssertionError('check.py failed at check 211')
        X = Matrix(21,s,(3*s+1)//2 + int(s%4 == 2))
        d,j = divmod(s,4)
        if j < 3:
            X.fixed(range(21),3,s-d)
            X.fixed(range(21),7,d)
        else:
            for i in range(7):
                X.color([(i,3*d+3),(i+7,3*d+2),(i+14,3*d+2)])
            for i in range(3):
                X.color((u,s-X.rows[u]) for u in range(i,21,3))
        X.finish(10)


def check_groups(m, s, p, r, paired):
    """Test sufficient rounding criteria by constructing the matrix."""
    if not (m % r == m % (p+1) == 0 and (not paired or m % 2 == 0)):
        raise AssertionError('check.py failed at check 227')
    H = ceil(F(s)/(paired + F(1,p) + F(1,r-1)))
    k = paired*(m//2) + m//(p+1) + m//r
    for h in [H, H+1]:
        X = Matrix(m, s, h)
        if paired:
            X.fixed(range(m), 2, h)
        left = s - paired*h
        a,e = divmod(h, p)
        if a + h//(r-1) >= left:
            X.fixed(range(m), p+1, min(a,left))
            X.fixed(range(m), r, max(0, left-a))
        elif (left > a and
              (r-1)*(left-a-1) + (r*(p+1-e)+p)//(p+1) - int(left == a+1) <= h):
            for j in range(0,m,p+1):
                X.color((j+i, a+int(i<e)) for i in range(p+1))
            ids = sorted(range(m), key=X.rows.__getitem__)
            for j in range(m//r):
                X.color((i,s-X.rows[i]) for i in ids[j::m//r])
        elif paired:
            continue
        else:
            return None
        X.finish(k)
        if paired and p == 2 and r == 7:
            if not (h == (3*s+4)//5 + int(s%10 == 5)):
                raise AssertionError('check.py failed at check 252')
        return h
    raise AssertionError((m,s,p,r,paired))


def direct_min_colors(m, s, h):
    """Independent small-instance solver, recursing by unlabeled columns."""
    @lru_cache(None)
    def best(rem):
        if not rem:
            return 0
        ans = len(rem)
        bound = max(rem[0], h + min(h, rem[0]))
        need = (sum(rem) + bound - 1)//bound
        choice = []

        def column(j, mass, least):
            nonlocal ans
            if ans == need:
                return
            if j == len(rem):
                left = tuple(sorted((u-v for u,v in zip(rem,choice) if u>v), reverse=True))
                ans = min(ans, 1+best(left))
                return
            top = rem[j] if j == 0 or rem[j] != rem[j-1] else choice[-1]
            for x in range(top, int(j == 0)-1, -1):
                new = min(least, x) if x else least
                if mass+x-new > h:
                    continue
                choice.append(x)
                column(j+1,mass+x,new)
                choice.pop()

        column(0, 0, s)
        return ans
    return best((s,)*m)


def lower(m,k,s):
    if 2*k == m:
        return s
    e = int(2*k>m)
    x = F(k,m)-F(e,2)
    p = ceil(1/x)-1
    theta = x-F(1,p+1)
    return max(exact_first_cap(s), ceil(F(s)/(e + F(1,p) + theta/(1-theta))))


def near_threshold_check(eta):
    """Floating-point stress tests for (12), concentrated near its bends."""
    alpha = log(10,4)
    tau = 1e-4
    q = 0.2
    R = 0.7-eta
    d = 2*eta/3

    def P(t):
        return tau*(t/tau)**alpha/alpha if t <= tau else tau/alpha+t-tau

    def Q(t):
        return P(t+d)-P(d)

    def W(x):
        if x <= q:
            t = q-x
            return q-max(Q(t), 9*t/8-q/8)
        if x <= R/2:
            t = x-q
            return q + (min(5*Q(t/4), 0.6*t) if t <= 0.01 else
                        0.006 + (t-0.01)*0.094/(R/2-q-0.01))
        if x <= R:
            return 0.6-W(R-x)
        return 0.6

    values = [0, q, 0.21, R/2, R-0.21, R-q, 0.5, R, 1]
    points = sorted({x+f*scale for x in values
                     for f in [-12,-5,-3,-1,-0.5,-0.1,0,0.1,0.5,1,3,5,12]
                     for scale in (eta,tau,0.01) if 0 <= x+f*scale <= 1})
    tol = 5e-13
    E = 10*P(13*eta)
    count = 0
    for x in points:
        if x <= R:
            if not (W(x)+W(R-x) >= 0.6-tol):
                raise AssertionError('check.py failed at check 335')
            for y in points:
                if x+y > R:
                    break
                if not (W(x) + W(y) + W(R - x - y) >= 0.6 - tol):
                    raise AssertionError((x, y))
                count += 1
        if x >= 0.5:
            if not (W(x) + 2*W(1-x) <= 1.2+E+tol):
                raise AssertionError('check.py failed at check 342')
        if x > q:
            for n in (1,2,3,4):
                y = (1-n*x)/(5-n)
                if y > 0:
                    if not (n*W(x)+(6-n)*W(y) <= 1.2+tol):
                        raise AssertionError('check.py failed at check 347')
    return count


if __name__ == '__main__':
    for s in range(1,401):
        check_obstruction(s)
    print('integer obstruction certificates: 400 sizes',flush=True)
    cap15 = [0,26,49,64,79,102,128,128,130,130]
    if not (extreme_weights(15,9,cap15) == (258,260)):
        raise AssertionError('check.py failed at check 356')
    print('s=15, h=9 certificate: 258 / 260',flush=True)
    example_294()
    print('s=71, h=42 certificate and construction: 293 / 294',flush=True)
    unpaired_examples()
    print('unpaired examples: 65 and 147 rows, plus 500 size tests',flush=True)
    grids = 0
    for p in range(2,9):
        for paired in (0,1):
            for j in range(1,4):
                for rem in range(j+1):
                    check_interval(p,paired,p*(p+1)*j,rem)
                    grids += 1
            check_interval(p,paired,p*(p*p+p-1),p)
            grids += 1
    print('interval weight grids:',grids,flush=True)
    tested = 0
    for m in range(3,8):
        for s in range(1,5):
            for h in range(0,2*s+1):
                chi = direct_min_colors(m,s,h)
                if not (1 <= chi <= m):
                    raise AssertionError('check.py failed at check 377')
                for k in range(1,m):
                    if not (chi > k or h >= lower(m, k, s)):
                        raise AssertionError((m, k, s, h, chi))
                tested += 1
    print('small exact column recursions:',tested,flush=True)
    blocks = [first_example(s) for s in range(1,181)]
    print('first-saving constructions:',len(blocks),'largest row count:',max(blocks),flush=True)
    uniform = 0
    for p in range(2,7):
        for paired in (0,1):
            for r in range(p*(p+1)+1,p*(p+1)+6):
                m = lcm(p+1,r,2)
                for s in range(1,60):
                    uniform += int(check_groups(m,s,p,r,paired) is not None)
    for m in [42,84]:
        for s in range(1,251):
            check_groups(m,s,2,7,1)
    print('rounded group constructions:',uniform+500,flush=True)
    close = sum(near_threshold_check(eta) for eta in (1e-6,1e-7,1e-8,1e-9))
    print('near-threshold split tests (floating point):',close)
