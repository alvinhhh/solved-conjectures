"""Run all cumulative selection certificates with python3 -B check.py."""

from itertools import accumulate

SMALL = (
    13, 8,
    (1, 3, 6, 10, 17),
    (1, 2, 4, 7, 18),
    (496, 305, 210, 123, 78),
    (0, 1, 4, 7),
)

MEDIUM = (
    33, 20,
    (1, 3, 6, 12, 21, 37, 58, 93),
    (1, 2, 4, 7, 13, 23, 37, 94),
    (100000, 60606, 40128, 23567, 15766, 9692, 6325, 4643),
)

LARGE = (
    8271, 5000,
    (1, 3, 6, 12, 22, 40, 71, 125, 216, 365, 592, 885, 1360),
    (1, 2, 4, 7, 13, 23, 41, 72, 125, 214, 354, 538, 1361),
    (10000000, 6045218, 3975599, 2288060, 1477130, 901866, 563825,
     348019, 216888, 136847, 88329, 60244, 46474),
)


EXTENDED = (
    83, 50,
    (1, 3, 6, 12, 22, 38, 66, 113, 193, 326, 540, 865, 1307, 1771, 2417),
    (1, 2, 4, 7, 12, 21, 36, 62, 106, 180, 301, 492, 767, 961, 2418),
    (100000000, 60240963, 39246140, 21944718, 12999985, 7855628, 4549801,
     2653331, 1532813, 884087, 514948, 306204, 188687, 124692, 100539),
    (0, 1, 3, 7, 14, 25, 44, 76, 132, 225, 378, 620, 980, 1412),
)


SHARP = (
    33203, 20000,
    (1, 3, 6, 12, 22, 38, 66, 113, 197, 339, 582, 1000, 1718, 2948, 5055,
     8662, 14827, 25326, 43112, 72945, 122096, 228525),
    (1, 2, 4, 7, 12, 21, 36, 62, 107, 184, 316, 543, 933, 1603, 2757,
     4750, 8210, 14280, 25158, 45650, 90872, 228526),
    (100000000, 60235520, 39233025, 21920729, 12965154, 7812554, 4501088,
     2600307, 1476388, 845973, 483086, 275653, 157327, 89842, 51329, 29329,
     16760, 9585, 5486, 3143, 1800, 1003),
    (0, 1, 3, 7, 14, 25, 44, 76, 133, 230, 395, 679, 1168, 2007, 3449,
     5934, 10226, 17686, 30815, 54618, 102142),
)


def compressed(data):
    """Direct slot maxima using intervals of constant row values and type bounds."""
    N, D, W, Q, V, C = data
    b = len(W)
    if not (b == len(Q) == len(V) == len(C)+1):
        raise AssertionError('check.py failed at check 57')
    if not (0 < Q[0] and V[-1] > 0 and Q[-1] == W[-1]+1):
        raise AssertionError('check.py failed at check 58')
    for i in range(b-1):
        if not (0 < W[i] < W[i+1] and Q[i] < Q[i+1] and Q[i] <= W[i]):
            raise AssertionError('check.py failed at check 60')
        if not ((W[i-1] if i else 0) <= C[i] < W[i]):
            raise AssertionError('check.py failed at check 61')
        if not (V[i] > V[i+1]):
            raise AssertionError('check.py failed at check 62')
    # The half-open intervals [l,r) split after each cutoff and each deadline.
    # Splitting also at q and q+1 keeps each slot's admissible types fixed.
    cuts = sorted({1, *(w+1 for w in W), *(c+1 for c in C), *Q,
                   *(q+1 for q in Q[:-1])})
    intervals = list(zip(cuts,cuts[1:]))
    def value(i,t):
        if t > W[i]:
            return 0
        for h in range(i):
            if t <= C[h]:
                return V[h]
        return V[i]
    rows = [[value(i,l) for l,r in intervals] for i in range(b)]
    prefix = [list(accumulate((v*(r-l) for v,(l,r) in zip(row,intervals)),initial=0))
              for row in rows]
    for i,row in enumerate(rows):
        if not (all(a>=x>=0 for a,x in zip(row,row[1:]))):
            raise AssertionError('check.py failed at check 79')
        if i:
            if not (all(not a or a>=x for a,x in zip(rows[i-1],row))):
                raise AssertionError('check.py failed at check 81')
            if not (prefix[i][-1] >= prefix[i-1][-1]):
                raise AssertionError('check.py failed at check 82')
    gaps = []
    for j,w in enumerate(W):
        end = cuts.index(w+1)
        M = U = 0
        for u,(l,r) in enumerate(intervals[:end]):
            # Contribution of any fixed type is affine in s on [l,r).
            candidates = [i for i in range(b) if W[i] >= l
                          and (l < Q[j] or i > j)
                          and all(l > Q[h] or i <= h for h in range(j))]
            def score(i,s):
                return prefix[i][end]-prefix[i][u]-(s-l)*rows[i][u]
            first = max(score(i,l) for i in candidates)
            last = max(score(i,r-1) for i in candidates)
            if not (any(score(i,l)==first and score(i,r-1)==last for i in candidates)):
                raise AssertionError('check.py failed at check 96')
            U += (first+last)*(r-l)//2
            for s in (l,r-1):
                if not (score(j,s) == max(score(i,s) for i in range(b))):
                    raise AssertionError('check.py failed at check 99')
            M += (score(j,l)+score(j,r-1))*(r-l)//2
        gaps.append(D*M-N*U)
    if not (min(gaps)>0):
        raise AssertionError('check.py failed at check 102')
    print(f'n={sum(W)} excludes {N}/{D}, margins {gaps}')
    return gaps


def verify(data):
    """Build the rows and maximize each position independently under a first miss."""
    N, D, W, Q, V = data[:5]
    C = data[5] if len(data) == 6 else tuple(q-1 for q in Q[:-1])
    b = len(W)
    if not (b == len(Q) == len(V) and Q[-1] == W[-1] + 1):
        raise AssertionError('check.py failed at check 112')
    if not (0 < Q[0] and V[-1] > 0):
        raise AssertionError('check.py failed at check 113')
    for j in range(1, b):
        if not (W[j-1] < W[j] and Q[j-1] < Q[j] and Q[j-1] <= W[j-1]):
            raise AssertionError('check.py failed at check 115')
        if not (V[j-1] > V[j] and Q[j-1]-1 <= C[j-1] < W[j-1]):
            raise AssertionError('check.py failed at check 116')
        if not (j == 1 or C[j-1] > C[j-2]):
            raise AssertionError('check.py failed at check 117')
    rows = []
    for j in range(b):
        row = [0]
        for t in range(1, W[-1]+1):
            h = next(i for i in range(j+1) if i == j or t <= C[i])
            row.append(V[h] if t <= W[j] else 0)
        if not (all(a >= c >= 0 for a, c in zip(row[1:], row[2:]))):
            raise AssertionError('check.py failed at check 124')
        for earlier in rows:
            if not (all(a == 0 or a >= c for a, c in zip(earlier, row))):
                raise AssertionError('check.py failed at check 126')
        if not (not rows or sum(row) >= sum(rows[-1])):
            raise AssertionError('check.py failed at check 127')
        rows.append(row)
    prefix = [list(accumulate(row)) for row in rows]
    margins = []
    for j, w in enumerate(W):
        score = sum(t*rows[j][t] for t in range(1,w+1))
        cap = 0
        for s in range(1,w+1):
            # An earlier successful target h covering s restricts its type to <= h.
            # A failed target j restricts all slots s >= Q[j] to types > j.
            allowed = [i for i in range(b)
                       if (s < Q[j] or i > j) and W[i] >= s
                       and all(s > Q[h] or i <= h for h in range(j))]
            cap += max(prefix[i][w]-prefix[i][s-1] for i in allowed)
        margins.append(D*score-N*cap)
    print(f'n={sum(W)} excludes {N}/{D}, margins {margins}')
    if not (min(margins) > 0):
        raise AssertionError('check.py failed at check 143')
    return rows


def enumerate_small(rows):
    """Enumerate every active sorted type word, using no target restrictions."""
    N, D, W, _, _, _ = SMALL
    opt = [sum(t*row[t] for t in range(1,w+1)) for w,row in zip(W,rows)]
    word = []
    def visit(lo):
        if len(word) == W[-1]:
            for m,w in zip(opt,W):
                f = sum(sum(rows[i][s:w+1]) for s,i in enumerate(word[:w],1))
                if D*m > N*f:
                    return 1
            raise AssertionError(word)
        count = 0
        for i in range(lo,len(rows)):
            if W[i] > len(word):
                word.append(i)
                count += visit(i)
                word.pop()
        return count
    print('Every sorted active word fails for n=37. Word count:', visit(0))


if __name__ == '__main__':
    import audit
    import barrier
    import coupled
    import exact
    import synthesis

    for data in (coupled.STRONG, coupled.PAIR):
        N, D, w, q, c, v, pairs = data
        if not (synthesis.levels(N, D, w, q, c, v[0], pairs) == v):
            raise AssertionError('check.py failed at check 178')
        if not (tuple(coupled.verify(data)) == audit.margins(*data)[0]):
            raise AssertionError('check.py failed at check 179')
    exact.exact()
    enumerate_small(verify(SMALL))
    verify(MEDIUM)
    verify(LARGE)
    verify(EXTENDED)
    compressed(SHARP)
    audit.read_tables()
    barrier.check_finite()
    barrier.check_tail()
    for instance in (SMALL, EXTENDED, SHARP):
        audit.test_policy(instance)
