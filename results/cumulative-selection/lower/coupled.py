"""Independent integer checks for coupled deadline constraints."""
from itertools import accumulate
from bisect import bisect_left


PAIR = (
    1661, 1000,
    (1, 3, 6, 13, 19, 31, 42, 66, 86, 135, 181, 271, 427, 638),
    (1, 2, 4, 7, 10, 16, 21, 34, 44, 72, 94, 156, 254, 639),
    (0, 1, 3, 8, 11, 20, 24, 44, 50, 92, 107, 197, 332),
    (100000000, 60204695, 39158773, 21784996, 14559666, 9506851, 6765883,
     4667125, 3391052, 2334343, 1644847, 1188002, 752556, 537420),
    (3, 5, 7, 9),
)


STRONG = (
    831, 500,
    (1, 3, 6, 13, 19, 32, 43, 71, 92, 148, 190, 306, 391, 629, 806,
     1292, 1671, 2671, 3540, 5633, 8159, 13006, 22055),
    (1, 2, 4, 7, 10, 16, 22, 35, 46, 73, 95, 151, 196, 312, 406,
     648, 853, 1375, 1861, 3105, 4673, 8785, 22056),
    (0, 1, 3, 8, 11, 20, 25, 46, 53, 97, 111, 201, 229, 415, 473,
     860, 987, 1809, 2120, 3971, 5089, 10232),
    (10000000, 6016847, 3907156, 2162574, 1435745, 925072, 671156, 437901,
     325671, 216970, 161548, 107062, 80022, 53045, 39482, 26277, 19314,
     12919, 9196, 6216, 3985, 2718, 1514),
    (3, 5, 7, 9, 11, 13, 15, 17, 19),
)


def verify(data):
    N, D, W, Q, C, V, pairs = data
    b = len(W)
    if not (len(Q) == len(V) == b == len(C)+1):
        raise AssertionError('coupled.py failed at check 35')
    if not (V[-1]>0 and W[0]>0 and Q[0]>0 and Q[-1]==W[-1]+1):
        raise AssertionError('coupled.py failed at check 36')
    if not (len(set(pairs)) == len(pairs)):
        raise AssertionError('coupled.py failed at check 37')
    if not (all(0<=j<b-2 and j+1 not in pairs for j in pairs)):
        raise AssertionError('coupled.py failed at check 38')
    for i in range(b-1):
        if not (W[i] < W[i+1] and V[i] > V[i+1]):
            raise AssertionError('coupled.py failed at check 40')
        if not (Q[i] < Q[i+1] and Q[i]-1 <= C[i] < W[i]):
            raise AssertionError('coupled.py failed at check 41')
        if not (i == 0 or C[i-1] < C[i]):
            raise AssertionError('coupled.py failed at check 42')
    # Build rows from the common initial levels, then integrate the entries.
    rows = []
    for j,w in enumerate(W):
        row = [0]
        for t in range(1, W[-1]+1):
            h = next(i for i in range(j+1) if i == j or C[i] >= t)
            row.append(V[h] if t<=w else 0)
        if not (all(x>=y>=0 for x,y in zip(row[1:],row[2:]))):
            raise AssertionError('coupled.py failed at check 50')
        if rows:
            if not (all(not x or x>=y for x,y in zip(rows[-1],row))):
                raise AssertionError('coupled.py failed at check 52')
            if not (sum(rows[-1]) <= sum(row)):
                raise AssertionError('coupled.py failed at check 53')
        rows.append(row)
    sums = [list(accumulate(row)) for row in rows]

    def reward(i,s,k):
        return sums[i][k]-sums[i][s-1] if k>=s else 0

    bench = [sum(max(reward(i,s,w) for i in range(b)) for s in range(1,w+1)) for w in W]
    if not (bench == [sum(t*x for t,x in enumerate(row)) for row in rows]):
        raise AssertionError('coupled.py failed at check 61')
    # Loss for x selections of types <= i at all subsequent deadlines.
    loss = [list(accumulate((reward(i+1,s,W[-1])-reward(i,s,W[-1])
                             for s in range(1,W[i]+1)), initial=0)) for i in range(b-1)]
    if not (all(all(x<=y for x,y in zip(a,a[1:])) for a in loss)):
        raise AssertionError('coupled.py failed at check 65')

    def penalty(i,k):
        # Loss at k from choosing types later than i starting in slot x+1.
        delta = [reward(i,s,k)-reward(i+1,s,k) for s in range(1,W[i]+1)]
        if not (min(delta)>=0):
            raise AssertionError('coupled.py failed at check 70')
        return list(reversed(list(accumulate(reversed(delta), initial=0))))

    prior = 0
    gaps = []
    checked = 0
    j = 0
    while j < b-1:
        w,q = W[j],Q[j]
        first = penalty(j,w)
        base = N*prior-(N-D)*bench[j]
        if j not in pairs:
            gaps.append(base+N*first[q-1])
            prior += loss[j][q]
            j += 1
            continue
        u,z = W[j+1],Q[j+1]
        extra, second = penalty(j+1,w), penalty(j+1,u)
        gaps.append(base+N*(first[q-1]+extra[z]))
        nextbase = N*prior-(N-D)*bench[j+1]
        gaps.append(nextbase+N*(loss[j][q]+second[z-1]))
        if not (loss[j+1][1] >= loss[j][1]):
            raise AssertionError('coupled.py failed at check 91')
        if not (first[0]-first[1] >= extra[0]-extra[1]):
            raise AssertionError('coupled.py failed at check 92')
        target = loss[j][q]+loss[j+1][z]
        # At fixed x the two constraints improve and the cost rises as y grows.
        # Test the cheapest feasible y directly. No slope bounds are used.
        lhs1 = [-N*f for f in extra]
        lhs2 = [-N*f for f in second]
        if not (lhs1 == sorted(lhs1) and lhs2 == sorted(lhs2)):
            raise AssertionError('coupled.py failed at check 98')
        for x in range(w+1):
            checked += u+1-x
            y = max(x, bisect_left(lhs1,base+N*first[x]),
                    bisect_left(lhs2,nextbase+N*loss[j][x]))
            if y <= u:
                if not (loss[j][x] + loss[j + 1][y] >= target):
                    raise AssertionError((j, x, y))
        if data is PAIR:
            for x in range(w+1):
                for y in range(x,u+1):
                    if base+N*(first[x]+extra[y])>0:
                        continue
                    if nextbase+N*(loss[j][x]+second[y])>0:
                        continue
                    if not (loss[j][x] + loss[j + 1][y] >= target):
                        raise AssertionError((j, x, y))
        prior += target
        j += 2
    gaps.append(N*prior-(N-D)*bench[-1])
    if not (min(gaps) > 0):
        raise AssertionError(gaps)
    print(f'n={sum(W)} excludes {N}/{D}. Count pairs covered: {checked}.')
    print('Margins:',gaps)
    return gaps


if __name__ == '__main__':
    verify(PAIR)
    verify(STRONG)
