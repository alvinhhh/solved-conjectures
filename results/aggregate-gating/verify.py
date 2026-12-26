"""Small exact checks for the aggregate-gating proof. Run with python3 -B check.py."""
from fractions import Fraction as Q

def solve(policy):
    # Solve (I - Gamma P)v = r by exact elimination.
    n = len(policy)
    mat = [[Q(i == k) - d * (j == k) for k in range(n)] + [r]
           for i, (j, r, d) in enumerate(policy)]
    for k in range(n):
        row = [x / mat[k][k] for x in mat[k]]
        for i in range(n):
            if i != k:
                mat[i] = [x - mat[i][k]*y for x, y in zip(mat[i], row)]
        mat[k] = row
    return tuple(row[-1] for row in mat)

def cycles(p, policy):
    result = set()
    for i in range(len(p)):
        path = []
        while i not in path:
            path.append(i)
            i = policy[i][0]
        result.add(frozenset((s, p[s]) for s in path[path.index(i):]))
    return result

def run(actions, switches, expected_cuts):
    n = len(actions)
    states = range(n)
    T = len(switches)
    p = [0]*n
    values, gains, delta, cyc, new, masses = [], [], [], [], [], []
    def edge(a):
        return actions[a[0]][a[1]]
    for t in range(T+1):
        policy = [actions[i][p[i]] for i in states]
        v = solve(policy)
        values.append(v)
        g = {(i, k): r + d*v[j] - v[i] for i in states
             for k, (j, r, d) in enumerate(actions[i])}
        gains.append(g)
        delta.append(max(g.values()))
        cyc.append(cycles(p, policy))
        if t:
            if not (all(x >= y for x, y in zip(v, values[t-1]))):
                raise AssertionError('check.py failed at check 45')
            if not (sum(v) - sum(values[t-1]) >= delta[t-1]):
                raise AssertionError('check.py failed at check 46')
            new.append(cyc[t] - cyc[t-1])
            masses.append(sorted(sum(gains[t-1][a] for a in c) for c in new[-1]))
            if not (not new[-1] or sum(masses[-1]) >= delta[t-1]):
                raise AssertionError('check.py failed at check 49')
        if t < T:
            chosen = [g[a] for a in switches[t].items()]
            if not (min(chosen) > 0 and max(chosen) == delta[t]):
                raise AssertionError('check.py failed at check 52')
            for i, k in switches[t].items():
                p[i] = k
        else:
            if not (delta[t] == 0):
                raise AssertionError('check.py failed at check 56')
    last = {a:t for t in range(T+1) for c in cyc[t] for a in c}
    cuts = sorted({0, T, *last.values()})
    if not (cuts == expected_cuts):
        raise AssertionError('check.py failed at check 59')
    for t in range(T+1):
        for u in range(T+1):
            for c in cyc[u]:
                lhs = sum(gains[t][a] for a in c)
                if not (lhs == sum((1-d)*(values[u][j]-values[t][j])
                                  for j, _, d in map(edge, c))):
                    raise AssertionError('check.py failed at check 64')
                if u >= t:
                    if not (0 <= lhs <= n*delta[t]):
                        raise AssertionError('check.py failed at check 67')
                    if not (min(gains[t][a] for a in c) >= -(n-1)*delta[t]):
                        raise AssertionError('check.py failed at check 68')
    weights = []
    for t, cs in enumerate(new):
        w = [Q(0)]*n
        for c in cs:
            for j, _, d in map(edge, c):
                if not (not w[j]):
                    raise AssertionError('check.py failed at check 74')
                w[j] = 1-d
        weights.append(w)
        if not (sum(w[i]*(values[t+1][i]-values[t][i]) for i in states) == sum(masses[t])):
            raise AssertionError('check.py failed at check 77')
    positive = 0
    for p, q in zip(cuts, cuts[1:]):
        block = range(p, q)
        if not (all(last[a] >= q for t in block for c in new[t] for a in c)):
            raise AssertionError('check.py failed at check 81')
        for s in states:
            D = max(weights[t][s] for t in block)
            if not D:
                continue
            R = {t:D*(values[q][s]-values[t][s]) for t in range(p, q+1)}
            b = {t:weights[t][s]/D for t in block}
            H = Q(0)
            for t in block:
                r, r1, d = R[t], R[t+1], delta[t]
                if not (0 <= r1 <= r <= n*d):
                    raise AssertionError('check.py failed at check 91')
                for f in range(p, t):
                    cross = b[f]*(R[f+1]-r)
                    if not (0 <= cross <= n*(n-1)*d):
                        raise AssertionError('check.py failed at check 94')
                    positive += cross > 0
                H1 = max(H, b[t]*r1)
                if not (H <= n*n*d):
                    raise AssertionError('check.py failed at check 97')
                z, y = clip(H, r), clip(r, H)
                Z, Y = clip(H1, r1), clip(r1, H1)
                if not (z <= Z and y >= Y and b[t] <= Z):
                    raise AssertionError('check.py failed at check 100')
                if not (Z*(r-r1) == r*(Z-z)+H*y-H1*Y):
                    raise AssertionError('check.py failed at check 101')
                if not (b[t]*(r-r1)/(n*d) <= Z-z+(y-Y)/max(y,Q(1,n))):
                    raise AssertionError('check.py failed at check 102')
                # Rational upper bound for the logarithmic remainder.
                v, V = max(Q(1),n*y), max(Q(1),n*Y)
                if not ((n*Y/V)*(1-V/v) + V/v - 1 <= 0):
                    raise AssertionError('check.py failed at check 105')
                H = H1
    print('cuts', cuts, 'positive cross terms', positive, 'masses', masses)
    return values, masses, positive

def clip(x, y):
    return min(Q(1), x/y) if y else Q(1)

def row(*triples):
    return [(j, Q(r), Q(d)) for j, r, d in triples]

if not (clip(0,0) == clip(1,0) == 1 and clip(0,1) == 0):
    raise AssertionError('check.py failed at check 116')
five = [row((i,0,'1/2')) for i in range(5)]
five[3] = row((2,0,'3/4'))
five[0] += row((1,1,'1/2'))
five[2] += row((3,'3/5','1/3'))
five[4] += row((4,'2/5','9/10'))
values, masses, _ = run(five, [{0:1,2:1,4:1}], [0,1])
if not (values[1] == (1,0,Q(4,5),Q(3,5),4)):
    raise AssertionError('check.py failed at check 123')
if not (masses[0] == [Q(2,5),Q(3,5)] and max(masses[0]) < 1 == sum(masses[0])):
    raise AssertionError('check.py failed at check 124')

six = [row((0,0,'1/2'), (1,10,'4/5'), (2,'63/5','1/5')),
       row((1,0,'1/2'), (0,1,'1/10'), (3,'-39/10','4/5')),
       row((1,0,'1/2')), row((0,0,'3/4')),
       row((4,0,'1/2'), (4,20,0)), row((2,0,0), (0,'-49/5','9/10'))]
_, masses, positive = run(six, [{0:1,1:1,4:1},{0:2},{5:1},{1:2},{0:1}], [0,3,4,5])
if not (positive and masses[2] == []):
    raise AssertionError('check.py failed at check 131')
run([row((0,0,0),(0,2,0),(0,1,'9/10'))], [{0:1},{0:2}], [0,1,2])
run([row((0,0,0))], [], [0])

# The full update diverts the maximizing switch. Only a small loop survives.
two = [row((0,0,0),(1,1,'1/2')), row((0,0,'1/2'),(1,'1/4','1/3'))]
if not (solve([a[0] for a in two]) == (0,0)):
    raise AssertionError('check.py failed at check 137')
if not (cycles([1,1], [a[1] for a in two]) == {frozenset({(1,1)})}):
    raise AssertionError('check.py failed at check 138')
if not (two[1][1][1] == Q(1,4) < two[0][1][1] == 1):
    raise AssertionError('check.py failed at check 139')
v, mass, _ = run(two, [{0:1}], [0,1])
if not (mass == [[1]] and v[-1] == (Q(4,3),Q(2,3))):
    raise AssertionError('check.py failed at check 141')
# An accepted full update with no new cycle can delete an old cycle.
v, mass, _ = run([row((0,0,'1/2'), (1,1,'1/3')), row((1,0,0))], [{0:1}], [0,1])
if not (mass == [[]] and v[-1] == (1,0)):
    raise AssertionError('check.py failed at check 144')
