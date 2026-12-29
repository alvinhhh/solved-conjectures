"""Verify the stated finite constructions and exact residue arithmetic.

Usage: python3 -B check.py
No external modules, files, graph generation search or random choices are used.
"""
from itertools import combinations, product

# Excess: row triples, high edges, cycles, pairing permutation (default = successor).
# A dot on a cycle denotes a low vertex. Other characters name the hub.
BLOCKS = {
     0: ('ABC ABC BAC BAC', '', '', '1032'),
     6: ('ACB ADB CAD CBD', '', '.AB.CD', '1032'),
     7: ('AUB AWB BUC BWC CUA CWA', 'UW', '', '103254'),
     9: ('ACB ADB CED CFD EAF EBF', '', '.AB.CD.EF', '103254'),
    12: ('ABC BCD CDE DEA EAB', '', 'BCDE.A.', ''),
    13: ('ABC BCA CAB', '', '', ''),  # also one vertex incident to A,B,C
    14: ('AUB AUB AWB', 'UW', '', ''),  # also the path below
    15: ('ABC BCD CDE DEF EFG FGA GAB', '', '.ABC.DE.FG', ''),
    16: ('AUB AUC BWC BWA', 'UW', '.AB.CC.UW', ''),
    17: ('AWB AWB AWB CUD CUD DXE DXE EYC EYC', 'UW XY', 'AX.YB.U.', '120436587'),
    18: ('ABC BCD CDE DEF EAB', '', 'FFBA.C. .DA.EF', ''),
    19: ('AUB AWB AWB', 'UW', 'AWUB.U.', ''),
    20: ('AUB AUB AUC BWC BWC', 'UW', '', ''),  # also one vertex incident to A,C,W
    21: ('ABC BCA CAB', 'HI IJ JH', '.BI.HA.JC.I.J.H', ''),
    22: ('AUC AUD BUC BWD CWA', 'UW', '.ABB.CD.DW', ''),
    24: ('ACB CAD', '', '.AABB.B CCDD.D.', ''),
    25: ('ABC BCD CDE DEA', '', 'EEDB.A.', '1032'),  # also one vertex incident to A,B,C
    27: ('ABC BCD CDA DAB', 'HI IJ JH', '.BI.HA.I.DJ.JC.H', ''),
    28: ('ACB CAD', '', '', ''),  # also the path below
    31: ('AUB AUB AWB AWB', 'HI IJ JH UW', '.WI.JJ.HU.I.H', ''),
    33: ('ACB CAD', '', '.AABB.CCDD.BD', ''),
    34: ('ABC BCA CAB', 'HI IJ JH', 'H.BI.', ''),  # also the path below
    38: ('ABC BCD CDA DAB', '', '', ''),  # also the two paths below
    40: ('AUB AWB', 'HI IJ JH UW', 'AUWB.B. .UI.HA.JW.I.J.H', ''),
}

# A sum of block excesses for each r. Fill out the remaining order with excess 0.
FILL = [(), (24,), (25,), (13, 13), (27,), (28,), (6,), (7,), (31,),
        (9,), (33,), (34,), (12,), (13,), (14,), (15,), (16,), (17,),
        (18,), (19,), (20,), (21,), (22,)]
UP = {1, 2, 3, 4, 5, 8, 10, 11}


def make(excess):
    graph = {}
    labels = {}

    def vertex(name, label):
        if not (name not in graph):
            raise AssertionError('check.py failed at check 49')
        graph[name] = set()
        labels[name] = label
        return name

    def path(*vs):
        for a, b in zip(vs, vs[1:]):
            if not (a != b and b not in graph[a]):
                raise AssertionError((a, b))
            graph[a].add(b)
            graph[b].add(a)

    triples, high_edges, cycles, permutation = BLOCKS[excess]
    for h in sorted(set(triples + high_edges + cycles)):
        if h.isupper():
            vertex(h, 4)
    if excess == 38:
        vertex('E', 4)
    words = triples.split()
    q = len(words)
    pi = list(map(int, permutation)) if permutation else list(range(1, q)) + [0]
    if not (sorted(pi) == list(range(q))):
        raise AssertionError('check.py failed at check 69')
    for i, word in enumerate(words):
        if not (len(word) == 3):
            raise AssertionError('check.py failed at check 71')
        row = [vertex(ch + str(i), 2 if ch in 'xy' else 3) for ch in 'xabcy']
        path(*row)
        for v, h in zip(row[1:-1], word):
            path(v, h)
    for i, j in enumerate(pi):
        path('x'+str(i), 'y'+str(j))
    for edge in high_edges.split():
        if not (len(edge) == 2):
            raise AssertionError('check.py failed at check 79')
        path(*edge)
    for j, word in enumerate(cycles.split()):
        cycle = [vertex((j, i), 2 if h == '.' else 3) for i, h in enumerate(word)]
        path(*cycle, cycle[0])
        for v, h in zip(cycle, word):
            if h != '.':
                path(v, h)
    if excess in (13, 20, 25):
        vertex('s', 3)
        for h in ('ACW' if excess == 20 else 'ABC'):
            path('s', h)
    if excess in (14, 28, 34):
        left, word, right = {
            14: ('U', '.WAB.', 'W'),
            28: ('B', '.AABB.CCDD.', 'D'),
            34: ('I', '.HA.JC', 'J'),
        }[excess]
        aux = [vertex(('p', i), 2 if h == '.' else 3) for i, h in enumerate(word)]
        path(left, *aux, right)
        for v, h in zip(aux, word):
            if h != '.':
                path(v, h)
    if excess == 38:
        for v in 'defg':
            vertex(v, 3)
            path(v, 'E')
        path('A', 'd', 'e', 'B')
        path('C', 'f', 'g', 'D')
    if not ({v: len(a) for v, a in graph.items()} == labels):
        raise AssertionError('check.py failed at check 108')
    return graph


def verify(excess):
    graph = make(excess)
    names = sorted(graph, key=lambda v: -len(graph[v]))
    n = len(names)
    index = {v: i for i, v in enumerate(names)}
    adj = [[index[w] for w in graph[v]] for v in names]
    degree = list(map(len, adj))
    m = sum(degree)//2
    if not (23*m-32*n == excess):
        raise AssertionError('check.py failed at check 120')
    reached = {0}
    stack = [0]
    while stack:
        for v in adj[stack.pop()]:
            if v not in reached:
                reached.add(v)
                stack.append(v)
    if not (len(reached) == n):
        raise AssertionError('check.py failed at check 128')

    def ends_at(v, length, used):
        if length == 1:
            return True
        for u in adj[v]:
            if degree[u] <= degree[v] and not (used >> u) & 1:
                if ends_at(u, length-1, used | (1 << u)):
                    return True
        return False

    def forbidden():
        return any(ends_at(v, 7, 1 << v) for v in range(n))

    if not (not forbidden()):
        raise AssertionError(excess)
    unready = []
    for v in range(n):
        degree[v] += 1
        if not ends_at(v, 6, 1 << v) and not forbidden():
            unready.append(names[v])
        degree[v] -= 1
    if not (unready == (['E'] if excess == 38 else [])):
        raise AssertionError((excess, unready))
    count = 0
    for u, v in combinations(range(n), 2):
        if u in adj[v]:
            continue
        adj[u].append(v)
        adj[v].append(u)
        degree[u] += 1
        degree[v] += 1
        if not (forbidden()):
            raise AssertionError((excess, names[u], names[v]))
        adj[u].pop()
        adj[v].pop()
        degree[u] -= 1
        degree[v] -= 1
        count += 1
    if not (count == n*(n-1)//2-m):
        raise AssertionError('check.py failed at check 164')
    print(f'{excess:2}   {n:2}   {m:2}   {count:4}')
    return n, m, count


def residues(data):
    if not (len(FILL) == 23):
        raise AssertionError('check.py failed at check 170')
    if not (data[0][:2] == (23, 32)):
        raise AssertionError('check.py failed at check 171')
    if not (data[38][:2] == (29, 42)):
        raise AssertionError('check.py failed at check 172')
    if not (data[40][:2] == (39, 56)):
        raise AssertionError('check.py failed at check 173')
    print('r  first n   total m   filler order (orders 29 and 39 excepted)')
    for r, blocks in enumerate(FILL):
        n = 23 + (5*r-23) % 23
        if n in (29, 39):
            n += 23
        if not ((-32*n) % 23 == r):
            raise AssertionError('check.py failed at check 179')
        order = sum(data[g][0] for g in blocks)
        size = sum(data[g][1] for g in blocks)
        if not (order <= n and (n-order) % 23 == 0):
            raise AssertionError('check.py failed at check 182')
        if not (sum(blocks) == r + 23*(r in UP)):
            raise AssertionError('check.py failed at check 183')
        edges = size + 32*((n-order)//23)
        if not (edges == (32*n+22)//23 + (r in UP)):
            raise AssertionError('check.py failed at check 185')
        print(f'{r:2}   {n:2}        {edges:2}           {order:2}')


def readiness_bounds():
    """Check the arithmetic in REDUCTION.md after its structural restrictions.

    c2 = 2*C, k2 = 2*K, n2 = upper bound on 2*N, order4 = bound on 4*n.
    """
    for D, threshold in [(1, 23), (2, 27)]:
        largest = 0
        for P, leaf, b in [(1, 0, 0), (1, 0, 1), (1, 0, 2),
                           (1, 1, 0), (2, 0, 0), (3, 0, 0)]:
            f0 = 2 if P == 3 else 0
            if not (9*P-2*f0-(P == 3) < threshold):
                raise AssertionError('check.py failed at check 199')  # A = 0
            for q in range(3):
                limit = 2*D+6*P+b+6*leaf-3*f0-6*q
                for A in range(1, limit//2+1):
                    for c2 in range(2*(P == 3), (limit-2*A)//2+1):
                        left = limit-2*A-2*c2
                        for fplus in range(left//3+1):
                            f = f0+fplus
                            for L in range(b, b+left-3*fplus+1):
                                k2 = 2*c2+L-b+3*fplus
                                if not (2*A+k2 <= limit):
                                    raise AssertionError('check.py failed at check 209')
                                # Y enters with a positive coefficient. Use its
                                # largest allowed value when q is zero or one.
                                if q == 2:
                                    if not (k2 <= 2 and f == 0 and not b):
                                        raise AssertionError('check.py failed at check 213')
                                    if c2:  # no such isolated half contribution
                                        continue
                                    n2 = 12
                                else:
                                    Y = 4 if q == 1 and c2 >= 2 else 0
                                    n2 = 3*c2+2*Y+L-b
                                    if q == 0 and P >= 2 and c2 < 2:
                                        n2 = min(n2, 2)
                                    if q == 0 and leaf and A <= 5:
                                        n2 = 3*c2-L
                                order4 = 5*n2+4*q+4*L+2*b+2*f-2*A-4*P+6*leaf-2*c2
                                if not (order4 < 4*threshold):
                                    raise AssertionError('check.py failed at check 225')
                                largest = max(largest, order4)
        print(f'T <= {D}: lack of readiness forces order <= {largest}/4')


def transfer_bounds():
    """Degree-four nonpeak budgets before and after bounding degrees above four."""
    for r in range(1, 5):
        for k in range(1, r+1):
            for t in range(r-k+1):
                budget = 7*r+10*k
                cost = 11*t+12*(4-r)
                if r == 1:
                    cost = 15
                elif t == r-1:
                    cost = 11*t
                if not (budget >= cost):
                    raise AssertionError('check.py failed at check 241')
                if k == r:
                    cost = 0
                elif t == r-1 == 3:
                    cost -= 6
                elif (r, k, t) == (2, 1, 0):
                    cost = 12+5  # unless both lower neighbors belong to Z
                if not (budget-cost >= 7*k):
                    raise AssertionError('check.py failed at check 248')
                if r >= 2 and t == 0:
                    # A vertex covering adjacent deficits has no neighbors in Z.
                    if not (budget-5*(4-r) >= 7*r):
                        raise AssertionError('check.py failed at check 251')
    print('Degree-four transfer inequalities passed')


def integer_checks():
    cases = []
    bounds = (3, 3, 2, 5, 2, 6)
    for g in sorted(UP | {15, 17}):
        for J, a, t, y, i, m in product(*(range(n) for n in bounds)):
            ell = 2*g - 14*J - 12*a - 19*t - 7*y - 26*i - 6*m
            if y <= m and 0 <= ell <= 2*(a//2 if J == 0 else a):
                cases.append((g, J, a, t, y, i, m, ell))
    if not (cases == [
        (3, 0, 0, 0, 0, 0, 1, 0),
        (10, 1, 0, 0, 0, 0, 1, 0),
        (15, 0, 0, 0, 0, 0, 5, 0),
        (15, 0, 1, 0, 0, 0, 3, 0),
        (15, 0, 2, 0, 0, 0, 1, 0),
        (17, 1, 1, 0, 0, 0, 1, 2),
        (17, 2, 0, 0, 0, 0, 1, 0),
    ]):
        raise AssertionError('check.py failed at check 263')
    print('Integer cases (g, J, a, t, y, i, m, ell):', cases)


if __name__ == '__main__':
    print('g     n    e   insertions')
    data = {g: verify(g) for g in BLOCKS}
    print(f'{len(data)} connected, free blocks, {sum(n for n,m,c in data.values())} readiness tests, '
          f'{sum(c for n,m,c in data.values())} insertions passed')
    residues(data)
    readiness_bounds()
    transfer_bounds()
    integer_checks()
