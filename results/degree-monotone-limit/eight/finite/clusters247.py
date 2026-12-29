"""Local budget and path checks for degree-four nonpeaks. Run with python3 -B -O."""
from itertools import combinations, combinations_with_replacement, product

LIMIT = 2964
SINGLETON = 1412
PATH = 1784


def check(condition, data):
    if not condition:
        raise ArithmeticError(data)


def equal(actual, expected):
    check(actual == expected, (actual, expected))


def budget(b, ell, t):
    return 3081*b + 1233*(ell+t)


def local_bounds():
    short = []
    high = []
    low = []
    left = set()
    for b in range(1, 5):
        for ell in range(5-b):
            n = 4-b-ell
            if ell >= 2:
                short.append(budget(b, ell, 0)-431*n-2154*ell+2*(1129-431)+PATH)
            for t in range(1, n+1):
                amount = budget(b, ell, t)-3223*(n-t)-4248*ell-1188*t
                equal(amount, 6304*b+208*ell+3268*t-12892)
                if b > 1 or t >= 3:
                    high.append(amount)
                if b == t == 1:
                    equal(amount+1188, -2132+208*ell)
                if b == 1 and t == 2:
                    equal(amount, -52+208*ell)
                if ell != 0:
                    continue
                for m in range(t+1):
                    k = t-m
                    for a in range(k+1):
                        amount = budget(b, 0, t)-1307*(n-t)-2132*m-1188*(k-a)
                        equal(amount, 4388*b+1352*t-944*m-5228+1188*a)
                        if b >= 2:
                            low.append(amount)
                        elif k and amount <= LIMIT:
                            left.add((k, a))
    equal((min(short), min(high), min(low)), (3498, 2984, 3956))
    equal(left, {(1, 0), (1, 1), (2, 0)})
    equal(3081-3*431, 1788)
    equal(min(budget(b, ell, 1)-4248*ell-(3-b-ell)*1827
              for b in (2, 3) for ell in range(4-b)), 4380)
    equal(3*(2466-2*1129)+2*(1129-431)+PATH, 3804)
    equal(2*budget(1, 0, 3)+2*2466+2*1233-10*1827, 2688)
    check(2272+3223-609 > LIMIT and 2688+446 > LIMIT, "triangle costs")
    equal(-52+(3223-431)+PATH, 4524)
    groups = (1700, 1136, 2324)
    equal([(i, j) for i, j in combinations_with_replacement(range(3), 2)
           if groups[i]+groups[j] <= LIMIT], [(0, 1), (1, 1)])
    check(1700+408+1136 > LIMIT and 2*1136+1144 > LIMIT, "cluster bounds")


def pair_bounds():
    sides = []
    for ell in range(3):
        for four in range(3-ell):
            for positions in product(range(4), repeat=ell):
                number = sum(positions)
                supply = sum(x > 0 for x in positions)
                if not four and not supply:
                    continue
                cost = four*431 + (2-ell-four)*1827
                cost += sum(x*683 + (3-x)*1827 - 1233 for x in positions)
                sides.append((ell, four, number, supply, budget(1, ell, 1)-cost))
    equal(min(side[-1] for side in sides), -572)
    table = set()
    direct = []
    for u, v in combinations_with_replacement(sides, 2):
        # A unique supplier opposite a four-input fails cubic avoidance.
        if any(x[1] and not y[1] and y[3] == 1 for x, y in ((u, v), (v, u))):
            continue
        f = u[1]+v[1]
        if not f and u[3]+v[3] < 3:
            continue
        h = 4-u[0]-v[0]
        j = u[2]+v[2]
        amount = u[-1]+v[-1]
        equal(amount, 1188*h+1144*(j-3)+1396*f)
        if f:
            direct.append(amount+PATH)
        elif amount <= LIMIT:
            table.add((h, j, amount))
    equal(min(direct), 3224)
    equal(table, {(0, 3, 0), (0, 4, 1144), (0, 5, 2288),
                  (1, 3, 1188), (1, 4, 2332)})
    check(PATH+1188 > LIMIT and 1188+1827 > LIMIT, "pair exclusions")


def star_bounds():
    allowed = set()
    for t in (2, 3):
        for arms in combinations_with_replacement(range(3), t):
            L = sum(arms)
            amount = budget(1, 0, t) + sum(
                budget(1, ell, 1)-(2-ell)*3223-ell*4248 for ell in arms)
            equal(amount, 3081-899*t+208*L)
            if L < 3:
                continue
            if t == 2:
                check(amount+SINGLETON > LIMIT, ("two arms", arms))
                if amount+SINGLETON-431 <= LIMIT:
                    equal((arms, amount+SINGLETON-431), ((1, 2), 2888))
            else:
                allowed.add((arms, amount, (LIMIT-amount)//520))
    equal(allowed, {((0, 1, 2), 1008, 3), ((1, 1, 1), 1008, 3),
                    ((0, 2, 2), 1216, 3), ((1, 1, 2), 1216, 3),
                    ((1, 2, 2), 1424, 2), ((2, 2, 2), 1632, 2)})
    equal(LIMIT-384-(3223-1381)-2*208, 322)
    check(322 < min(349, 431) and 1008+3223-609 > LIMIT, "arm costs")
    equal(max(i+j for i in range(3, 7) for j in range(i, 7)
              if 768+208*(i+j) <= LIMIT), 10)
    check(min(3*1008, 2*1008+1040, 2*1008+1144, 1008+PATH+208,
              SINGLETON+1008+698, SINGLETON+2*1396) > LIMIT, "combined costs")


class High:
    """Equal-degree edges with implicit terminal fives on the nonpeaks."""

    def __init__(self, nonpeaks, edges):
        self.nonpeaks = set(nonpeaks)
        self.adj = {}
        for u, v in edges:
            self.adj.setdefault(u, set()).add(v)
            self.adj.setdefault(v, set()).add(u)
        self.peaks = set(self.adj)-self.nonpeaks

    def walks(self, path):
        yield path
        for v in self.adj[path[-1]]-set(path):
            yield from self.walks(path+(v,))

    def suffix(self, v):
        return max(len(p)+(p[-1] in self.nonpeaks) for p in self.walks((v,)))

    def prefix(self, v, inputs, avoid=None, need=()):
        # The high path is enumerated backwards from its prescribed endpoint.
        return max((len(p)+inputs.get(p[-1], 0) for p in self.walks((v,))
                    if avoid not in p and set(need).issubset(p)), default=0)

    def check_pattern(self, inputs, center=None):
        for v in self.adj:
            check(inputs.get(v, 0)+self.suffix(v) <= 7, ("extension", v))
            order = 7 if v in self.peaks else (5 if v == center else 6)
            equal(self.prefix(v, inputs), order)
        for u, v in combinations(self.peaks, 2):
            if v not in self.adj[u]:
                equal(max(self.prefix(u, inputs, v), self.prefix(v, inputs, u)), 7)


def paths():
    # A seven-path to u in the four-cycle would need a three-input at v.
    for left, right in product(range(2), repeat=2):
        edges = [('u', 'w'), ('w', 'p'), ('p', 'v'), ('v', 'u')]
        if left:
            edges.append(('w', 'a'))
        if right:
            edges.append(('p', 'b'))
        graph = High(('w', 'p'), edges)
        caps = {v: 7-graph.suffix(v) for v in graph.adj}
        caps['v'] = 2
        equal(graph.suffix('w'), 5)
        check(graph.prefix('u', caps, need=('w', 'v')) <= 6, ("cycle", left, right))
    triangle = [('u', 'w'), ('v', 'w'), ('u', 'v')]
    graph = High(('w',), triangle+[('w', 'h')])
    caps = {'u': 3, 'v': 3, 'h': 3}
    for a, b in (('u', 'h'), ('h', 'u')):
        check(graph.prefix(a, caps, b) <= 6, ("triangle", a))
    # In the triangle with an arm, both triangle peaks are needed
    # on every six-path to the arm. Hence no cubic can enter it directly.
    for ell in range(3):
        edges = triangle+[('w', 'a')]+[('a', j) for j in range(ell)]
        graph = High(('w', 'a'), edges)
        caps = {v: 7-graph.suffix(v) for v in graph.peaks}
        caps['a'] = 3 if ell < 2 else 0
        equal(graph.prefix('w', caps, 'a'), 5)
        equal(graph.prefix('a', caps), 6)
        for v in ('u', 'v'):
            equal(graph.prefix('a', caps, v), 5)
        if ell == 2:
            graph.check_pattern(caps, 'w')
            equal((graph.suffix('w'), graph.suffix('a')), (3, 4))
            equal({graph.suffix(v) for v in graph.peaks}, {5})
            for u, v in product(graph.peaks, repeat=2):
                if u != v:
                    check(graph.prefix(u, caps, v) >= 6, ('cubic avoidance', u, v))
    # Abstract admissibility of the remaining high patterns does not certify
    # a saturated graph, which would require the actual lower incidences.
    count = 0
    for arms in combinations_with_replacement(range(3), 3):
        if sum(arms) < 3:
            continue
        edges = [('c', i) for i in range(3)]
        caps = {}
        for i, ell in enumerate(arms):
            caps[i] = 2 if ell < 2 else 0
            for j in range(ell):
                edges.append((i, (i, j)))
                caps[i, j] = 2
        graph = High(('c', 0, 1, 2), edges)
        graph.check_pattern(caps, 'c')
        count += 1
    for ell, sources in ((1, 3), (2, 3), (2, 4)):
        edges = [('w', 'p'), ('w', 0), ('p', 1), ('p', 2)]
        caps = {0: 3, 1: 3, 2: 3}
        if ell == 2:
            edges.append(('w', 3))
            caps[3] = 3 if sources == 4 else 2
        else:
            caps['w'] = 2
        High(('w', 'p'), edges).check_pattern(caps)
        count += 1
    equal(count, 9)


def source_patterns():
    """Test peak avoidance independently of budget algebra on all small shapes."""
    def admissible(g, caps, arms, direct=()):
        if any(g.prefix(v, caps) != 6 for v in arms):
            return False
        if any(g.prefix(v, caps) != 7 for v in g.peaks):
            return False
        for u, v in combinations(g.peaks, 2):
            if max(g.prefix(u, caps, v), g.prefix(v, caps, u)) != 7:
                return False
        return all(g.prefix(d, caps, v) >= 6 for d in direct for v in g.peaks)

    # Each end peak is recorded by its maximum input, independently
    # of how many positions give that input. A direct four-input on
    # either side imposes the cubic avoidance condition for that side.
    pair_tests = star_tests = 0
    for left, right in product(range(3), repeat=2):
        edges = [(0, 1)]
        for i, n in enumerate((left, right)):
            edges += [(i, (i, j)) for j in range(n)]
        g = High((0, 1), edges)
        for x, y in product(range(left+1), range(right+1)):
            for d, e in product(range(1+(left < 2)), range(1+(right < 2))):
                caps = {(i, j): 2+(j < m) for i, n, m in
                        ((0, left, x), (1, right, y)) for j in range(n)}
                caps[0] = 4 if d else 3 if left < 2 else 0
                caps[1] = 4 if e else 3 if right < 2 else 0
                direct = [i for i in (0, 1) if caps[i] == 4]
                ok = admissible(g, caps, (0, 1), direct)
                if not d and not e:
                    equal(ok, x+y >= 3)
                if d+e == 1 and ok:
                    check((y if d else x) == 2, ("opposite suppliers", caps))
                pair_tests += 1

    for t in (2, 3):
        for counts in product(range(3), repeat=t):
            edges = [('c', i) for i in range(t)]
            for i, n in enumerate(counts):
                edges += [(i, (i, j)) for j in range(n)]
            g = High(['c']+list(range(t)), edges)
            for sources in product(*(range(n+1) for n in counts)):
                caps = {'c': 2 if t == 2 else 0}
                for i, n in enumerate(counts):
                    caps[i] = 2 if n < 2 else 0
                    for j in range(n):
                        caps[i, j] = 1+(j < sources[i])
                ok = admissible(g, caps, range(t), [i for i, n in enumerate(counts) if n < 2])
                equal(ok, sum(sources) >= 3)
                star_tests += 1
    equal((pair_tests, star_tests), (81, 252))


if __name__ == "__main__":
    for test in (local_bounds, pair_bounds, star_bounds, paths, source_patterns):
        test()
        print(test.__name__, "OK")
