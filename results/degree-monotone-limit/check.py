"""Independent simple-path checks of small assemblies in PROOF.md.

Only the graph definitions are specific to the constructions. Saturation testing
uses one path certificate per vertex, then tests every possible interfering
insertion by a fresh search on the graph with that edge actually inserted.
"""
from itertools import combinations
from collections import Counter
from math import lcm


class Graph:
    def __init__(self, q):
        self.q = q
        self.adj = []
        self.kind = []
        self.supported = []

    def new(self, kind):
        self.adj.append(set())
        self.kind.append(kind)
        return len(self.adj) - 1

    def edge(self, x, y):
        if not (x != y and y not in self.adj[x]):
            raise AssertionError('check.py failed at check 25')
        self.adj[x].add(y)
        self.adj[y].add(x)

    def chain(self, size, kind, cycle=False, support=False):
        a = [self.new(kind) for _ in range(size)]
        for x, y in zip(a, a[1:]):
            self.edge(x, y)
        if cycle:
            self.edge(a[-1], a[0])
        if support:
            self.supported.extend(a)
        return a

    def clique(self, size, kind):
        a = [self.new(kind) for _ in range(size)]
        for x, y in combinations(a, 2):
            self.edge(x, y)
        return a

    def tops(self, d):
        rows = [self.chain(self.q - 1, "cycle", cycle=True) for _ in range(2)]
        slots = []
        for x, y in zip(*rows):
            z = self.new("common")
            self.edge(x, z)
            self.edge(y, z)
            slots += [z] * (d - 1)
            for a in (x, y):
                for _ in range(d - 3):
                    w = self.new("private")
                    self.edge(a, w)
                    slots += [w] * d
        return slots

    def fill_supports(self):
        need = []
        for x in self.supported:
            if not (len(self.adj[x]) in (1, 2)):
                raise AssertionError('check.py failed at check 63')
            need += [x] * (3 - len(self.adj[x]))
        # Pad the number of free cubic slots with disjoint supported cubic
        # edges or length-three paths. Each adds four or five slots.
        mod = 2 * (self.q - 1)
        a, b = min(((a, b) for a in range(mod) for b in range(mod)
                    if (len(need) + 4*a + 5*b) % mod == 0),
                   key=lambda p: 2*p[0] + 3*p[1])
        for t in [2]*a + [3]*b:
            p = self.chain(t, "padding")
            for v in p:
                need += [v] * (3 - len(self.adj[v]))
        slots = []
        for _ in range(len(need) // mod):
            slots += self.tops(3)
        # Each top occurs once in each half of this ordering.
        for x, y in zip(need, slots[::2] + slots[1::2], strict=True):
            self.edge(x, y)
        if not (all(len(self.adj[x]) == 3 for x in self.supported)):
            raise AssertionError('check.py failed at check 81')

    def feeder(self, p, v):
        a = self.chain(p, "feeder", support=True)
        self.edge(a[-1], v)

    def cap(self, s, m):
        if s == 1:
            v = self.new("terminal")
            self.feeder(self.q - 1, v)
            return [v]*(m-1)
        r = s-1
        cl = self.clique(r, "upper clique")
        for v in cl:
            self.feeder(self.q-r, v)
        slots = []
        for _ in range(m-r+1):
            a = self.new("entry")
            for v in cl:
                self.edge(a, v)
            slots += [a]*(m-r)
        return slots

    def five_rows(self):
        t = self.q - 3
        hubs = [self.new("hub") for _ in range(t)]
        slots = []
        for _ in range(5):
            row = self.chain(t, "row", cycle=True)
            for v, h in zip(row, hubs):
                u = self.new("u")
                self.edge(v, h)
                self.edge(v, u)
                slots += [u, u]
        return slots

    def check(self, name):
        n = len(self.adj)
        q = self.q
        deg = list(map(len, self.adj))
        if not (min(deg) >= 2):
            raise AssertionError('check.py failed at check 121')
        visits = Counter()

        def search(length, end=None, sources=None):
            def dfs(x):
                if len(path) == length:
                    return tuple(path) if end is None or x == end else None
                for y in self.adj[x]:
                    if deg[y] < deg[x] or y in path:
                        continue
                    if end is not None and (deg[y] > deg[end] or
                                           (y == end and len(path) < length-1)):
                        continue
                    path.append(y)
                    ans = dfs(y)
                    if ans:
                        return ans
                    path.pop()
                return None
            for start in (range(n) if sources is None else sources):
                if end is not None and (start == end or deg[start] > deg[end]):
                    continue
                path = [start]
                ans = dfs(start)
                if ans:
                    return ans
            return None

        def starts(*vertices):
            # A newly valid path contains a touched vertex. Search backwards
            # to list all its possible initial vertices under the new labels.
            seen = set(vertices)
            todo = list(vertices)
            for x in todo:
                for y in self.adj[x]:
                    if deg[y] <= deg[x] and y not in seen:
                        seen.add(y)
                        todo.append(y)
            return sorted(seen, key=lambda i: deg[i])

        bad = search(q+1)
        if not (bad is None):
            raise AssertionError((name, 'forbidden', bad, [self.kind[i] for i in bad]))
        cert = []
        for x in range(n):
            deg[x] += 1
            src = starts(x)
            p = search(q+1, sources=src) or search(q, end=x, sources=src)
            if not (p):
                raise AssertionError((name, 'unready', x, self.kind[x]))
            cert.append(p)
            deg[x] -= 1
        # If a smaller endpoint's single-label witness omits the other,
        # that exact path still works, with the new edge appended if needed.
        # Every other unordered nonedge is tested using direct DFS.
        for x, p in enumerate(cert):
            for y in p:
                if x == y or y in self.adj[x] or deg[x] > deg[y]:
                    continue
                if deg[x] == deg[y] and (x > y or x not in cert[y]):
                    continue
                self.edge(x, y)
                deg[x] += 1
                deg[y] += 1
                visits["dfs"] += 1
                witness = search(q+1, sources=starts(x, y))
                if not (witness):
                    raise AssertionError((name, 'nonedge', x, y, self.kind[x], self.kind[y]))
                deg[x] -= 1
                deg[y] -= 1
                self.adj[x].remove(y)
                self.adj[y].remove(x)
        e = sum(deg)//2
        print(f"{name} k={q+1} n={n} e={e} nonedges={n*(n-1)//2-e} "
              f"interfering={visits['dfs']}", flush=True)


def lower_inputs(g):
    for _ in range(2):
        path = g.chain(g.q-2, "one-input path", support=True)
        for y in (path[0], path[-1]):
            b, v = g.new("b"), g.new("retained cubic")
            g.edge(b, v)
            g.edge(b, y)
            g.supported.append(v)
    # Three paths joined cyclically by pairs. Two paths play the role of
    # retained cubic components and one plays the new connecting path.
    paths = [g.chain(g.q-3, "two-input path", support=True) for _ in range(3)]
    for i in range(3):
        b, f = g.new("paired"), g.new("paired")
        g.edge(paths[i][-1], b)
        g.edge(b, f)
        g.edge(f, paths[(i+1) % 3][0])


def two_inputs_and_caps(g):
    # Alternate between a cubic neighbor and a high entrance of capacity q-1.
    # Extra high entrance slots can start at supported cubic sources.
    slots = g.five_rows()
    long = g.cap(g.q-1, g.q+7)
    for i, u in enumerate(slots):
        x = g.new("old two")
        g.edge(x, u)
        if i % 2 == 0:
            a = g.new("old three")
            g.supported.append(a)
        else:
            a = long.pop()
        g.edge(x, a)
    for s in range(1, g.q):
        end = long if s == g.q-1 else g.cap(s, g.q+7 + (s % 2))
        for v in end:
            a = g.new("source")
            g.edge(a, v)
            g.supported.append(a)


def clique_inputs(q, d, tied):
    # Each retained clique originally had one or two universal maxima.
    # A top replaces one exit, the tied case replaces the other by a cap.
    g = Graph(q)
    size = d - int(tied)
    if not (d == q-1):
        raise AssertionError('check.py failed at check 240')
    m = q+7
    b = (q-1)*((d-1)+2*d*(d-3))
    c = m*(m-1) if tied else 1
    n = lcm(size, b, c)
    # Keep the example small by attaching leftover cap slots to sources.
    if n > 1000:
        n = lcm(size, b)
    slots = []
    for _ in range(n//b):
        slots.extend(g.tops(d))
    high = []
    for _ in range(n//size):
        cl = g.clique(size, "old clique")
        for x in cl:
            g.edge(x, slots.pop())
            if tied:
                if not high:
                    high = g.cap(2, m)
                g.edge(x, high.pop())
    for v in high:
        a = g.new("source")
        g.edge(a, v)
        g.supported.append(a)
    g.fill_supports()
    g.check("two maxima" if tied else "one maximum")


def gluing_obstruction(q):
    def block(g, shared=None):
        hubs = [g.new("hub") if i or shared is None else shared
                for i in range(q-1)]
        for _ in range(4):
            row = g.chain(q-1, "cycle", cycle=True)
            for v, z in zip(row, hubs):
                g.edge(v, z)
        return hubs, row[0]

    base = Graph(q)
    block(base)
    base.check("before gluing")
    g = Graph(q)
    hubs, x = block(g)
    more, _ = block(g, hubs[0])
    y = more[1]
    if not (len(g.adj[hubs[0]]) == 8):
        raise AssertionError('check.py failed at check 285')

    def longest():
        def rec(path):
            v = path[-1]
            return max((rec(path + (w,)) for w in g.adj[v]
                        if w not in path and len(g.adj[w]) >= len(g.adj[v])),
                       default=len(path))
        return max(rec((v,)) for v in range(len(g.adj)))

    if not (longest() == q):
        raise AssertionError('check.py failed at check 295')
    g.edge(x, y)
    after = longest()
    if not (after == q):
        raise AssertionError('check.py failed at check 298')
    print(f"glued k={q+1} n={len(g.adj)} max_order_after_insertion={after}",
          flush=True)


def main():
    gluing_obstruction(6)
    for q in (6, 7):
        g = Graph(q)
        lower_inputs(g)
        two_inputs_and_caps(g)
        g.fill_supports()
        g.check("mixed inputs")
    for tied in (False, True):
        clique_inputs(6, 5, tied)


if __name__ == "__main__":
    main()
