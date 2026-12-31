"""Check natural conjugacy on explicit group actions by independent finite tests."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod


def require(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


def action(n, reflected, groups):
    """Act by left multiplication on the listed coset spaces of C_n or D_2n."""
    elements = list(product(range(n), range(2 if reflected else 1)))

    def mul(a, b):
        return ((a[0] + (-1)**a[1] * b[0]) % n, a[1] ^ b[1])

    tables = [[] for g in elements]
    for group in groups:
        group = frozenset(elements if group is None else group)
        require((0, 0) in group and all(mul(g, h) in group
                                        for g in group for h in group))
        cosets = [frozenset(mul(g, h) for h in group) for g in elements]
        labels = list(dict.fromkeys(cosets))
        offset = len(tables[0])
        for g, row in zip(elements, tables):
            for coset in labels:
                row.append(offset + labels.index(frozenset(mul(g, h) for h in coset)))
    return tables


def perfect(left, right, edge):
    """Bipartite matching by augmenting paths."""
    assigned = {}

    def augment(i, seen):
        for j in right:
            if j in seen or not edge(i, j):
                continue
            seen.add(j)
            if j not in assigned or augment(assigned[j], seen):
                assigned[j] = i
                return True
        return False

    return len(left) == len(right) and all(augment(i, set()) for i in left)


class Test:
    def __init__(self, table):
        points = self.points = range(len(table[0]))
        require(all(sorted(t) == list(points) for t in table))
        self.stab = [frozenset(i for i, t in enumerate(table) if t[x] == x)
                     for x in points]
        self.orbit = [min(t[x] for t in table) for x in points]
        self.reps = list(dict.fromkeys(self.orbit))
        self.parts = {r: [x for x in points if self.orbit[x] == r] for r in self.reps}
        # All maps on an orbit, specified by the image of its first point.
        self.maps = {}
        for r in self.reps:
            self.maps[r] = {}
            for z in points:
                pairs = {t[r]: t[z] for t in table}
                if all(pairs[t[r]] == t[z] for t in table):
                    self.maps[r][z] = pairs
        maps = []
        for choice in product(*(self.maps[r].values() for r in self.reps)):
            f = {x: z for d in choice for x, z in d.items()}
            require(all(f[t[x]] == t[f[x]] for x in points for t in table))
            maps.append(tuple(f[x] for x in points))
        self.maps_all = maps
        self.index = {a: i for i, a in enumerate(maps)}
        require(len(self.index) == len(maps))

    def direct(self):
        """For each b,u,v the equation a = vbu already determines a."""
        m = self.maps_all
        table = [[self.index[tuple(f[y] for y in g)] for g in m] for f in m]
        counts = Counter()
        for b, row in enumerate(table):
            for u, bu in enumerate(row):
                for v, vr in enumerate(table):
                    a = vr[bu]
                    if table[u][a] == bu and vr[b] == table[a][v] and table[bu][v] == b:
                        counts[a, b] += 1
        return counts

    def data(self, a):
        im = {self.orbit[x] for x in a}
        pred = {i: [j for j in im if self.orbit[a[j]] == i] for i in im}
        # Prune all vertices outside cycles.
        cyclic = im.copy()
        while True:
            reduced = {self.orbit[a[r]] for r in cyclic}
            if cyclic == reduced:
                break
            cyclic = reduced
        forest = {r: [i for i in pred[r] if i not in cyclic] for r in im}
        cycles = []
        while cyclic:
            cycle = []
            x = min(cyclic)
            while x in cyclic:
                cyclic.remove(x)
                cycle.append(x)
                x = self.orbit[a[x]]
            require(x == cycle[0])
            cycles.append(tuple(cycle))
        # Maximal point stabilizers determine the downward family.
        labs = {}
        for z in set(a):
            values = {self.stab[x] for x in self.points if a[x] == z}
            labs[z] = {s for s in values if not any(s < t for t in values)}
        return im, forest, cycles, labs

    def decide(self, a, b, da, db):
        ia, fa, ca, la = da
        ib, fb, cb, lb = db
        if len(ia) != len(ib):
            return False

        @lru_cache(None)
        def tree(i, z):
            # i is a source orbit representative, z the proposed image of i.
            j = self.orbit[z]
            if self.stab[i] != self.stab[z] or la[i] != lb[z]:
                return False
            h = self.maps[i][z]
            return perfect(fa[i], fb[j], lambda p, q: any(
                b[w] == h[a[p]] and tree(p, w) for w in self.parts[q]))

        def follow(c, z):
            start = z
            for i in c:
                if not tree(i, z):
                    return False
                target = self.orbit[a[i]]
                x = next(x for x in self.parts[i] if a[x] == target)
                z = b[self.maps[i][z][x]]
            return z == start

        return perfect(ca, cb, lambda c, d: len(c) == len(d) and any(
            follow(c, z) for j in d for z in self.parts[j]))

    def predicted(self, a, b):
        """Enumerate image isomorphisms directly, without using tree matching."""
        sa, sb = set(a), set(b)
        if len(sa) != len(sb):
            return 0
        reps = [i for i in self.reps if i in sa]
        choices = [[d for z, d in self.maps[i].items() if z in sb] for i in reps]

        def extensions(f, g, phi, image):
            return prod(sum(g[t] == phi[f[r]] and self.stab[r] <= self.stab[t]
                            for t in self.points)
                        for r in self.reps if r not in image)

        count = 0
        for seq in product(*choices):
            h = {x: y for d in seq for x, y in d.items()}
            if set(h.values()) != sb or not all(h[a[x]] == b[h[x]] for x in sa):
                continue
            inv = {y: x for x, y in h.items()}
            count += extensions(a, b, h, sa) * extensions(b, a, inv, sb)
        return count

    def run(self, name, expected, classes=None):
        m = self.maps_all
        require(len(m) == expected, name, len(m))
        counts = self.direct()
        data = [self.data(a) for a in m]
        for i, a in enumerate(m):
            for j, b in enumerate(m):
                d = counts[i, j]
                count = self.predicted(a, b)
                answer = self.decide(a, b, data[i], data[j])
                require(count == d and answer == bool(d), name, a, b, d, count, answer)
        rows = {frozenset(j for j in range(len(m)) if counts[i, j]) for i in range(len(m))}
        if classes is not None:
            require(classes == len(rows), name, classes, len(rows))
        print(name, "points", len(self.points), "maps", len(m), "pairs", len(m)**2,
              "related", len(counts), "witnesses", sum(counts.values()), "classes", len(rows))
        return counts


def main():
    trivial = [(0, 0)]
    Test(action(1, False, [])).run("empty", 1, 1)
    Test(action(1, False, [None]*3)).run("trivial", 27, classes=7)
    Test(action(2, False, [trivial]*2)).run("free-C2", 16, classes=7)
    Test(action(4, False, [None, [(0, 0), (2, 0)], trivial])).run("C4", 21)
    reflection = [(0, 0), (0, 1)]
    rotation = [(0, 0), (1, 0), (2, 0)]
    Test(action(3, True, [None, rotation, reflection, trivial])).run("S3", 72)
    h = [(0, 0), (2, 0), (0, 1), (2, 1)]
    d = Test(action(4, True, [None, h, reflection, reflection]))
    counts = d.run("D8", 147)
    root, q, p, t = d.reps
    opposite = d.parts[q][1]

    def example(z):
        f = {**d.maps[root][root], **d.maps[q][root], **d.maps[p][q], **d.maps[t][z]}
        return d.index[tuple(f[x] for x in d.points)]

    i, j = example(q), example(opposite)
    a, b = d.maps_all[i], d.maps_all[j]
    require(all(d.orbit[a[x]] == d.orbit[b[x]] for x in d.points))
    require(len(d.data(a)[3][q]) == 1 and len(d.data(b)[3][q]) == 2)
    require(counts[i, j] == counts[j, i] == 0)
    print("D8 example: identical orbit graphs, maximal stabilizer counts 1 and 2, no witnesses")


if __name__ == "__main__":
    main()
