"""Exact tests for the integer metric and order used in FreshSpace and FreshOrder.

A voter type records a base and whether the voter is on a private leaf.
Voters of a type have the same costs to all centers. Captures remove entire
types. The assignment test counts only voters with a unique nearest center.
"""

from collections import Counter
from functools import cache
from itertools import product


def require(ok, *data):
    if not ok:
        raise ValueError(data)


def z(b, i):
    return (b, "z", i)


def pin(i):
    return (2 + i, "pin", 0)


def simulate(m, extra):
    sides = (0, 1)
    k = extra + 3
    c, scale, remote = 10*m + 1, m + 1, m + 200
    across = 4 * scale * remote
    pads = [pin(i) for i in range(extra, 0, -1)]
    indices = range(m+1)
    goals = [(b, "goal", 0) for b in sides]
    centers = [pin(0)] + pads + goals + [z(b, i) for b in sides for i in indices]
    stats = Counter()

    def height(x):
        return {"fixed": 60, "batch": 60+x[2], "last": 60+x[2],
                "far": remote, "goal": 100, "z": 60+x[2]}[x[1]]

    @cache
    def distance(x, y):
        if x == y:
            return 0
        if x[0] != y[0]:
            return across
        if y[1] == "z":
            x, y = y, x
        if x[1] == "z":
            i = x[2]
            if y[1] in ("fixed", "batch"):
                d = i if y[1] == "fixed" else max(i, y[2])
                p = y[3]
                return scale*(60+d+2*((p-d) % 4)+10*(y[1] == "fixed" and p == 3))
            if y[1] == "last":
                return scale*(60+max(i, y[2])+(7 if i < y[2] else 6 if i > y[2] else 0))
            if y[1] == "far":
                return scale*remote + (m-i)
        if y[1] == "goal":
            x, y = y, x
        if x[1] == "goal" and y[1] in ("far", "batch", "last"):
            return scale*(100 + height(y))
        return scale*max(height(x), height(y))

    points = centers + [(b, "fixed", 0, p) for b in sides for p in range(4)]
    points += [(b, "batch", d, p) for b in sides for d in indices for p in range(4)]
    points += [(b, "last", i) for b in sides for i in indices] + [(b, "far", 0) for b in sides]
    for x, y in product(points, repeat=2):
        require((distance(x, y) == 0) == (x == y) and distance(x, y) == distance(y, x), x, y)
        for w in points:
            require(distance(x, y) <= distance(x, w)+distance(w, y), x, y, w)
    stats["metric triples"] = len(points)**3

    @cache
    def cost(v, x):
        return distance(v[0], x) + v[1]

    def insert(voters, panel, rows, expected=None):
        population = voters.total()
        for row, triple in enumerate(rows):
            require(len(triple) == 3 and population % k == 0)
            for j, point in enumerate(pads + triple):
                v = point, 1
                population += 1
                voters[v] += 1
                quota = (population+k-1)//k
                fresh = []
                for y in centers:
                    if any(cost(v, x) <= cost(v, y) for x in panel):
                        continue
                    supporters = sum(n for w, n in voters.items()
                                     if all(cost(w, y) < cost(w, x) for x in panel))
                    if supporters >= quota:
                        fresh.append((y, supporters))
                final = expected is not None and j+1 == k and row+1 == len(rows)
                require(fresh == ([(expected, quota)] if final else []), point, fresh, expected)
                if final:
                    require(quota == (population+k-2)//k)
                stats["insertions"] += 1

    def deletion(voters, pool, keep):
        """Enumerate every possible omitted center, including all event ties."""
        quota, residue = divmod(voters.total(), k)
        require(not residue and len(pool) == k+1 and len(keep) == k-1)
        counts = Counter()
        for v, n in voters.items():
            best = min(cost(v, x) for x in pool)
            sites = [x for x in pool if cost(v, x) == best]
            if len(sites) == 1:
                counts[sites[0]] += n
        possible = {x for x in pool if counts[x] < quota}
        require(possible and keep.isdisjoint(possible), keep, possible)

        @cache
        def sweep(remain, opened, growing):
            stats["sweep states"] += 1
            if sum(voters[v] for v in remain) < quota:
                require(len(opened) <= k)
                return pool - opened
            events = []
            for x in pool:
                if not growing and x in opened:
                    continue
                needed = 1 if x in opened else quota
                for v in sorted(remain, key=lambda v: cost(v, x)):
                    needed -= voters[v]
                    if needed <= 0:
                        events.append((cost(v, x), x))
                        break
            radius = min(events)[0]
            options = set()
            for r, x in events:
                if r == radius:
                    left = frozenset(v for v in remain if cost(v, x) > r)
                    options.update(sweep(left, opened | {x}, growing))
            return frozenset(options)

        for mode in (False, True):
            omitted = sweep(frozenset(voters), frozenset(), mode)
            require(omitted and keep.isdisjoint(omitted), mode, keep, omitted)
            possible.update(omitted)
        sweep.cache_clear()
        return possible

    def visit(voters, panel, progress):
        ready = [b for b in sides if z(b, progress[b]-1) not in panel]
        require(ready and len(panel) == k and all(z(b, progress[b]) in panel for b in sides))
        t = sum(progress)
        quota = 3*c + 1 + 5*t
        require(voters.total() == k*quota and t <= 2*m)
        if any(progress[b] == m for b in ready):
            require(4*c >= quota)
            stats["terminal histories"] += 1
            return
        for a in ready:
            plan = [p + (b == a) for b, p in enumerate(progress)]
            y = z(a, plan[a])
            helpers = [(b, "batch", progress[b] - (b not in ready), (progress[b]+l) % 4)
                       for l in range(4) for b in sides]
            far = [(b, "far", 0) for b in sides]
            order = [pin(0)] + helpers + [(1-a, "last", plan[1-a])] + far*2 + [(a, "last", plan[a])]
            current = voters.copy()
            insert(current, panel, [order[i:i+3] for i in range(0, 15, 3)], y)
            pool = panel | {y}
            keep = set(pads) | {z(b, plan[b]) for b in sides}
            for dropped in sorted(deletion(current, pool, keep)):
                visit(current, pool - {dropped}, plan)

    initial = frozenset([z(0, 0), z(1, 0), pin(0)] + pads)
    voters = Counter((x, 0) for x in initial)
    warm = [pin(0)] + [(b, "fixed", 0, 0) for b in sides]
    both = [(b, "fixed", 0, p) for p in (1, 2, 3) for b in sides]
    insert(voters, initial, [warm]*c + [both[:3], both[3:]]*c)
    visit(voters, initial, [0, 0])
    require(stats["terminal histories"] and stats["sweep states"])
    return stats


if __name__ == "__main__":
    total = Counter()
    for size, pads in product((1, 2, 3), (0, 2)):
        total.update(simulate(size, pads))
    # Small instances test the transitions. Test the terminal gap separately
    # at the first integer m above 101 A for several actual factors.
    for a in (1, 2, 5, 10, 37, 100, 1000):
        m = 101*a + 1
        require((m+1)*(60+m) > a*(100*(m+1)+1))
        require(4*(10*m+1) >= 3*(10*m+1)+1+5*(2*m))
    print("Fresh-trigger checks:", dict(sorted(total.items())), "and 7 terminal bounds")
