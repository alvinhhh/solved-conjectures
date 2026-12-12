"""Finite tests of two update conventions on five-center instances.

Run python3 verify.py. With no arguments this checks m = 1 through 4, both
with repeated locations and with separate leaves for the nonseed arrivals.
Supply positive integer sizes to change the range. The number of histories
can grow exponentially. All comparisons use integers or exact fractions.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from heapq import heappop, heappush


def check_target(sizes):
    """Try the lower endpoint and a near-upper endpoint of each interval."""
    def require(condition, *detail):
        if not condition:
            raise ValueError(detail)


    COPIES = (0, 1)
    SPARE = (2, "b", 0)


    def z(c, j):
        return (c, "z", j)


    def x(c, j):
        return (c, "x", j)


    def origin(c):
        return (c, "o", 0)


    def metric(m, unit):
        """Shortest paths on the base graph in integer ticks."""
        vertices = [SPARE]
        for c in COPIES:
            vertices += [origin(c)] + [z(c, j) for j in range(m + 2)]
            vertices += [x(c, j) for j in range(m + 1)]
        sites = frozenset(v for v in vertices if v[1] != "x")
        cross = 100 * (m + 2) * unit
        d = {u: {v: 0 if u == v else cross if u[0] != v[0] else 2 * cross
                 for v in vertices} for u in vertices}
        for c in COPIES:
            for s in range(m + 1):
                u = x(c, s)
                d[u][origin(c)] = d[origin(c)][u] = unit
                for j in range(m + 2):
                    v = z(c, j)
                    d[u][v] = d[v][u] = (1 + j) * unit + (s > j) * (3 * unit // 2)
        for w in vertices:
            for row in d.values():
                for v in vertices:
                    row[v] = min(row[v], row[w] + d[w][v])
        for u in vertices:
            for v in vertices:
                if u[0] != v[0]:
                    require(d[u][v] == cross, u, v)
                elif u != v:
                    base = {"o": 1, "x": 1, "z": u[2] + 1}[u[1]]
                    other = {"o": 1, "x": 1, "z": v[2] + 1}[v[1]]
                    if {u[1], v[1]} == {"x", "z"}:
                        a, b = (u, v) if u[1] == "x" else (v, u)
                        expected = (1 + b[2]) * unit + (a[2] > b[2]) * (3 * unit // 2)
                    elif {u[1], v[1]} == {"x", "o"}:
                        expected = unit
                    else:
                        expected = (base + other) * unit
                    require(d[u][v] == expected, u, v, d[u][v], expected)
        return d, sites


    def verify(alpha, distinct):
        require(alpha >= 1, alpha)
        p, q = alpha.numerator, alpha.denominator
        m = p // q
        unit = 100 * (p + q)
        # In original distance units eta = (m+1-alpha)/(100*(alpha+1)).
        eta = (q * (m + 1) - p) if distinct else 0
        d, sites = metric(m, unit)
        # Class (v,e) denotes voters with identical distances to all sites.
        # For e>0 each occupies a separate leaf of length e above v.
        dist = {(v, e): {y: row[y] + e for y in sites}
                for v, row in d.items() for e in {0, eta}}
        initial = frozenset([SPARE] + [z(c, j) for c in COPIES for j in (0, 1)])
        stats = Counter()

        @lru_cache(None)
        def improvements(centers, voter):
            row = dist[voter]
            cost = min(row[y] for y in centers)
            gains = tuple(y for y in sites if q * cost > p * row[y])
            v, _ = voter
            if v[1] == "x":
                require(all(y == origin(v[0]) and v[2] > 0 for y in gains),
                        "core improvement", voter, gains)
            else:
                require(all(y == v for y in gains), "resident improvement", voter, gains)
            return gains

        def check(pop, centers, expected=None):
            # For each y with support S, the strict test for no block is 5*S < n.
            # An absent entry in support has S=0.
            n = sum(pop.values())
            support = Counter()
            for voter, count in pop.items():
                for y in improvements(centers, voter):
                    support[y] += count
            blocks = {y: s for y, s in support.items() if 5 * s >= n}
            require(blocks == (expected or {}), "blocks", n, blocks, expected, centers, pop)
            stats["checks"] += 1

        def retention(pop, temporary, w, h):
            lower, upper = Counter(), Counter()
            for voter, count in pop.items():
                row = dist[voter]
                cost = min(row[y] for y in temporary)
                closest = [y for y in temporary if row[y] == cost]
                for y in closest:
                    upper[y] += count
                if len(closest) == 1:
                    lower[closest[0]] += count
            marked = frozenset(z(c, w[c] + j) for c in COPIES for j in (0, 1))
            require(len(temporary) == 6 and marked <= temporary, temporary, marked)
            for y in temporary - marked:
                require(upper[y] < h, "LSC extra", y, upper[y], h)
            for y in marked:
                require(lower[y] >= h, "LSC", y, lower[y], h)
                c = y[0]
                if y == z(c, w[c]):
                    core = [v for v in pop if v[0][:2] == (c, "x")]
                    require(sum(pop[v] for v in core) == h, "core size")
                    require(all(v[0][2] <= w[c] for v in core), "core indices")
                    group = [(x(c, w[c]), eta), (y, eta)]
                    require(pop[group[0]] >= 9 * h // 10 and pop[group[1]] >= h // 10,
                            "main quota")
                else:
                    group = [v for v in pop if v[0] == y]
                    require(sum(pop[v] for v in group) >= h, "next size")
                radius = max(dist[v][y] for v in group)
                # No rival ball can touch this quota through y's deadline.
                # This covers sweeps, exact-quota removal and all tie orders.
                require(radius == ((1 + w[c]) * unit if y == z(c, w[c]) else 0) + eta,
                        "deadline", y, radius)
                for rival in temporary - {y}:
                    require(all(dist[v][rival] > radius for v in group),
                            "GCCC", rival, y, radius)
                stats["protected"] += 1
            return marked, temporary - marked

        def visit(pop, centers, u, depth):
            g = 2 * 10 ** depth
            require(sum(pop.values()) == 5 * g and len(centers) == 5, "state")
            ready = [c for c in COPIES if z(c, u[c] - 1) not in centers]
            require(ready and max(u) <= m and depth == sum(u), "progress", u, centers)
            done = [c for c in ready if u[c] == m]
            if done:
                for c in done:
                    core = [v for v in pop if v[0][:2] == (c, "x")]
                    require(sum(pop[v] for v in core) == g, "terminal quota")
                    for v in core:
                        cost = min(dist[v][y] for y in centers)
                        require(cost == (m + 1) * unit + eta and
                                q * cost > p * dist[v][origin(c)], "terminal ratio")
                stats["leaves"] += 1
                stats["depth"] = max(depth, stats["depth"])
                return
            check(pop, centers)
            require(depth < 2 * m, "too many stages")
            for advancing in ready:
                stage(pop.copy(), centers, u, depth, advancing, g)

        def stage(pop, centers, u, depth, advancing, g):
            stats["stages"] += 1
            waiting = 1 - advancing
            w = tuple(u[c] + (c == advancing) for c in COPIES)
            h = 10 * g
            new = z(advancing, w[advancing] + 1)
            old = z(waiting, w[waiting] + 1)

            def residents(y):
                return sum(n for (v, e), n in pop.items() if v == y)

            def add(y, count):
                require(count >= 0, y, count)
                if count:
                    pop[y, eta] += count

            def batch(y, count):
                # The starting endpoint is already checked.
                add(y, count)
                check(pop, centers)

            require(new not in centers and not residents(new) and old in centers, "next")
            row = dist[new, eta]
            require(all(q * row[y] > p * row[new] for y in sites - {new}), "mandatory")
            for c in COPIES:
                main = z(c, w[c])
                require(main in centers, "main")
                batch(main, g)
            batch(old, 15 * g)
            batch(new, g)
            require(sum(pop.values()) == 23 * g, "round start")

            # In round i (1 to 9g), the ledger after each position of the
            # triple is affine in i. Check both endpoints and isolate the final
            # insertion. The two x voters can arrive in either order.
            a, b = (x(c, w[c]) for c in COPIES)
            previous = 0
            for i in (1, 9 * g - 1, 9 * g):
                for y in (a, b, new):
                    add(y, i - previous - 1)
                for y in (a, b):
                    one = pop.copy()
                    one[y, eta] += 1
                    check(one, centers)
                add(a, 1)
                add(b, 1)
                check(pop, centers)
                add(new, 1)
                check(pop, centers, {new: h} if i == 9 * g else None)
                previous = i
            require(sum(pop.values()) == 5 * h and residents(new) == h, "stage end")
            marked, extras = retention(pop, centers | {new}, w, h)
            require(extras <= {SPARE} | {z(c, w[c] - 1) for c in COPIES if w[c]}, extras)
            require(all(residents(y) <= 7 * g for y in extras), "dropped residents")
            for extra in sorted(extras):
                visit(pop, marked | {extra}, w, depth + 1)

        pop = Counter((v, 0) for v in initial)
        require(len(initial) == 5 and all(d[v][y] > 0 for v in initial for y in sites - {v}),
                "forced seeds")
        check(pop, initial)
        for y in (x(0, 0), x(0, 0), x(1, 0), x(1, 0), SPARE):
            pop[y, eta] += 1
            check(pop, initial)
        visit(pop, initial, (0, 0), 0)
        return dict(stats)

    for m in sizes:
        for alpha in (Fraction(m), Fraction(100*m + 99, 100)):
            for leaves in (False, True):
                print("target", alpha, "distinct" if leaves else "repeated",
                      verify(alpha, leaves), flush=True)


def check_fresh(sizes):
    """Check arrival-inclusive strict preferences under each deletion rule."""
    K = 5
    COPIES = (0, 1)
    B = (2, "b", 0)
    RULES = ("lsc", "growing", "truncated")


    class CheckFailed(Exception):
        """A specific certificate failed."""


    def require(condition, label, *details):
        if not condition:
            raise CheckFailed(label, *details)


    def reject(label, operation, *args):
        """A negative control must fail the intended check."""
        try:
            operation(*args)
        except CheckFailed as error:
            if error.args[0] == label:
                return
            raise
        raise CheckFailed("negative control accepted", label)


    def z(i, a):
        return (i, "z", a)


    def x(i, j):
        return (i, "x", j)


    def y(i, j):
        return (i, "y", j)


    def f(i, j):
        return (i, "f", j)


    def o(i):
        return (i, "o", 0)


    def u(i):
        return (i, "u", 0)


    SEEDS = frozenset({B} | {z(i, a) for i in COPIES for a in (0, 1)})


    def pairs(progress):
        return {z(i, progress[i] + offset) for i in COPIES for offset in (0, 1)}


    def shortest_paths(graph, site):
        distances = {site: 0}
        heap = [(0, site)]
        while heap:
            cost, vertex = heappop(heap)
            if cost != distances[vertex]:
                continue
            for target, length in graph[vertex].items():
                new_cost = cost + length
                if target not in distances or new_cost < distances[target]:
                    distances[target] = new_cost
                    heappush(heap, (new_cost, target))
        return distances


    def check(m, rule, leaves):
        require(m > 0 and rule in RULES, "parameters", m, rule)
        lsc = rule == "lsc"
        H = (4 if lsc else 6) * m + 6
        c = H // 2 - 1
        unit = 64 * (m + 2)
        e = unit // (8 * (m + 2))
        eta = e // 8 if leaves else 0
        R = 20 * (m + 2) * unit
        cross = 100 * R
        indices = range(m + 2)
        core = range(3 if lsc else 2 * m + 1)
        sites = {B} | {o(i) for i in COPIES} | {z(i, a) for i in COPIES for a in indices}
        stats = Counter()

        def r(a):
            return 3 * unit // 4 + a * (unit // 8 if lsc else unit // 2)

        graph = defaultdict(dict)
        graph[B] = {}

        def edge(s, v, length):
            graph[s][v] = graph[v][s] = length

        for i in COPIES:
            for j in core:
                edge(o(i), x(i, j), unit)
            for a in indices:
                site = z(i, a)
                for j in core:
                    penalty = (j - a) % 3 if lsc else 3 * (j > a)
                    edge(site, x(i, j), r(a) + penalty * (unit // 4))
                for j in range(2 if lsc else 1, m + 2):
                    edge(site, f(i, j), R + (j != a) * (unit // 4))
                if lsc:
                    for p in (0, 1):
                        offset = unit // 2 - a * e if a % 2 == p else unit
                        edge(site, y(i, p), R + offset)
                else:
                    for j in range(m + 1):
                        edge(site, y(i, j), max(r(j), r(a)))
                    edge(site, u(i), R + unit // 8 - a * e)

        # Each copy has a path of length at most two edges from o to every
        # local z, and every voter vertex is adjacent to o or a z.
        require(all(0 < d < 2 * R for row in graph.values() for d in row.values()),
                "edge length")
        base = {}
        for site in sites:
            row = shortest_paths(graph, site)
            require(set(row) == {v for v in graph if v[0] == site[0]}, "component", site)
            require(all(row[v] == length for v, length in graph[site].items()),
                    "shortened edge", site)
            base[site] = {v: row.get(v, cross) for v in graph}
        for i in COPIES:
            for s in (0, 1):
                for a in indices:
                    if a != s:
                        excess = base[z(i, a)][z(i, s)] - r(s) - r(a)
                        require(0 <= excess <= (unit // 4 if lsc else 0),
                                "seed distance", i, s, a, excess)

        # Later b voters need their own type: the first resident has no leaf.
        spare = (2, "late", 0)
        voters = (set(graph) - sites) | SEEDS | {spare}
        D = {a: {v: base[a][B if v == spare else v] + (0 if v in SEEDS else eta)
                 for v in voters} for a in sites}

        def seed_check(residents):
            require(len(residents) == K and sum(residents.values()) == K,
                    "seed count", residents)
            for v in SEEDS:
                require(residents[v] == 1 and {a for a in sites if D[a][v] == 0} == {v},
                        "zero cost seed", v)

        @lru_cache(None)
        def preferences(selected, voter):
            cost = min(D[a][voter] for a in selected)
            return frozenset(a for a in sites - selected if D[a][voter] < cost)

        def trigger(selected, counts, voter, expected=None):
            h = (counts.total() + K - 1) // K
            blocks = {}
            for a in preferences(selected, voter):
                support = sum(n for v, n in counts.items() if a in preferences(selected, v))
                if support >= h:
                    blocks[a] = support
            # A support of exactly h includes the final arrival, hence was h-1.
            require(blocks == ({} if expected is None else {expected: h}),
                    "fresh block", selected, voter, h, blocks, expected)

        def arrive(selected, counts, voter, expected=None):
            counts[voter] += 1
            trigger(selected, counts, voter, expected)
            stats["arrivals"] += 1

        def lsc_check(temp, counts, h, required):
            unique = Counter()
            for v, n in counts.items():
                cost = min(D[a][v] for a in temp)
                winners = [a for a in temp if D[a][v] == cost]
                if len(winners) == 1:
                    unique[winners[0]] += n
            require({a for a in temp if unique[a] >= h} == required,
                    "exclusive support", h, unique, required)

        def capture_check(temp, counts, h, progress):
            # Check all radii through the fourth opening. Growing balls keep
            # sweeping. Truncated balls stop at opening and may take just h.
            expected = {}
            for i, w in enumerate(progress):
                expected[z(i, w)] = r(w) + eta
                expected[z(i, w + 1)] = R + unit // 8 - (w + 1) * e + eta
            opened = {}
            remaining = set(counts)
            events = defaultdict(list)
            for a in temp:
                for v in remaining:
                    events[D[a][v]].append((a, v))
            for radius in sorted(events):
                if len(opened) == 4:
                    break
                require(radius < cross and sum(counts[v] for v in remaining) >= h,
                        "premature completion", radius, opened)
                taken = set()
                if rule == "growing":
                    taken = {v for a, v in events[radius] if v in remaining and a in opened}
                # Test against the pre-sweep population. No qualifying ball
                # may intersect a sweep or another simultaneous opening.
                for a in sorted(temp - opened.keys()):
                    cover = {v for v in remaining if D[a][v] <= radius}
                    size = sum(counts[v] for v in cover)
                    if size < h:
                        continue
                    require(expected.get(a) == radius, "opening", a, radius, expected)
                    require(not cover & taken, "competing contacts", a, radius)
                    i = a[0]
                    w = progress[i]
                    if a == z(i, w):
                        require(size == h, "main quota", a, size, h)
                        require(cover & SEEDS == ({a} if w <= 1 else set()),
                                "main seed contacts", a, cover & SEEDS)
                    else:
                        require(z(i, w) in opened and {u(i), f(i, w + 1)} <= cover,
                                "next contacts", a, cover)
                        require(counts[u(i)] == h - 1 and counts[f(i, w + 1)] == 1,
                                "next witnesses", a)
                        # Even taking only h leaves less than h in this copy.
                        # Discarding extra covered voters cannot affect any
                        # opening elsewhere below cross. The other copy must
                        # still supply a quota whenever an opening is pending.
                        local = sum(counts[v] for v in remaining if v[0] == i)
                        require(local < 2 * h, "local remainder", a, local, h)
                        if size > h:
                            require(rule == "truncated", "growing surplus", a, size)
                            stats["surplus"] += 1
                    opened[a] = radius
                    taken.update(cover)
                remaining -= taken
            require(opened == expected, "mandatory openings", opened, expected)

        initial = Counter(SEEDS)
        seed_check(initial)
        reject("zero cost seed", seed_check, Counter((SEEDS - {B}) | {x(0, 0)}))

        def add(v, n=1):
            for _ in range(n):
                arrive(SEEDS, initial, v)

        if lsc:
            add(spare)
            for i in COPIES:
                for j in (0, 1):
                    add(x(i, j), c)
            for _ in range(c):
                for i in COPIES:
                    add(x(i, 2))
            for _ in range(H // 2):
                for p in (1, 0):
                    for i in COPIES:
                        add(y(i, p))
        else:
            add(spare, H - 4 * m - 4 - 1)
            for i in COPIES:
                add(f(i, 1))
                add(x(i, 0), H - 1)
            require(initial.total() == 3 * H - 4 * m > K * (2 * m + 1), "early quota")
            for i in COPIES:
                for j in range(1, 2 * m + 1):
                    add(x(i, j), 2 if j == 2 else 1)
            require(initial.total() == 3 * H + 2, "core population")
            for _ in range(H - 1):
                for i in COPIES:
                    add(u(i))
        require(initial.total() == K * H, "initial population")

        def terminal(selected, counts, i, h, target):
            good = 0
            for j in core:
                v = x(i, j)
                cost = min(D[a][v] for a in selected)
                require(D[o(i)][v] == unit + eta, "core distance", v)
                if cost * (unit + eta) >= target * D[o(i)][v]:
                    good += counts[v]
            require(good >= h, "terminal ratio", i, h, good, target)

        seen = set()

        def visit(selected, counts, progress):
            key = selected, tuple(sorted(counts.items())), progress
            if key in seen:
                return
            seen.add(key)
            stats["states"] += 1
            t = sum(progress)
            h = H + t
            require(all(0 <= w <= m for w in progress) and counts.total() == K * h,
                    "stage", progress, h)
            predecessors = {z(i, w - 1) for i, w in enumerate(progress) if w}
            require(len(selected) == K and pairs(progress) <= selected
                    and selected - pairs(progress) <= predecessors | {B},
                    "selected sites", selected, progress)
            ready = [i for i in COPIES if z(i, progress[i] - 1) not in selected]
            require(ready, "no ready copy", selected)
            for i, w in enumerate(progress):
                for s in (0, 1):
                    require(all(z(i, j) not in preferences(selected, z(i, s))
                                for j in range(w + 2, m + 2)), "seed prefers later site", i, s, w)
            finished = [i for i in ready if progress[i] == m]
            if finished:
                for i in finished:
                    terminal(selected, counts, i, h, r(m) + eta)
                if not stats["terminal"]:
                    reject("terminal ratio", terminal, selected, counts, finished[0], h, cross)
                stats["terminal"] += 1
                return

            for i in ready:
                after = tuple(w + (j == i) for j, w in enumerate(progress))
                new = z(i, after[i] + 1)
                require(new not in selected, "selected insertion", new)
                updated = counts.copy()
                if lsc:
                    topups = [y(j, p) for j in COPIES for p in (0, 1)]
                    for v in topups:
                        arrive(selected, updated, v)
                    # The quota is constant within a stage. Testing each voter
                    # last bounds its support in every permutation of the four.
                    for v in topups:
                        trigger(selected, updated, v)
                else:
                    arrive(selected, updated, spare)
                    arrive(selected, updated, y(1 - i, after[1 - i]))
                    for j in COPIES:
                        arrive(selected, updated, u(j))
                witness = f(i, after[i] + 1)
                arrive(selected, updated, witness, new)
                require(updated.total() == K * (h + 1), "swap population")
                if not t and i == 0:
                    reject("fresh block", trigger, selected, updated, witness)
                    weakened = updated.copy()
                    weakened[y(i, 0) if lsc else u(i)] -= 1
                    weakened[spare] += 1
                    reject("fresh block", trigger, selected, weakened, witness, new)
                    # Move the whole supporting group to b. LSC loses the new
                    # site's exclusive quota. In GCCC b now opens first.
                    diverted = updated.copy()
                    diverted[spare] += diverted.pop(y(i, 0) if lsc else u(i))
                    if lsc:
                        reject("exclusive support", lsc_check, selected | {new},
                               diverted, h + 1, pairs(after))
                    else:
                        reject("opening", capture_check, selected | {new},
                               diverted, h + 1, after)
                temp = selected | {new}
                required = pairs(after)
                if lsc:
                    lsc_check(temp, updated, h + 1, required)
                else:
                    capture_check(temp, updated, h + 1, after)
                stats["swaps"] += 1
                extras = temp - required
                require(len(extras) == 2, "extra sites", extras)
                for drop in sorted(extras):
                    visit(temp - {drop}, updated, after)

        visit(SEEDS, initial, (0, 0))
        require(stats["terminal"] and stats["swaps"], "empty exploration")
        return stats

    for m in sizes:
        for rule in RULES:
            for leaves in (False, True):
                layout = "leaves" if leaves else "repeated"
                stats = check(m, rule, leaves)
                print(f"fresh m={m} {rule} {layout} " +
                      " ".join(f"{key}={stats[key]}" for key in sorted(stats)), flush=True)
    print("All checks and negative controls passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", nargs="*", type=int)
    args = parser.parse_args()
    sizes = args.size or [1, 2, 3, 4]
    if min(sizes) < 1:
        parser.error("all sizes must be positive")
    check_target(sizes)
    check_fresh(sizes)
