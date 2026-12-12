#!/usr/bin/env python3
"""Exact finite checks for dynamic proportional clustering (Python 3.10+).

Run python3 -B verify.py for the deterministic suite. For a custom instance,
call replay(metric, initial_ids, updates), where metric is a Metric, and
updates is an iterable of ("+" or "-", agent_id) pairs. Agent IDs index
metric.locations. The empty population carries no fairness obligation.
"""
from collections import Counter
from itertools import combinations
from random import Random


class Violation(Exception):
    """A failed algorithmic invariant or invalid input."""


def check(condition, message):
    if not condition:
        raise Violation(message)


def ceil_div(n, k):
    return -(-n // k)


class Metric:
    """Positive integral undirected graph on vertices 0,...,order-1."""

    def __init__(self, order, edges, sites, locations, k):
        check(type(order) is int and order > 0, "invalid order")
        vertices = range(order)

        def vertex(v):
            return type(v) is int and v in vertices

        self.locations = tuple(locations)
        self.sites = frozenset(sites)
        check(all(map(vertex, self.locations)) and all(map(vertex, self.sites)),
              "unknown vertex")
        check(type(k) is int and 1 <= k <= len(self.sites), "invalid k")
        self.k = k
        self.L = ceil_div(k, 9) if k >= 12 else 0
        edges = list(edges)
        for u, v, w in edges:
            check(vertex(u) and vertex(v) and type(w) is int and w > 0, "invalid edge")
        unreachable = 1 + sum(w for _, _, w in edges)
        d = [[unreachable] * order for _ in vertices]
        for u in vertices:
            d[u][u] = 0
        for u, v, w in edges:
            d[u][v] = d[v][u] = min(w, d[u][v])
        for j, row in enumerate(d):
            for a in d:
                via = a[j]
                for v, w in enumerate(row):
                    if via + w < a[v]:
                        a[v] = via + w
        check(all(unreachable not in a for a in d), "disconnected graph")
        self.d = d
        self.dist = [d[v] for v in self.locations]
        self.ids = frozenset(range(len(self.locations)))

    def enclosure(self, group):
        return min((max(self.dist[i][y] for i in group), y) for y in self.sites)

    def nearest(self, v, sites):
        return min(sites, key=lambda y: (self.d[v][y], y))


def fill(m, required, old):
    """Keep as many previous sites as possible. Initially choose low IDs."""
    pool = m.sites if old is None else old
    check(required <= m.sites and len(required) <= m.k, "infeasible requirements")
    return required | frozenset(sorted(pool - required)[:m.k - len(required)])


def committee(m, sites, old=None, limit=None):
    check(len(sites) == m.k and sites <= m.sites, "committee size or feasibility")
    if old is None:
        return 0
    changed = len(sites - old)
    check(changed == len(old - sites) and changed <= limit, "recourse")
    return changed


def balls(m, agents, sites, h, factor, stats, retained=None, q=None):
    """Test every distinct closed ball at every feasible site.

    Between consecutive distances membership is constant and the inequality
    is weakest at the left endpoint. Include ties together, even at zero.
    """
    if not agents:
        return
    check(h >= 1, "nonpositive quota")
    for y in m.sites:
        distances = sorted(m.dist[i][y] for i in agents)
        best = min(m.d[y][c] for c in sites)
        if retained is not None:
            check(len(retained) >= q, "insufficient retained agents")
            rq = sorted(m.dist[i][y] for i in retained)[q - 1]
        for j in range(h - 1, len(distances)):
            r = distances[j]
            if j + 1 < len(distances) and distances[j + 1] == r:
                continue
            check(best <= factor * r, f"ball {factor} at {y}, radius {r}, distance {best}")
            stats[f"balls_{factor}"] += 1
            if r == 0:
                stats["zero"] += 1
            if retained is not None:
                check(rq <= 3 * r, "omission coverage")
                if rq > r:
                    stats["expanded"] += 1


def fairness(m, agents, sites, h):
    """A coalition fails exactly when at least h agents strictly prefer y
    by more than the allowed factor. This test does not use ball coverage.
    """
    if agents:
        nearest = {i: min(m.dist[i][c] for c in sites) for i in agents}
        for y in m.sites:
            bad = sum(nearest[i] > 190 * m.dist[i][y] for i in agents)
            check(bad < h, "PF190")


def radii(m, agents, q):
    if len(agents) < q:
        return {}
    # At y a q-set containing i needs radius max(d(i,y), qth distance).
    threshold = {y: sorted(m.dist[i][y] for i in agents)[q - 1] for y in m.sites}
    return {i: min(max(m.dist[i][y], r) for y, r in threshold.items()) for i in agents}


def qualified(group, radius, rho):
    return all(2 * radius <= 3 * rho[i] for i in group)


class Fixed:
    """Disjoint qualified groups. Store exact radius, enclosing site and delegate."""

    def __init__(self, m, agents, q, stats):
        self.m, self.q, self.stats = m, q, stats
        self.groups = {}
        self.sites = None
        self.rebuild(agents, None)

    def rebuild(self, agents, x):
        m, q = self.m, self.q
        check(q >= 1 and len(agents) <= m.k * q, "primitive capacity")
        if x is not None:
            check(agents ^ self.agents == {x}, "primitive update")
        self.agents = agents
        rho = radii(m, agents, q)
        for group, (r, _, _) in list(self.groups.items()):
            if not group <= agents or not qualified(group, r, rho):
                self.stats["dissolved"] += 1
                del self.groups[group]
        free = agents.difference(*self.groups)
        if len(free) >= q:
            # Removed agents cannot create new eligible groups at an earlier ball.
            candidates = sorted({(m.dist[i][y], y) for i in free for y in m.sites})
            for r, y in candidates:
                eligible = sorted(i for i in free if m.dist[i][y] <= r and 2 * r <= 3 * rho[i])
                for j in range(0, len(eligible) - q + 1, q):
                    group = frozenset(eligible[j:j + q])
                    radius, z = m.enclosure(group)
                    c = z if x is None else m.nearest(m.locations[x], m.sites)
                    self.groups[group] = (radius, z, c)
                    free = free - group
                if len(free) < q:
                    break
        old = self.sites
        delegates = frozenset(c for _, _, c in self.groups.values())
        self.sites = fill(m, delegates, old)
        cost = committee(m, self.sites, old, 1)
        self.stats["fixed_max"] = max(self.stats["fixed_max"], cost)
        self.audit(rho)

    def audit(self, rho):
        m, agents, q = self.m, self.agents, self.q
        # Independently compute minima over literal subsets on small states.
        if len(agents) <= 16 and q <= 3:
            exact = {}
            for group in combinations(agents, q):
                r, _ = m.enclosure(group)
                for i in group:
                    exact[i] = min(r, exact.get(i, r))
            check(rho == exact, "rho")
        used = set()
        for g, (r, y, c) in self.groups.items():
            check(g <= agents and len(g) == q and used.isdisjoint(g), "group structure")
            check((r, y) == m.enclosure(g) and 2 * r <= 3 * min(rho[i] for i in g),
                  "group qualification")
            check(c in self.sites and m.d[y][c] <= 8 * r, "delegate")
            used.update(g)
        free = agents - used
        if len(free) >= q:
            # A group exists iff q closed intervals [2*distance, 3*rho]
            # overlap at some site. Process starts before ends on ties.
            for y in m.sites:
                events = []
                for i in free:
                    lo, hi = 2 * m.dist[i][y], 3 * rho[i]
                    if lo <= hi:
                        events.extend(((lo, -1), (hi, 1)))
                depth = 0
                for _, delta in sorted(events):
                    depth -= delta
                    check(depth < q, "nonmaximal")
        for i, r in rho.items():
            check(min(m.dist[i][c] for c in self.sites) <= 16 * r, "agent factor 16")
        balls(m, agents, self.sites, q, 21, self.stats)


class Plan:
    def __init__(self, m, agents, stats):
        self.m, self.stats, self.age = m, stats, 0
        self.start = self.agents = agents
        self.q = q = max(1, ceil_div(len(agents) - 2 * m.L, m.k))
        stats[f"q{q}"] += 1
        count = max(0, len(agents) + 2 * m.L - m.k * q)
        check(count * (q + 1) <= len(agents), "batch capacity")
        pool = set(agents)
        self.batches = []
        for _ in range(count):
            x = min(pool)
            pool.remove(x)
            others = sorted(pool, key=lambda i: (m.dist[x][m.locations[i]], i))
            batch = (x, *others[:q])
            pool.difference_update(batch)
            self.batches.append(batch)
        self.intact = list(self.batches)
        self.deleted = set()
        self.omitted = self.choose()
        self.fixed = Fixed(m, agents - self.omitted, q, stats)
        self.audit(None)

    def choose(self):
        s = max(0, len(self.agents) - self.m.k * self.q)
        return frozenset(batch[0] for batch in self.intact[:s])

    def step(self, agents, x):
        old = self.fixed.sites
        before = self.omitted
        self.age += 1
        check(self.agents ^ agents == {x}, "plan update")
        self.agents = agents
        if x not in agents:
            self.deleted.add(x)
            for batch in self.intact:
                if x in batch:
                    self.intact.remove(batch)
                    if batch[0] in before:
                        self.stats["spoiled_selected"] += 1
                    break
        self.omitted = self.choose()
        if x in agents:
            check(before <= self.omitted and len(self.omitted - before) <= 1, "leader addition")
        else:
            check(self.omitted <= before and len(before - self.omitted) <= 1, "leader removal")
        target = agents - self.omitted
        lost, added = self.fixed.agents - target, target - self.fixed.agents
        check(len(lost) <= 1 and len(added) <= 1, "retained changes")
        for i in lost:
            self.fixed.rebuild(self.fixed.agents - {i}, i)
        for i in added:
            self.fixed.rebuild(self.fixed.agents | {i}, i)
        self.audit(old)

    def audit(self, old):
        m, q, n = self.m, self.q, len(self.agents)
        n0 = len(self.start)
        check(q == max(1, (n0 - 2 * m.L + m.k - 1) // m.k) and
              len(self.batches) == max(0, n0 + 2 * m.L - m.k * q), "plan initialization")
        check(0 <= self.age <= 2 * m.L and abs(n - len(self.start)) <= self.age, "plan age")
        h = ceil_div(n, m.k)
        check(not n or h >= q, "quota floor")
        unused = set(self.start)
        leaders = []
        for batch in self.batches:
            x, *others = batch
            check(len(set(batch)) == q + 1 and unused.issuperset(batch), "batch disjointness")
            unused.difference_update(batch)
            r = max(m.dist[x][m.locations[i]] for i in others)
            check(all(m.dist[x][m.locations[i]] >= r for i in unused), "companions")
            if self.deleted.isdisjoint(batch):
                check(self.agents.issuperset(batch), "intact batch")
                leaders.append(x)
        check([b[0] for b in self.intact] == leaders, "spoiled batch reused")
        s = max(0, n - m.k * q)
        check(len(leaders) >= s and self.omitted == frozenset(leaders[:s]), "leader prefix")
        check(self.fixed.agents == self.agents - self.omitted and
              len(self.fixed.agents) == min(n, m.k * q), "retained population")
        cost = committee(m, self.fixed.sites, old, 2)
        self.stats["plan_max"] = max(self.stats["plan_max"], cost)
        balls(m, self.agents, self.fixed.sites, h, 63, self.stats, self.fixed.agents, q)


class Switch:
    def __init__(self, m, a, b, stats):
        self.m, self.stats = m, stats
        self.a0 = self.a = self.output = a
        self.u = self.b = b
        self.parent = {v: m.nearest(v, a) for v in b}
        self.reserved = {}
        self.age = 0
        self.audit()

    def step(self, a, b):
        m = self.m
        committee(m, a, self.a, 2)
        committee(m, b, self.b, 2)
        self.age += 1
        old_u, old_out = self.u, self.output
        self.u = old_u & b
        self.stats["inactive_losses"] += len(old_u - b)
        for source, dest in list(self.reserved.items()):
            if source not in a or dest not in b:
                del self.reserved[source]
                if source not in a:
                    self.stats["source_losses"] += 1
                elif self.u:
                    self.stats["reserved_losses"] += 1
        missing = sorted(a - self.a0 - self.reserved.keys())
        if self.u:
            check(len(missing) <= 4, "repair count")
        for source in missing:
            if not self.u:
                break
            dest = m.nearest(source, self.u)
            self.reserved[source] = dest
            self.u = self.u - {dest}
            self.stats["reservations"] += 1
        scheduled = sorted(self.u)[:ceil_div(m.k, m.L)]
        self.u = self.u.difference(scheduled)
        self.a, self.b = a, b
        required = (b - self.u) | {self.parent[v] for v in self.u}
        self.output = fill(m, required, old_out)
        check(self.u <= old_u and len(self.u) <= max(0, len(old_u) - ceil_div(m.k, m.L)),
              "activation progress")
        check(self.output - old_out == required - old_out, "avoidable recourse")
        committee(m, self.output, old_out, 15)
        self.audit()
        return self.output

    def audit(self):
        m = self.m
        check(self.age <= m.L and self.u <= self.b, "inactive set")
        active = self.b - self.u
        check(active <= self.output, "active coverage")
        for v in self.u:
            p = self.parent[v]
            check(p in self.a0 and p in self.output and
                  m.d[v][p] == min(m.d[v][a] for a in self.a0), "parent")
        if self.u:
            check(self.reserved.keys() == self.a - self.a0, "reservation domain")
            check(len(set(self.reserved.values())) == len(self.reserved), "reservation collision")
            for a, b in self.reserved.items():
                check(b in active and all(m.d[a][b] <= m.d[a][v] for v in self.u),
                      "reservation distance")
        if self.age == m.L:
            check(not self.u and self.output == self.b, "switch endpoint")


class Dynamic:
    def __init__(self, m, initial):
        self.m, self.stats = m, Counter()
        self.time = 0
        self.agents = frozenset(initial)
        check(self.agents <= m.ids and all(type(i) is int for i in self.agents), "initial IDs")
        self.switch = None
        if m.L:
            self.a = Plan(m, self.agents, self.stats)
            self.output = self.a.fixed.sites
        else:
            self.output = self.direct()
        self.audit(None)

    def direct(self):
        q = max(1, ceil_div(len(self.agents), self.m.k))
        return Fixed(self.m, self.agents, q, self.stats).sites

    def step(self, op, i):
        m, old = self.m, self.output
        check(type(i) is int and i in m.ids and op in ("+", "-") and
              (i in self.agents) == (op == "-"), "invalid update")
        prev_h = ceil_div(len(self.agents), m.k)
        self.agents = self.agents ^ {i}
        self.time += 1
        self.stats[op] += 1
        if not m.L:
            self.output = self.direct()
        else:
            self.a.step(self.agents, i)
            if self.switch is None:
                self.output = self.a.fixed.sites
            else:
                self.b.step(self.agents, i)
                self.output = self.switch.step(self.a.fixed.sites, self.b.fixed.sites)
            if self.time % m.L == 0:
                if self.switch is not None:
                    check(self.a.age == 2 * m.L and self.switch.age == m.L, "epoch length")
                    self.a = self.b
                    self.stats["closures"] += 1
                check(self.a.age == m.L and self.output == self.a.fixed.sites, "handoff")
                self.b = Plan(m, self.agents, self.stats)
                if self.b.q < self.a.q:
                    self.stats["plan_quota_drops"] += 1
                self.switch = Switch(m, self.output, self.b.fixed.sites, self.stats)
            if ceil_div(len(self.agents), m.k) < prev_h and prev_h > 1:
                if self.time % m.L == 0:
                    self.stats["drop_on_boundary"] += 1
                if self.time > m.L and self.time % m.L == 1:
                    self.stats["drop_after_boundary"] += 1
        self.audit(old)
        return self.output

    def audit(self, old):
        m, agents = self.m, self.agents
        cost = committee(m, self.output, old, min(15, m.k))
        self.stats["max"] = max(self.stats["max"], cost)
        if not agents:
            self.stats["empty"] += 1
        h = ceil_div(len(agents), m.k)
        balls(m, agents, self.output, h, 189, self.stats)
        fairness(m, agents, self.output, h)


def replay(metric, initial_ids, updates):
    """Run the actual online updates. Return counters, including peak recourse."""
    initial = tuple(initial_ids)
    check(len(set(initial)) == len(initial), "duplicate initial ID")
    run = Dynamic(metric, initial)
    for t, (op, i) in enumerate(updates, 1):
        try:
            run.step(op, i)
        except Violation as error:
            raise Violation(f"step {t}, {op}{i}: {error}") from error
    return run.stats


def path(k, size, locations=None):
    return Metric(size, [(i, i + 1, 1) for i in range(size - 1)], range(size),
                  range(size) if locations is None else locations, k)


def cases():
    yield "empty", path(1, 4), [], [("+", 2), ("+", 1), ("-", 2), ("-", 1)]
    yield "small triples", path(4, 13), range(10), [("-", 1), ("+", 12), ("-", 3)]
    yield "direct", path(11, 26), range(24), [("-", i) for i in range(24)]
    yield "empty epochs", path(12, 14), [], [("+", 1), ("-", 1)] * 4
    # Two omitted leaders at 1 and 3. Their companions at 0 and 4 lie
    # outside the radius-one ball centered at 2.
    yield "expansion", path(12, 19, [1, 0, 3, 4, *range(6, 19)]), range(14), [
        ("-", 1), ("+", 1), ("-", 2), ("-", 0), ("+", 15), ("-", 15)]
    # First plan packs eight disjoint pairs into all sixteen initial IDs.
    for n in (16, 17, 29):
        yield f"descent {n}", path(12, 32), range(n), [
            ("-", i) for i in range(n - 10)] + [("+", i) for i in range(5)]
    # A new source at 36 reserves 35. Deleting 35 while 36 remains
    # forces a repair. Later the source itself leaves before handoff.
    yield "reservation", path(36, 39), range(36), [
        ("-", 35), ("+", 35), ("-", 35), ("+", 35),
        ("+", 36), ("-", 35), ("+", 35), ("-", 36)]
    # The first deletion refills one pair at 11 and restores an omitted
    # leader at 32, forming a second pair. Both new delegates are needed.
    locations = [32, 11, 10, 13, 30, 31, 32] + [v for v in range(40, 49) for _ in range(2)]
    yield "two changes", path(12, 49, locations), range(25), [("-", 1)]
    # A star with an infeasible hub. Every pair admits site 0 as a
    # minimizer. The q=1 plan needs entirely different sites from q=2.
    star = Metric(82, [(81, i, 1) for i in range(81)], range(81), range(36, 81), 36)
    yield "large switch", star, range(45), [("-", i) for i in range(44, 36, -1)]
    # Fixed centers need not be feasible at every agent location. Include
    # non-tree shortcuts, duplicate locations, ties and very large weights.
    for seed, k, n in [(21, 13, 14), (37, 19, 35), (41, 12, 33)]:
        rng = Random(seed)
        order = 35
        scale = (1 << 65) + 3 if seed == 41 else 1
        edges = [(i, rng.randrange(i), rng.randint(1, 18) * scale) for i in range(1, order)]
        for _ in range(54):
            u, v = rng.sample(range(order), 2)
            edges.append((u, v, rng.randint(1, 23) * scale))
        vertices = list(range(order))
        rng.shuffle(vertices)
        m = Metric(order, edges, vertices[:k + 7],
                   [rng.randrange(order) for _ in range(n + 14)], k)
        live = set(range(n))
        updates = []
        for _ in range(24):
            add = len(live) < n - 3 or (len(live) < n + 5 and rng.randrange(2))
            i = rng.choice(sorted(m.ids - live if add else live))
            updates.append(("+" if add else "-", i))
            live ^= {i}
        yield f"graph {seed}", m, range(n), updates


def controls():
    """Each intentional defect must trigger its specific detector."""
    caught = []

    def reject(expected, test):
        try:
            test()
        except Violation as error:
            if not str(error).startswith(expected):
                raise
            caught.append(expected)
        else:
            raise Violation(f"undetected defect: {expected}")

    check(qualified({0, 1}, 3, {0: 2, 1: 8}), "qualification equality")
    check(not qualified({0, 1}, 4, {0: 2, 1: 8}), "qualification excess")
    check(not qualified({0, 1}, 2, {0: 1, 1: 8}), "half-integer threshold")

    m = path(2, 5, [0, 0, 4])
    agents, wrong = frozenset(range(3)), frozenset((3, 4))
    reject("PF190", lambda: fairness(m, agents, wrong, 2))
    reject("ball 189", lambda: balls(m, agents, wrong, 2, 189, Counter()))
    fixed = Fixed(m, agents, 2, Counter())
    fixed.groups.clear()
    reject("nonmaximal", lambda: fixed.audit(radii(m, agents, 2)))

    # Equality must pass, a one-unit excess must fail, even away from zero.
    m = Metric(4, [(0, 1, 1), (1, 2, 189), (2, 3, 1)], [1, 2, 3], [0], 1)
    fairness(m, {0}, {2}, 1)
    balls(m, {0}, {2}, 1, 189, Counter())
    reject("PF190", lambda: fairness(m, {0}, {3}, 1))
    reject("ball 189", lambda: balls(m, {0}, {3}, 1, 189, Counter()))

    m = path(16, 32)
    old, new = frozenset(range(16)), frozenset(range(16, 32))
    reject("recourse", lambda: committee(m, new, old, 15))
    reject("committee size", lambda: committee(m, old - {0}))

    m = path(12, 16)
    plan = Plan(m, frozenset(range(16)), Counter())
    spoiled = plan.intact[0]
    plan.step(plan.agents - {1}, 1)
    plan.step(plan.agents | {1}, 1)
    plan.intact.insert(0, spoiled)
    reject("spoiled batch reused", lambda: plan.audit(None))

    run = Dynamic(path(36, 39), range(36))
    for op, i in [("-", 35), ("+", 35)] * 2 + [("+", 36), ("-", 35)]:
        run.step(op, i)
    sw = run.switch
    check(36 in sw.reserved and 35 not in sw.b and sw.u, "repair fixture")
    sw.reserved[36] = 35
    reject("reservation distance", sw.audit)
    return len(caught)


def main():
    total = Counter()
    peak = 0
    for name, metric, initial, updates in cases():
        stats = replay(metric, initial, updates)
        print(f"{name:16} updates={len(updates):2}  max recourse={stats['max']:2}")
        total.update(stats)
        peak = max(peak, stats["max"])
        if name == "reservation":
            check(stats["reserved_losses"] and stats["source_losses"] and stats["closures"],
                  "incomplete reservation fixture")
        if name == "large switch":
            check(stats["max"] >= 10, "large switch not exercised")
        if name == "two changes":
            check(stats["plan_max"] == 2, "double change not exercised")
    for event in ("q1", "q2", "q3", "empty", "zero", "closures", "expanded",
                  "spoiled_selected", "plan_quota_drops", "drop_on_boundary",
                  "drop_after_boundary", "inactive_losses", "reserved_losses", "source_losses"):
        check(total[event] > 0, f"missing test coverage: {event}")
    count = controls()
    print(f"PASS  insertions={total['+']}  deletions={total['-']}  peak={peak}  "
          f"closures={total['closures']}  reserved losses={total['reserved_losses']}  "
          f"defects caught={count}")
    print("Closed balls tested:", *(f"D={d}: {total[f'balls_{d}']}" for d in (21, 63, 189)))


if __name__ == "__main__":
    main()
