#!/usr/bin/env python3
"""Finite exact checks for incremental proportional fairness with one exchange.

Run python3 -B verify.py or python3 -BO verify.py.  Use --trace NAME for
JSON lines describing the input and each intermediate physical/path cover.
Names include split, growth, extra, bypass, reroute, ties, zero, remote,
cycle and random-0. With --trace - read a single input JSON object from stdin
(keys d, feasible, k, arrivals, as in the first line of a generated trace).
All indices are zero-based. Agent identities are arrival indices, so repeated
locations still count separately. Only the Python 3.10+ standard library is used.
"""
import argparse
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
import itertools
import json
import random
import sys


def check(ok, message):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Ball:
    birth: int
    q: int
    z: int
    s: int
    mask: int


@dataclass(frozen=True)
class Vertex:
    z: int
    s: int
    mask: int


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def metric_check(d, sites, k):
    m = len(d)
    check(type(k) is int and 1 <= k <= len(set(sites)) == len(sites), "site count")
    check(all(type(z) is int and 0 <= z < m for z in sites), "site range")
    check(all(len(row) == m for row in d), "matrix shape")
    for i, row in enumerate(d):
        for j, x in enumerate(row):
            check(type(x) is int and x >= 0 and (x == 0) == (i == j), "metric identity")
            check(x == d[j][i], "symmetry")
            check(all(x <= row[t] + d[t][j] for t in range(m)), "triangle")


def arc(d, v, a, b):
    factor = {('A', 'B'): 4, ('A', 'C'): 5, ('B', 'C'): 3}.get((a[0], b[0]))
    return (factor is not None and 8 * v[a].s <= v[b].s
            and d[v[a].z][v[b].z] <= factor * v[b].s)


def site_check(d, v, paths):
    for path, site in paths:
        for i, key in enumerate(path):
            bound = (6 if i else 7) if key[0] == 'C' else 8
            check(d[site][v[key].z] <= bound * v[key].s, "path distance")


def exchange_check(old, new, k, allowed):
    check(len(old) == len(new) == k, "physical cardinality")
    check(len(new - old) == len(old - new) <= allowed, "exchange budget")


def augment(nodes, edges, match, stats):
    """Augment a partial matching. Return an independent set from a dual cover."""
    while True:
        left = set(nodes) - match.keys()
        todo = deque(sorted(left))
        inv = {b: a for a, b in match.items()}
        pred = {}
        while todo:
            a = todo.popleft()
            for b in sorted(edges[a]):
                if b in pred:
                    continue
                pred[b] = a
                if b not in inv:
                    break
                left.add(inv[b])
                todo.append(inv[b])
            else:
                continue
            length = 0
            while b is not None:
                a = pred[b]
                match[a], b = b, match.get(a)
                length += 1
            stats['augments'] += 1
            stats['reroutes'] += length > 1
            check(set(inv) < set(match.values()), "lost matched right")
            break
        else:
            # (L minus reachable left) union (reachable right)
            cover_l, cover_r = set(nodes) - left, set(pred)
            check(len(cover_l) + len(cover_r) == len(match), "dual cardinality")
            check(all(a in cover_l or b in cover_r for a in nodes for b in edges[a]),
                  "uncovered edge")
            return left - cover_r


def capacity(v, independent, n, h, count, k):
    check(len(independent) >= count, "independent set size")
    unit = max((x.mask.bit_count() for key, x in v.items() if key[0] == 'C'), default=1)
    load = [0] * n
    for key in sorted(independent):
        ids = list(members(v[key].mask))
        check(len(ids) >= h, "short support")
        if key[0] == 'C':
            check(unit % len(ids) == 0, "fraction denominator")
            for i in ids:
                load[i] += h * (unit // len(ids))
        else:
            for i in ids[:h]:
                load[i] += unit
    check(sum(load) == unit * h * len(independent) and max(load, default=0) <= unit,
          "capacity charge")
    check(h * count <= n and count <= k, "path capacity")


def physical_cover(d, v, inherited, old, k, n, h, insert, stats):
    """inherited includes the one possible fresh path on insertion."""
    site_check(d, v, inherited)
    nodes = sorted(v)
    check(sorted(a for path, _ in inherited for a in path) == nodes, "partial paths")
    starts = {path[0]: site for path, site in inherited}
    match = {a: b for path, _ in inherited for a, b in zip(path, path[1:])}
    edges = {a: set() for a in nodes}
    for a, b in match.items():
        check(arc(d, v, a, b), "inherited arc")
        edges[a].add(b)
        stats['extra_edges'] += not (v[a].mask & v[b].mask)
    for a, b in itertools.combinations(nodes, 2):
        if not v[a].mask & v[b].mask:
            continue
        if a[0] == b[0]:
            check(a[0] == 'C', "same layer overlap")
            stats['C_overlap'] += 1
        else:
            check(arc(d, v, a, b) and d[v[a].z][v[b].z] <= 4 * v[b].s,
                  "overlap arc")
            edges[a].add(b)
    independent = augment(nodes, edges, match, stats)
    if len(nodes) <= 10:
        # Independently enumerate attainable sets of matched right copies.
        poss = {0}
        for a in nodes:
            bits = [1 << nodes.index(t) for t in edges[a]]
            poss |= {m | bit for m in poss for bit in bits if not m & bit}
        check(max(m.bit_count() for m in poss) == len(match), "matching optimum")
        stats['matching_crosschecks'] += 1
    paths = []
    for a in sorted(set(nodes) - set(match.values())):
        check(a in starts, "new path start")
        path = [a]
        while path[-1] in match:
            path.append(match[path[-1]])
        paths.append((path, starts[a]))
    check(sorted(a for path, _ in paths for a in path) == nodes, "final paths")
    check(len(paths) == len(nodes) - len(match), "matching identity")
    capacity(v, independent, n, h, len(paths), k)
    site_check(d, v, paths)
    required = {site for _, site in paths}
    new = required.union(sorted(old - required)[:k - len(required)])
    exchange_check(old, new, k, int(insert))
    stats['swaps'] += len(new - old)
    stats['tight'] += len(paths) == k
    return paths, new


def coverage(near, y, radii, h, distances):
    if len(radii) >= h:
        check(near[y] <= 51602 * radii[h - 1], "all-ball coverage")
    check(sum(nx > 51603 * dy for nx, dy in distances) < h, "PF")


class Run:
    def __init__(self, d, sites, k, stats, trace=False):
        metric_check(d, sites, k)
        self.d, self.f, self.k = d, sorted(sites), k
        self.stats, self.trace = stats, trace
        self.x, self.paths, self.v = [], [], {}
        self.open = set(self.f[:k])
        self.h = self.b = 1
        self.net = defaultdict(dict)  # q -> birth -> Ball
        self.succ = {}
        self.demands = set()
        self.owners = {}  # base Ball -> set of demands
        self.hidden = {}  # B record -> C evidence
        self.aside = {}   # demand -> (old B, its evidence)
        self.supp = {}    # demand -> underlying record

    def choices(self, j):
        # One optimal support per cardinality, required to include arrival j.
        best = {}
        for z in self.f:
            row = self.d[z]
            s, mask = row[self.x[j]], 1 << j
            for m, i in enumerate([j] + sorted(range(j), key=lambda i: row[self.x[i]]), 1):
                s = max(s, row[self.x[i]])
                mask |= 1 << i
                if m not in best or s < best[m].s:
                    best[m] = Ball(j, m, z, s, mask)
        return best

    def virtual(self, best):
        q = 1
        while q <= len(self.x):
            a = best[q]
            net = self.net[q]
            overlap = [t for t in net.values() if t.mask & a.mask]
            if not any(t.s <= 2 * a.s for t in overlap):
                for t in overlap:
                    check(2 * a.s < t.s and self.d[t.z][a.z] <= t.s + a.s,
                          "successor step")
                    del net[t.birth]
                    self.succ[t] = a
                    self.stats['discarded'] += 1
                net[a.birth] = a
            else:
                self.stats['blocked'] += 1
            q *= 2

    def upper(self):
        groups = defaultdict(list)
        for q, net in self.net.items():
            if q >= 4 * self.b:
                for t in net.values():
                    groups[t.birth].append(t)
        self.c = {}
        for j, group in groups.items():
            group.sort(key=lambda t: t.q)
            check(all(a.s <= b.s for a, b in zip(group, group[1:])), "birth radii")
            self.c[j] = group[0]
            self.stats['multi_C'] += len(group) > 1
        self.mid = self.net[2 * self.b]
        self.hidden = {t: e for t, e in self.hidden.items() if self.mid.get(t.birth) == t}
        for t in self.mid.values():
            if t not in self.hidden:
                for j, e in self.c.items():
                    if e.s <= 8 * t.s and self.d[t.z][self.x[j]] <= 20 * t.s:
                        self.hidden[t] = e
                        self.stats['hide_B'] += 1
                        break

    def assign(self, fresh, base):
        overlap = [t for t in self.owners if t.mask & base.mask]
        for t in overlap:
            if t.s <= 2 * base.s:
                self.owners[t].update(fresh)
                self.stats['A_block'] += 1
                return
        for t in overlap:
            fresh.update(self.owners.pop(t))
            self.stats['A_transfer'] += 1
        self.owners[base] = fresh

    def suppress(self):
        evidence = [(t.z, t) for t in self.mid.values()]
        evidence.extend((self.x[j], t) for j, t in self.c.items())
        for a, owned in list(self.owners.items()):
            for r in list(owned):
                check(a.s <= 2 * r.s and self.d[a.z][r.z] <= 20 * r.s, "A assignment")
                for z, t in evidence:
                    if t.s <= 400 * r.s and self.d[r.z][z] <= 400 * r.s:
                        self.supp[r] = t
                        owned.remove(r)
                        self.stats['hide_A'] += 1
                        self.stats['via_hidden_B'] += t in self.hidden
                        break
            if not owned:
                del self.owners[a]

    def quota(self, h):
        self.h = h
        self.demands = {r for r in self.demands if r.q >= h}
        epoch = h == 2 * self.b
        if epoch:
            self.b *= 2
            prev = self.hidden
            self.owners, self.aside, self.supp, self.hidden = {}, {}, {}, {}
            self.upper()
            for r in sorted(self.demands, key=lambda a: (a.birth, a.q)):
                t = next((a for a in self.net[self.b].values()
                          if a.s <= 2 * r.s and self.d[r.z][a.z] <= 12 * r.s), None)
                check(t is not None, "epoch net witness")
                if t in prev:
                    self.aside[r] = (t, prev[t])
                    self.stats['set_aside'] += 1
                else:
                    self.owners.setdefault(t, set()).add(r)
            self.suppress()
        else:
            for a in list(self.owners):
                self.owners[a] &= self.demands
                if not self.owners[a]:
                    del self.owners[a]
            for table in (self.aside, self.supp):
                for r in list(table):
                    if r.q < h:
                        del table[r]
        self.update('epoch' if epoch else 'quota')

    def insert(self, x):
        check(type(x) is int and 0 <= x < len(self.d), "agent range")
        j = len(self.x)
        old = self.open.copy()
        h = j // self.k + 1
        if h != self.h:
            self.quota(h)
        self.x.append(x)
        best = self.choices(j)
        if j < 8:
            # Brute force every subset ending here and every feasible site.
            # This also covers representatives below the current quota.
            opt = {}
            for prefix in range(1 << j):
                mask = prefix | (1 << j)
                m = mask.bit_count()
                radius = min(max(self.d[z][self.x[i]] for i in members(mask)) for z in self.f)
                opt[m] = min(opt.get(m, radius), radius)
                self.stats['subset_crosschecks'] += 1
            check({m: t.s for m, t in best.items()} == opt, "minimum radius")
        for m, t in best.items():
            check(t.mask.bit_length() == j + 1 and t.mask.bit_count() == m
                  and t.z in self.f and max(self.d[t.z][self.x[i]] for i in members(t.mask)) == t.s,
                  "representative support")
        self.virtual(best)
        self.upper()
        fresh = {r for m, r in best.items() if m >= h}
        self.demands.update(fresh)
        self.assign(fresh, best[h])
        self.suppress()
        self.update('insert')
        exchange_check(old, self.open, self.k, 1)

    def update(self, phase):
        n = len(self.x)
        v = {('C', j): Vertex(self.x[j], t.s, t.mask) for j, t in self.c.items()}
        v.update({('B', j): Vertex(t.z, t.s, t.mask)
                  for j, t in self.mid.items() if t not in self.hidden})
        used, base_mask, listed = set(), 0, 0
        for a, owned in self.owners.items():
            check(a.q >= self.b and not (a.mask & base_mask), "base disjointness")
            base_mask |= a.mask
            used.update(owned)
            listed += len(owned)
            chosen = min(owned, key=lambda t: (t.birth, t.q))
            v['A', a.birth] = Vertex(a.z, a.s, chosen.mask)
        check(listed + len(self.supp) + len(self.aside) == len(self.demands)
              and used.union(self.supp, self.aside) == self.demands, "demand partition")
        expected = {(j, m) for j in range(n) for m in range(self.h, j + 2)}
        check(len(self.demands) == len(expected)
              and {(r.birth, r.q) for r in self.demands} == expected, "demand index")
        partial = []
        for old, site in self.paths:
            path = []
            for key in old:
                layer, j = key
                if phase == 'epoch':
                    if layer == 'B' and ('A', j) in v:
                        a = v['A', j]
                        check((a.z, a.s) == (self.v[key].z, self.v[key].s), "B to A")
                        path.append(('A', j))
                        self.stats['B_to_A'] += 1
                    if layer == 'C':
                        if ('B', j) in v:
                            t = v['B', j]
                            check(t.s == self.v[key].s and self.d[t.z][self.v[key].z] <= t.s,
                                  "C to B geometry")
                            path.append(('B', j))
                            self.stats['C_to_B'] += 1
                            self.stats['split'] += ('C', j) in v
                        if ('C', j) in v:
                            t = v['C', j]
                            check(t.s >= self.v[key].s and t.z == self.v[key].z, "C to C geometry")
                            path.append(('C', j))
                            self.stats['persist_C'] += 1
                elif key in v:
                    a, t = self.v[key], v[key]
                    check(a.z == t.z and (a.s == t.s or layer == 'C' and a.s < t.s),
                          "survival geometry")
                    self.stats['C_growth'] += a.s < t.s
                    path.append(key)
            if path:
                partial.append((path, site))
                self.stats['bypass'] += len(old) == 3 and [a for a, _ in path] == ['A', 'C'] and phase != 'epoch'
                if phase == 'epoch':
                    self.stats['epoch_' + ''.join(a for a, _ in path)] += 1
        if phase == 'insert':
            born = sorted(v.keys() - self.v.keys())
            check(all(j == n - 1 for _, j in born), "reactivation")
            if born:
                x = self.x[-1]
                site = min(self.f, key=lambda z: self.d[x][z])
                check(all(self.d[site][v[key].z] <= 2 * v[key].s for key in born),
                      "fresh distance")
                partial.append((born, site))
                self.stats['fresh_' + ''.join(a for a, _ in born)] += 1
        # Before insertion, h * old_paths <= n - 1 < h*k. Each old
        # path yields at most one path, and there is at most one fresh path.
        if phase == 'insert':
            check(len(self.paths) * self.h <= n - 1 < self.k * self.h, "old path capacity")
        check(len(partial) <= self.k, "partial path capacity")
        prev = self.open
        self.paths, self.open = physical_cover(self.d, v, partial, self.open, self.k,
                                               n, self.h, phase == 'insert', self.stats)
        self.v = v
        self.stats[phase] += 1
        self.audit()
        if self.trace:
            def label(a):
                return a[0] + str(a[1])
            def show(paths):
                return [{'path': list(map(label, p)), 'site': z} for p, z in paths]
            print(json.dumps(dict(phase=phase, n=n, h=self.h, b=self.b,
                                  vertices={label(a): [t.z, t.s, list(members(t.mask))]
                                            for a, t in sorted(v.items())},
                                  initial=show(partial), paths=show(self.paths),
                                  opened=sorted(self.open - prev), closed=sorted(prev - self.open),
                                  sites=sorted(self.open), hidden_B=sorted(t.birth for t in self.hidden),
                                  suppressed=len(self.supp), aside=len(self.aside))))

    def audit(self):
        d, n, h, b = self.d, len(self.x), self.h, self.b
        check(self.open <= set(self.f) and b <= h < 2 * b, "state")
        near = [min(row[z] for z in self.open) for row in d]
        for q, net in self.net.items():
            occupied = 0
            for t in net.values():
                check(t.q == q and t.mask.bit_count() == q and not (occupied & t.mask),
                      "virtual supports")
                occupied |= t.mask
                check(t.mask.bit_length() == t.birth + 1 and
                      all(d[t.z][self.x[i]] <= t.s for i in members(t.mask)), "virtual ball")
                if q >= 2 * b:
                    check(near[t.z] <= (9 if q >= 4 * b else 124) * t.s, "upper coverage")
        for first in self.succ:
            t = first
            while t in self.succ:
                t = self.succ[t]
            check(self.net[first.q].get(t.birth) == t and t.s <= first.s and
                  d[t.z][first.z] <= 3 * first.s, "successor chain")
            if first.q >= 2 * b:
                check(near[first.z] <= 127 * first.s, "historical coverage")
        def recorded(t):
            return t in self.succ or self.net[t.q].get(t.birth) == t

        for t in self.mid.values():
            if t not in self.hidden:
                check(all(e.s > 8 * t.s or d[t.z][self.x[j]] > 20 * t.s
                          for j, e in self.c.items()), "missed B suppression")
        for t, e in self.hidden.items():
            check(recorded(e) and e.q >= 4 * b and e.s <= 8 * t.s and d[e.z][t.z] <= 20 * t.s + e.s,
                  "B evidence")
            self.stats['stale_B'] += e in self.succ
        for r, (t, e) in self.aside.items():
            check(recorded(t) and recorded(e) and t.q == b and t.s <= 2 * r.s and d[r.z][t.z] <= 12 * r.s and
                  e.q >= 2 * b and e.s <= 8 * t.s and d[e.z][t.z] <= 20 * t.s + e.s
                  and near[r.z] <= 2100 * r.s, "set-aside evidence")
        for r, e in self.supp.items():
            check(recorded(e) and e.q >= 2 * b and e.s <= 400 * r.s and d[e.z][r.z] <= 400 * r.s + e.s
                  and near[r.z] <= 51600 * r.s, "A evidence")
            self.stats['stale_A'] += e in self.succ
        blockers = [(t.s, t.z) for t in self.mid.values()]
        blockers += [(e.s, self.x[j]) for j, e in self.c.items()]
        for owned in self.owners.values():
            for r in owned:
                check(near[r.z] <= 36 * r.s, "active coverage")
                check(all(max(s, d[r.z][z]) > 400 * r.s for s, z in blockers),
                      "missed A suppression")
        # For each site, the q-th closest distance is the smallest relevant
        # radius. All larger radii relax both required bounds. PF is tested
        # separately by counting strict violators, even for radius zero.
        for y in self.f:
            radii = sorted(d[y][x] for x in self.x)
            for q, net in self.net.items():
                if q <= n:
                    r = radii[q - 1]
                    check(any(t.s <= 2 * r and d[t.z][y] <= 12 * r for t in net.values()),
                          "dyadic coverage")
            coverage(near, y, radii, h, ((near[x], d[x][y]) for x in self.x))
            self.stats['site_checks'] += 1


def line(points):
    return [[abs(a - b) for b in points] for a in points]


def ultrametric(m):
    return [[0 if i == j else 32 ** ((i ^ j).bit_length() - 1)
             for j in range(m)] for i in range(m)]


def cases(seed, trials):
    # A single birth at the last old insertion realizes 2-, 4-, 8-records.
    # On doubling, its B becomes A, and its C splits into B and C.
    d = line([0, 1] + list(range(1000, 10000, 1000)))
    prefix = [2, 3, 4, 5, 0, 1, 1, 0]
    yield 'split', d, list(range(11)), 8, prefix + [3]
    # Two more zeros replace the 4-record before doubling. Its 8-sibling survives.
    yield 'growth', d, list(range(11)), 10, prefix + [0, 0, 3]
    # At n=6 the bypass A4 -> C3 has disjoint supports {4} and {0,1,2,3}.
    yield 'extra', line([0, 11, -10000, 20000, 30000, 40000, 50000, 10, -20000]), list(range(7)), 6, [8, 8, 8, 7, 0, 1, 3]
    yield 'bypass', ultrametric(10), [0, 1, 2, 3, 4, 5, 6, 8], 8, [8, 0, 3, 7, 0, 7, 2, 7, 5, 7, 4, 2, 2]
    yield 'reroute', ultrametric(8), [0, 1, 3, 4, 5, 7], 5, [6, 2, 2, 2, 4, 5, 7, 5]
    yield 'ties', line([0, 1, 2, 3, 4, 5]), [0, 2, 4], 2, [1, 3, 5, 1, 4, 0] * 4
    yield 'zero', [[0]], [0], 1, [0] * 34
    yield 'remote', line([0, 1, 100, 101, 10000, 10001, 10**8]), [0, 2, 4, 6], 3, [1, 3, 5, 6, 3, 3, 1, 5, 6] * 3
    yield 'cycle', [[min(abs(i-j), 9-abs(i-j)) for i in range(9)] for j in range(9)], [0, 1, 2, 6, 7], 4, [4, 8, 2, 0, 5, 6, 3, 7, 1] * 3
    rng = random.Random(seed)
    for a in range(trials):
        m = rng.randint(4, 15)
        if a % 4 == 0:
            d = line(sorted(rng.sample(range(100), m)))
        elif a % 4 == 1:
            xy = rng.sample(list(itertools.product(range(6), repeat=2)), m)
            d = [[abs(i-x) + abs(j-y) for x, y in xy] for i, j in xy]
        elif a % 4 == 2:
            d = ultrametric(m)
        else:
            d = [[0]]
            for i in range(1, m):
                parent, length = rng.randrange(i), rng.choice([1, 2, 12, 500, 10**6])
                row = [x + length for x in d[parent]]
                for j in range(i):
                    d[j].append(row[j])
                d.append(row + [0])
        f = sorted(rng.sample(range(m), rng.randint(2, m)))
        k = rng.randint(1, len(f))
        yield 'random-' + str(a), d, f, k, rng.choices(range(m), k=rng.randint(7, 24))


def controls():
    """Small hand-built path states, plus mutations that must be rejected."""
    stats = Counter()
    a, b, c = ('A', 0), ('B', 1), ('C', 2)
    # Tight sum of the A-B and B-C distance bounds.
    d = line([0, 32, 224])
    v = {a: Vertex(0, 1, 1), b: Vertex(1, 8, 2), c: Vertex(2, 64, 15)}
    check(arc(d, v, a, b) and arc(d, v, b, c), "control chain")
    physical_cover(d, {a: v[a], c: v[c]}, [([a, c], 0)], {0}, 1, 4, 1, False, stats)
    # Disjoint supports retain a geometric extra edge after a support change.
    physical_cover(d, {a: v[a], c: Vertex(2, 64, 30)}, [([a, c], 0)], {0}, 1, 5, 1, False, stats)
    check(stats['extra_edges'] == 1, "extra edge control")
    # Rematch a->b into a->c and a2->b. Only the old starts remain.
    a2 = ('A', 3)
    edges = {a: {b, c}, a2: {b}, b: set(), c: set()}
    match = {a: b}
    augment(sorted(edges), edges, match, stats)
    check(match == {a: c, a2: b} and stats['reroutes'] == 1, "control reroute")
    # Two C supports may overlap. h=3, b=2: load 3/8 + 3/16.
    cc = ('C', 3)
    capacity({c: Vertex(0, 0, 255), cc: Vertex(0, 0, 65535)}, {c, cc}, 16, 3, 2, 2)
    bad = Run(line([0, 1]), [0, 1], 1, Counter())
    bad.insert(1)
    bad.open = {0}
    no_b = Run(line(range(4)), list(range(4)), 4, Counter())
    for x in (0, 0, 0, 0):
        no_b.insert(x)
    check(no_b.hidden, "missing suppression control")
    no_b.hidden.clear()
    no_a = Run(line([0, 1]), [0, 1], 2, Counter())
    for x in (0, 0):
        no_a.insert(x)
    suppressed = next(iter(no_a.supp))
    no_a.owners[suppressed] = {suppressed}
    # Test the two comparison boundaries independently. Synthetic scalar
    # inputs here deliberately decouple the PF and all-ball inequalities.
    coverage([51602], 0, [1], 1, [(51603, 1)])
    coverage([0], 0, [0, 0], 2, [(1, 0), (0, 0)])
    tests = [
        ('all-ball coverage', lambda: coverage([51603], 0, [1], 1, [(0, 1)])),
        ('PF', lambda: coverage([0], 0, [1], 1, [(51604, 1)])),
        ('PF', lambda: coverage([0], 0, [0, 0], 2, [(1, 0), (1, 0)])),
        ('active coverage', bad.audit),
        ('missed B suppression', no_b.audit),
        ('missed A suppression', no_a.audit),
        ('exchange budget', lambda: exchange_check({0, 1}, {2, 3}, 2, 1)),
        ('exchange budget', lambda: exchange_check({0}, {1}, 1, 0)),
        ('physical cardinality', lambda: exchange_check({0, 1}, {1}, 2, 1)),
        ('path distance', lambda: site_check(line([0, 8]), {c: Vertex(1, 1, 15)}, [([c], 0)])),
        ('capacity charge', lambda: capacity({a: v[a], a2: v[a]}, {a, a2}, 2, 1, 2, 2)),
        ('path capacity', lambda: capacity({a: v[a], b: v[b]}, {a, b}, 2, 1, 2, 1)),
        ('inherited arc', lambda: physical_cover([[0]], {a: Vertex(0, 1, 1), b: Vertex(0, 7, 3)},
                                                [([a, b], 0)], {0}, 1, 2, 1, False, stats)),
        ('triangle', lambda: metric_check([[0, 1, 3], [1, 0, 1], [3, 1, 0]], [0], 1)),
    ]
    for expected, test in tests:
        try:
            test()
        except ValueError as e:
            check(str(e) == expected, f"unexpected rejection {e}")
        else:
            raise ValueError(f"accepted bad control: {expected}")
    return len(tests)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int, default=261210239)
    parser.add_argument('--trials', type=int, default=32, help='random streams in addition to nine fixed cases (default 32)')
    parser.add_argument('--trace', metavar='NAME')
    args = parser.parse_args()
    check(args.trials >= 0, "negative trials")
    stats = Counter()
    stats['rejected_controls'] = controls()
    streams = cases(args.seed, args.trials)
    if args.trace == '-':
        data = json.load(sys.stdin)
        streams = [('-', data['d'], data['feasible'], data['k'], data['arrivals'])]
    for name, d, f, k, xs in streams:
        if args.trace and name != args.trace:
            continue
        if args.trace:
            print(json.dumps(dict(name=name, d=d, feasible=f, k=k, arrivals=xs)))
        run = Run(d, f, k, stats, bool(args.trace))
        stats['streams'] += 1
        for j, x in enumerate(xs):
            try:
                run.insert(x)
            except Exception as error:
                raise RuntimeError(f"{name} k={k}, prefix={xs[:j+1]}") from error
    check(stats['streams'], "unknown trace")
    if not args.trace:
        for event in ('epoch_ABC', 'split', 'extra_edges', 'C_growth', 'bypass', 'reroutes', 'swaps',
                      'hide_A', 'hide_B', 'stale_A', 'stale_B', 'set_aside', 'C_overlap'):
            check(stats[event] > 0, f"untested event {event}")
    print(json.dumps(dict(result='PASS', counts=stats), sort_keys=True))


if __name__ == '__main__':
    main()
