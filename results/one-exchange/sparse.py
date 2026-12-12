"""Exact checks for SPARSE.md. Standard library. No floating point or assert."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from typing import NamedTuple

def check(claim, context):
    if not claim:
        raise ArithmeticError(context)


def levels(n):
    i = 1
    while i <= n:
        yield i
        i *= 2


def cases():
    # Exact line and tree metrics. Repeated votes are separate labels.
    rng = Random(740613)
    for points in ([0, 1, 5, 19, 1000, 2201, 30000],
                   [0, 1, 100000, 100001, 200001, 200005, 500000, 800002],
                   [0, 1, 101, 50000, 350000, 900000000, 900000001]):
        d = [[abs(i-j) for j in points] for i in points]
        for i in range(6):
            f = rng.sample(range(len(d)), rng.randrange(2, len(d)+1))
            voters = [rng.randrange(len(d)) for _ in range(23 + i)]
            yield d, f, voters, 1 + i % len(f)
    for i in range(8):
        d = [[0 if x == y else 31**((x^y).bit_length()-1) for x in range(12)]
             for y in range(12)]
        yield d, list(range(10)), [rng.randrange(12) for _ in range(34)], i+1
    # The middle site is unavailable and the two possible singleton radii
    # at that point differ by one part in 100000.
    yield [[0,100000,200001],[100000,0,100001],[200001,100001,0]], [0,2], [1]*12, 1


def constants():
    a, r, B, K, M, T = F(10001, 10000), F(6, 5), 11, F(77, 5), F(245, 2), F(11, 5)
    E, c = 1+(2+(1+K)*r)*a, 3+2*r
    check(K == 1+(B+1)*r and B*(r-1) == 1+r, "movement")
    check(K >= B >= 1+a, "service")
    check(1+(1+K)*r < M and c*E < M, "sparse/dense")
    check(2+(1+K)*r <= (B-1)*T, "higher contact far")
    check(1+2*T <= c, "higher contact close")
    check(2+(1+M)*a < 126 and c*E == F(1224837072, 10**7), "fairness")


class Group(NamedTuple):
    mask: int
    site: int
    radius: int


def run(metric, feasible, stream, k, mode, seed, stats):
    rng = Random(seed)
    d = [[10000*val for val in row] for row in metric]
    f = list(feasible)
    check(1 <= k <= len(set(f)) == len(f), "sites")
    check(all(d[i][i] == 0 and d[i][j] == d[j][i] and d[i][j] <= d[i][z]+d[z][j]
              for i, j, z in product(range(len(d)), repeat=3)), "metric")
    check(all(d[i][j] > 0 for i, j in combinations(range(len(d)), 2)), "separation")
    panel = set(rng.sample(f, k))
    b = h = 1
    bases = []
    packs = {q: [] for q in levels(len(stream))}
    demands = []
    prefix = []
    hidden = set()

    def ball(mask, slot):
        voters = [x for i, x in enumerate(prefix) if mask & (1 << i)]
        radii = {p: max(d[p][x] for x in voters) for p in f}
        least = min(radii.values())
        upper = least + least//10000
        z = rng.choice([p for p in f if radii[p] <= upper])
        stats["nonmin_centers"] += radii[z] != least
        radius = rng.choice([radii[z], upper])
        stats["slack"] += radius > least
        check(mask & slot, "new group")
        return Group(mask, z, radius)

    def generate(slot):
        n = len(prefix)
        if mode == "all":
            return [ball(slot | mask, slot) for mask in range(slot)]
        # Explicit sites. Compute one exact minimum for each group size.
        bags = [[] for _ in prefix]
        for p in f:
            order = list(range(n-1))
            rng.shuffle(order)
            mask, r = slot, d[p][prefix[-1]]
            bags[0].append(Group(mask, p, r))
            for m, i in enumerate(sorted(order, key=lambda i: d[p][prefix[i]]), 1):
                mask |= (1 << i)
                r = max(r, d[p][prefix[i]])
                bags[m].append(Group(mask, p, r))
        return [rng.choice([g for g in bag if g.radius == min(t.radius for t in bag)])
                for bag in bags]

    def update(pool, proposal, tag):
        hits = [z for z in pool if z.mask & proposal.mask]
        if any(5*z.radius <= 6*proposal.radius for z in hits):
            stats[tag+"_blocks"] += 1
            return pool
        for z in hits:
            check(d[z.site][proposal.site] <= 11*(z.radius-proposal.radius), "movement")
        stats[tag+"_replacements"] += len(hits)
        stats[tag+"_multiple"] += len(hits) > 1
        return [z for z in pool if not z.mask & proposal.mask] + [proposal]

    def eligible(g):
        return g.mask.bit_count() >= h

    def supported(g, z):
        return bool(g.mask & z.mask) and 5*z.radius <= 6*g.radius

    def sparse(g, q):
        return sum(5*d[g.site][x] <= 27*g.radius for x in prefix) < 2*q

    def served(z, site):
        return 5*d[z.site][site] <= 77*z.radius

    def audit(insertion):
        nonlocal hidden
        n = len(prefix)
        check(b <= h < 2*b and n <= h*k, "quota")
        for q, pool in [(b, bases), *packs.items()]:
            used = 0
            for z in pool:
                check(z.mask.bit_count() >= q and not used & z.mask, "disjoint")
                used |= z.mask
        for q in levels(n):
            for site in f:
                D = sorted(d[site][x] for x in prefix)[q-1]
                check(any(100000*(5*d[site][z.site]+77*z.radius) <= 11341084*D
                          for z in packs[q]), "coverage inequality")
                stats["fixed_balls"] += 1
            for g in demands:
                if g.mask.bit_count() >= q and sparse(g, q):
                    check(any(supported(g, z) for z in packs[q]), "fixed overlap")
                    stats["fixed_overlaps"] += 1
        large = [(q, z) for q in packs if q >= 4*b for z in packs[q]]
        middle = packs.get(2*b, [])
        new_hidden = {s for s in middle if any(
            5*(d[s.site][t.site]+11*t.radius) <= 77*s.radius for _, t in large)}
        if insertion:
            check(not (hidden.intersection(middle) - new_hidden), "stable middle witness")
        stats["hidden"] += len(new_hidden)
        hidden = new_hidden
        # For each requirement store all sites that individually suffice.
        req = []
        for q, z in large + [(2*b, s) for s in middle if s not in hidden]:
            req.append((q, z, {p for p in panel if d[z.site][p] <= 11*z.radius}, []))
        for g in demands:
            if not eligible(g):
                continue
            if not sparse(g, b):
                stats["dense"] += 1
                continue
            possible = [z for z in bases if supported(g, z)]
            sites = {p for p in panel if any(served(z, p) for z in possible)}
            check(len(possible) == 1, "unique sparse proxy")
            req.append((0, g, sites, possible))
            stats["sparse"] += 1
        check(all(s for _, _, s, _ in req), "invariant before deletion")
        if len(panel) == k+1:
            check(insertion, "no quota opening")
            busy = {}
            for q, g, sites, possible in req:
                if len(sites) != 1:
                    continue
                p, = sites
                z = g if q else next(t for t in possible if served(t, p))
                busy.setdefault(p, []).append((q, g, z))
            for p, u in combinations(busy, 2):
                for q, g, s in busy[p]:
                    for t, v, z in busy[u]:
                        if not q and not t:
                            check(not (s.mask & z.mask), "private bases")
                        if min(q, t) < 4*b:
                            check(not (g.mask & v.mask), "no private contact")
                        stats["private_pairs"] += 1
            spare = sorted(panel - set(busy))
            check(spare, "no redundant site")
            stats["sole_spare"] += len(spare) == 1
            stats["negative_deletions"] += len(busy)
            stats["deletions"] += 1
            panel.remove(rng.choice(spare))
        check(len(panel) == k and all(s & panel for _, _, s, _ in req), "panel service")
        dist = [min(row[p] for p in panel) for row in d]
        for z in middle:
            check(5*dist[z.site] <= 77*z.radius, "covered middle")
        for g in demands:
            if eligible(g):
                check(2*dist[g.site] <= 245*g.radius, "covered demand")
        for y in f:
            check(sum(dist[x] > 126*d[x][y] for x in prefix) < h, "blocking coalition")
            stats["alternatives"] += 1

    for j, x in enumerate(stream):
        old = panel.copy()
        if h < j//k+1:
            h += 1
            if h == 2*b:
                b *= 2
                bases = list(packs[b])
                check(all(any(served(z, p) for p in panel) for z in bases), "boundary")
                stats["doublings"] += 1
            audit(False)
            check(panel == old, "quota change")
        bases = [z for z in bases if any(served(z, p) for p in panel)]
        prefix.append(x)
        fresh = generate(1 << j)
        demands.extend(fresh)
        def proposal(q):
            candidates = [z for z in fresh if z.mask.bit_count() >= q]
            best = min(z.radius for z in candidates)
            return rng.choice([z for z in candidates if z.radius == best])
        for q in levels(j+1):
            obj = proposal(q)
            stats["oversized"] += obj.mask.bit_count() > q
            packs[q] = update(packs[q], obj, "net")
        bases = update(bases, proposal(h), "base")
        panel.add(fresh[0].site)
        audit(True)
        check(len(panel-old) <= 1, "two openings")
        stats["insertions"] += 1
    stats["streams"] += 1


if __name__ == "__main__":
    constants()
    for mode in ["all", "finite"]:
        stats = Counter()
        for i, (d, f, voters, k) in enumerate(cases()):
            run(d, f, voters[:9] if mode == "all" else voters, k, mode, 6129+i, stats)
        # Two radius-100 records at threshold 4 survive until the new
        # radius-1 proposal overlaps both, just as the quota reaches 4.
        X = [0, 100, 101, 102, 202]
        run([[abs(i-j) for i in X] for j in X], [0, 2, 4],
            [0, 0, 0, 1, 4, 4, 4, 3, 2, 2], 3, mode, 8, stats)
        for key in ("private_pairs", "hidden", "sole_spare", "base_replacements",
                    "net_replacements", "negative_deletions", "dense", "sparse"):
            check(stats[key] > 0, key)
        if mode == "finite":
            check(min(stats["net_multiple"], stats["base_multiple"]) > 0, "multiple contacts")
        else:
            check(stats["nonmin_centers"] > 0, "inexact centers")
        print(mode, dict(sorted(stats.items())))
