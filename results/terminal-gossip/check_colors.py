#!/usr/bin/env python3
"""Independent check of the subset-colouring certificate for one-way gossip
with an arbitrary request relation (weak coverage, strict temporal paths,
every arc used exactly once).

Vertices are 0..n-1, arcs are a list of (tail, head), sets are bitmasks.
A reachability/coverage profile is a tuple K with K[v] = mask of sources
known at v at the end.

Parts
  A  exhaustive: every loopless simple digraph on <= 3 vertices, every arc
     ordering against every locally valid colouring (all colours when the
     colour space is small, otherwise colours containing the sender)
  B  exhaustive: small multidigraphs with loops and parallel arcs on 2 vertices
  C  sampled digraphs on 4 vertices, orderings against sender-containing colourings
  D  random larger digraphs: canonical colourings, perturbed colourings,
     the cardinality/distance ordering and the forest pruning
  M  negative control: a weakened checker must be caught by part A
"""
import itertools
import random
import sys


def popcount(x):
    return bin(x).count("1")


def run_order(n, arcs, order):
    """Final knowledge and the colour (sender knowledge before the call)."""
    know = [1 << u for u in range(n)]
    col = [0] * len(arcs)
    for a in order:
        u, v = arcs[a]
        col[a] = know[u]
        know[v] |= know[u]
    return tuple(know), col


def seeds_of(n, arcs, col, s, strict=True):
    res = []
    for u in range(n):
        cov = 1 << u
        for b, (_, h) in enumerate(arcs):
            if h != u:
                continue
            c = col[b]
            if c & ~s:
                continue
            if strict and c == s:
                continue
            cov |= c
        if cov & s == s:
            res.append(u)
    return res


def mono_dist(n, arcs, col, s, strict=True):
    """BFS distance from the seeds of s inside the s-coloured arcs,
    together with the BFS tree arc entering each non-seed vertex."""
    dist = {u: 0 for u in seeds_of(n, arcs, col, s, strict)}
    parent = {}
    frontier = list(dist)
    while frontier:
        nxt = []
        for w in frontier:
            for b, (t, h) in enumerate(arcs):
                if col[b] == s and t == w and h not in dist:
                    dist[h] = dist[w] + 1
                    parent[h] = b
                    nxt.append(h)
        frontier = nxt
    return dist, parent


def covered(n, arcs, col):
    k = [1 << v for v in range(n)]
    for b, (_, h) in enumerate(arcs):
        k[h] |= col[b]
    return tuple(k)


def valid(n, arcs, col, strict=True):
    for s in set(col):
        dist, _ = mono_dist(n, arcs, col, s, strict)
        for b, (t, _) in enumerate(arcs):
            if col[b] == s and t not in dist:
                return False
    return True


def order_from_colours(n, arcs, col, rng):
    info = {s: mono_dist(n, arcs, col, s)[0] for s in set(col)}
    keys = []
    for b, (t, _) in enumerate(arcs):
        keys.append((popcount(col[b]), info[col[b]][t], rng.random(), b))
    keys.sort()
    return [k[3] for k in keys]


def prune(n, arcs, col):
    """Keep one BFS tree arc per non-seed vertex in every colour, blank the rest."""
    new = [0] * len(arcs)
    for s in set(col):
        if s == 0:
            continue
        _, parent = mono_dist(n, arcs, col, s)
        for b in parent.values():
            new[b] = s
    return new


def is_forest(n, arcs, col):
    """Every nonempty colour class has in-degree <= 1, no arc into a seed,
    and every tail is a seed or has its unique in-arc (so: out-forest on seeds)."""
    for s in set(col):
        if s == 0:
            continue
        seeds = set(seeds_of(n, arcs, col, s))
        indeg = [0] * n
        for b, (_, h) in enumerate(arcs):
            if col[b] == s:
                indeg[h] += 1
        for v in range(n):
            if indeg[v] > 1:
                return False
            if indeg[v] and v in seeds:
                return False
        dist, _ = mono_dist(n, arcs, col, s)
        for b, (t, _) in enumerate(arcs):
            if col[b] == s and t not in dist:
                return False
    return True


def dominated(x, fam):
    for y in fam:
        ok = True
        for a, b in zip(x, y):
            if a & ~b:
                ok = False
                break
        if ok:
            return True
    return False


def same_downset(f, g):
    return all(dominated(x, g) for x in f) and all(dominated(y, f) for y in g)


def realizable(req, fam):
    for y in fam:
        ok = True
        for a, b in zip(req, y):
            if a & ~b:
                ok = False
                break
        if ok:
            return True
    return False


class Tally:
    def __init__(self):
        self.c = {}

    def add(self, key, k=1):
        self.c[key] = self.c.get(key, 0) + k

    def get(self, key):
        return self.c.get(key, 0)


def colour_space(n, arcs, cap):
    full = (1 << n) ** len(arcs)
    if full <= cap:
        return "all", [list(range(1 << n)) for _ in arcs]
    return "sender", [[s for s in range(1 << n) if s >> t & 1] for (t, _) in arcs]


def compare_graph(n, arcs, cap, rng, tally, tag, all_requests, strict=True):
    m = len(arcs)
    ordfam = set()
    for order in itertools.permutations(range(m)):
        k, col = run_order(n, arcs, order)
        ordfam.add(k)
        tally.add(tag + " orderings")
        if strict:
            if not valid(n, arcs, col) or covered(n, arcs, col) != k:
                tally.add("FAIL necessity")
    mode, space = colour_space(n, arcs, cap)
    colfam = set()
    senderfam = set()
    for col in itertools.product(*space):
        col = list(col)
        tally.add(tag + " colourings tried (" + mode + ")")
        if not valid(n, arcs, col, strict):
            continue
        tally.add(tag + " colourings valid")
        cv = covered(n, arcs, col)
        colfam.add(cv)
        if all(col[b] >> arcs[b][0] & 1 for b in range(m)):
            senderfam.add(cv)
        if not strict:
            continue
        order = order_from_colours(n, arcs, col, rng)
        know = [1 << u for u in range(n)]
        for a in order:
            u, v = arcs[a]
            if col[a] & ~know[u]:
                tally.add("FAIL sufficiency invariant")
            know[v] |= know[u]
        if not dominated(cv, [tuple(know)]):
            tally.add("FAIL sufficiency coverage")
        pr = prune(n, arcs, col)
        tally.add(tag + " prunings")
        if not valid(n, arcs, pr) or covered(n, arcs, pr) != cv or not is_forest(n, arcs, pr):
            tally.add("FAIL forest pruning")
    tally.add(tag + " digraphs")
    if not same_downset(ordfam, colfam):
        tally.add("MISMATCH " + tag)
    if strict and mode == "all" and not same_downset(colfam, senderfam):
        tally.add("FAIL sender-in-colour normal form")
    if all_requests:
        pairs = [(i, v) for i in range(n) for v in range(n) if i != v]
        for bits in range(1 << len(pairs)):
            req = [0] * n
            for j, (i, v) in enumerate(pairs):
                if bits >> j & 1:
                    req[v] |= 1 << i
            tally.add(tag + " request relations compared")
            if realizable(req, ordfam) != realizable(req, colfam):
                tally.add("MISMATCH request " + tag)


def part_a(cap, rng, tally, strict=True, tag="A"):
    for n in (1, 2, 3):
        pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
        for bits in range(1 << len(pairs)):
            arcs = [p for j, p in enumerate(pairs) if bits >> j & 1]
            compare_graph(n, arcs, cap, rng, tally, tag, True, strict)


def part_b(cap, rng, tally):
    n = 2
    kinds = [(0, 0), (0, 1), (1, 0), (1, 1)]
    for m in range(1, 5):
        for arcs in itertools.combinations_with_replacement(kinds, m):
            compare_graph(n, list(arcs), cap, rng, tally, "B", True)


def part_c(cap, rng, tally, samples):
    n = 4
    pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
    for j in range(samples):
        m = 5 if j < 2 else rng.choice((3, 4, 4))
        arcs = rng.sample(pairs, m)
        compare_graph(n, arcs, cap, rng, tally, "C", False)


def part_d(rng, tally, rounds):
    for _ in range(rounds):
        n = rng.randint(4, 9)
        m = rng.randint(n, 3 * n)
        arcs = [(rng.randrange(n), rng.randrange(n)) for _ in range(m)]
        order = list(range(m))
        rng.shuffle(order)
        k, col = run_order(n, arcs, order)
        tally.add("D canonical colourings")
        if not valid(n, arcs, col) or covered(n, arcs, col) != k:
            tally.add("FAIL necessity")
        trials = [col]
        for _ in range(12):
            c2 = list(col)
            for _ in range(rng.randint(1, 3)):
                b = rng.randrange(m)
                r = rng.random()
                if r < 0.3:
                    c2[b] = 0
                elif r < 0.6:
                    c2[b] &= rng.randrange(1 << n)
                elif r < 0.8:
                    c2[b] = c2[rng.randrange(m)]
                else:
                    c2[b] = rng.randrange(1 << n)
            tally.add("D perturbed colourings tried")
            if valid(n, arcs, c2):
                tally.add("D perturbed colourings valid")
                trials.append(c2)
        for c in trials:
            cv = covered(n, arcs, c)
            for _ in range(2):
                o2 = order_from_colours(n, arcs, c, rng)
                know = [1 << u for u in range(n)]
                for a in o2:
                    u, v = arcs[a]
                    if c[a] & ~know[u]:
                        tally.add("FAIL sufficiency invariant")
                    know[v] |= know[u]
                tally.add("D reconstructed orderings")
                if not dominated(cv, [tuple(know)]):
                    tally.add("FAIL sufficiency coverage")
            pr = prune(n, arcs, c)
            tally.add("D prunings")
            if not valid(n, arcs, pr) or covered(n, arcs, pr) != cv or not is_forest(n, arcs, pr):
                tally.add("FAIL forest pruning")


def main():
    cap = 5000
    seed = 20261224
    for arg in sys.argv[1:]:
        if arg.startswith("--cap="):
            cap = int(arg[6:])
        if arg.startswith("--seed="):
            seed = int(arg[7:])
    rng = random.Random(seed)
    tally = Tally()
    part_a(cap, rng, tally)
    part_b(cap, rng, tally)
    part_c(cap, rng, tally, 14)
    part_d(rng, tally, 300)
    control = Tally()
    part_a(cap, rng, control, strict=False, tag="M")
    print("python", sys.version.split()[0], "optimize", sys.flags.optimize,
          "cap", cap, "seed", seed)
    for key in sorted(tally.c):
        print("%-44s %d" % (key, tally.c[key]))
    bad = [k for k in tally.c if k.startswith("FAIL") or k.startswith("MISMATCH")]
    caught = sum(v for k, v in control.c.items() if k.startswith("MISMATCH"))
    print("%-44s %d" % ("M weakened-checker mismatches caught", caught))
    if bad:
        print("RESULT: FAILURES", ", ".join(sorted(bad)))
        return 1
    if caught == 0:
        print("RESULT: NEGATIVE CONTROL NOT CAUGHT")
        return 2
    print("RESULT: all comparisons agree")
    return 0


if __name__ == "__main__":
    sys.exit(main())
