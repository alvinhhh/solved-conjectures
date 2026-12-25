#!/usr/bin/env python3
"""Pivots do not characterise terminal gossiping in digraphs.

Setting.  D is a digraph and T a set of terminals.  Each arc gets ONE time
label.  D is T-connected if some labelling gives, for every ordered pair of
distinct terminals, a path with strictly increasing labels.  A PIVOT is a
vertex r (terminal or not) with arc-disjoint sets I and O such that every
terminal reaches r inside I and r reaches every terminal inside O.
A pivot always implies T-connected.  When T is the whole vertex set the
converse is a theorem.  This program checks that the converse fails for
every size of T from 3 on that it tests, and holds in the |T| = 2 controls.

grid(k), k >= 4:  k + 4 vertices, 2k + 4 arcs.  Terminal t has a row and a
column in {0, 1}; all four (row, column) types occur.  Arcs, with labels:
    t -> s[row] (1)     s[i] -> x[j] (2)     x[column] -> t (3)

pairs(k), k >= 3:  one private relay x[p] -> y[p] per pair p of terminals:
    t[i] -> x[p] (1)  x[p] -> y[p] (2)  y[p] -> d[i] (3)  d[i] -> t[i] (4)

Pivot absence is tested in two ways that do not use the proof:
  * partitions(): every split of the arc set into (I, rest), every root;
  * cuts(): single-arc cuts, for each root (sound, and works for large k).

Python standard library only.  Run:  python3 -IB verify.py
"""

import random
import sys
from itertools import combinations, permutations

sys.setrecursionlimit(10000)


def check(condition, message):
    # Used instead of the assert statement, which "python3 -O" removes.
    if not condition:
        raise SystemExit("FAILED: " + message)


# ---------------------------------------------------------------- digraphs

def grid(k):
    """Return (terminals, {arc: label})."""
    types = [(0, 0), (0, 1), (1, 0), (1, 1)] + [(0, 0)] * (k - 4)
    label = {}
    for t, (row, column) in enumerate(types):
        label[("t%d" % t, "s%d" % row)] = 1
        label[("x%d" % column, "t%d" % t)] = 3
    for i in range(2):
        for j in range(2):
            label[("s%d" % i, "x%d" % j)] = 2
    return ["t%d" % t for t in range(k)], label


def pairs(k):
    label = {}
    for p in combinations(range(k), 2):
        x, y = "x%d,%d" % p, "y%d,%d" % p
        label[(x, y)] = 2
        for i in p:
            label[("t%d" % i, x)] = 1
            label[(y, "d%d" % i)] = 3
    for i in range(k):
        label[("d%d" % i, "t%d" % i)] = 4
    return ["t%d" % i for i in range(k)], label


def vertices(arcs):
    return sorted({v for arc in arcs for v in arc})


def reach(start, arcs):
    """Vertices reachable from start using the given arcs, in any order."""
    out = {}
    for u, v in arcs:
        out.setdefault(u, []).append(v)
    seen, stack = {start}, [start]
    while stack:
        for v in out.get(stack.pop(), ()):
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return seen


# ----------------------------------------------------------- temporal paths

def temporal_path(label, start, goal):
    """Exhaustive search for a strictly increasing path; None if there is none."""
    def extend(path, last):
        if path[-1] == goal:
            return path
        for (u, v), time in label.items():
            if u == path[-1] and time > last and v not in path:
                found = extend(path + [v], time)
                if found:
                    return found
        return None
    return extend([start], float("-inf"))


def check_labelling(terminals, label, name):
    """Find and recheck a temporal path for every ordered terminal pair."""
    count = 0
    for u, v in permutations(terminals, 2):
        path = temporal_path(label, u, v)
        check(path is not None, "%s: no temporal path %s to %s" % (name, u, v))
        check(path[0] == u and path[-1] == v, name + ": wrong path ends")
        times = [label[arc] for arc in zip(path, path[1:])]
        check(all(a < b for a, b in zip(times, times[1:])),
              name + ": labels do not increase")
        count += 1
    check(count == len(terminals) * (len(terminals) - 1), name + ": pair count")
    return count


# ------------------------------------------------------------------- pivots

def is_pivot(terminals, arcs, root, into, out):
    return (not set(into) & set(out)
            and set(into) | set(out) <= set(arcs)
            and all(root in reach(t, into) for t in terminals)
            and set(terminals) <= reach(root, out))


def partitions(terminals, arcs):
    """Try every split (I, rest) and every root.  Return (root, I, O) or None.

    Unused arcs may be put in O, so checking O = complement of I is enough.
    know[v] is the bit set of terminals joined to v; one pass per split
    direction is repeated until nothing changes.
    """
    arcs = list(arcs)
    names = vertices(arcs)
    number = {v: i for i, v in enumerate(names)}
    tails = [number[u] for u, _ in arcs]
    heads = [number[v] for _, v in arcs]
    start = [0] * len(names)
    for bit, t in enumerate(terminals):
        start[number[t]] = 1 << bit
    everyone = (1 << len(terminals)) - 1

    def joined(moves):
        know = start[:]
        changed = True
        while changed:
            changed = False
            for a, b in moves:
                if know[a] & ~know[b]:
                    know[b] |= know[a]
                    changed = True
        return {v for v, k in enumerate(know) if k == everyone}

    forward = list(zip(tails, heads))
    backward = list(zip(heads, tails))
    for split in range(1 << len(arcs)):
        gathered = joined([forward[i] for i in range(len(arcs))
                           if split >> i & 1])
        if not gathered:
            continue
        both = gathered & joined([backward[i] for i in range(len(arcs))
                                  if not split >> i & 1])
        if both:
            return (names[min(both)],
                    [a for i, a in enumerate(arcs) if split >> i & 1],
                    [a for i, a in enumerate(arcs) if not split >> i & 1])
    return None


def cuts(terminals, arcs):
    """Return the roots NOT excluded by forced arcs; [] proves no pivot.

    If deleting arc e from the arcs still allowed in I cuts some terminal off
    from r, then e must be in I, hence is not allowed in O; and vice versa.
    A root is excluded once the allowed arcs of I or of O are insufficient.
    """
    def works(root, side, allowed):
        if side == 1:                                    # O: root to terminals
            return set(terminals) <= reach(root, allowed)
        reverse = [(v, u) for u, v in allowed]           # I: terminals to root
        return set(terminals) <= reach(root, reverse)

    survivors = []
    for root in vertices(arcs):
        allowed = [set(arcs), set(arcs)]
        possible = changed = True
        while possible and changed:
            changed = False
            for side in (0, 1):
                if not works(root, side, allowed[side]):
                    possible = False
                    break
                for arc in sorted(allowed[0] & allowed[1]):
                    if not works(root, side, allowed[side] - {arc}):
                        allowed[1 - side].discard(arc)
                        changed = True
        if possible:
            survivors.append(root)
    return survivors


def labelling_from_pivot(root, into, out):
    """Gather along I by decreasing distance to r, then broadcast along O."""
    def distances(arcs):
        dist, frontier = {root: 0}, [root]
        while frontier:
            following = []
            for u in frontier:
                for a, b in arcs:
                    if a == u and b not in dist:
                        dist[b] = dist[u] + 1
                        following.append(b)
            frontier = following
        return dist
    back = distances([(v, u) for u, v in into])
    forth = distances(out)
    label = {}
    for u, v in into:
        if u in back and v in back and back[u] == back[v] + 1:
            label[(u, v)] = -back[u]
    for u, v in out:
        if u in forth and v in forth and forth[v] == forth[u] + 1:
            label[(u, v)] = forth[v]
    return label


def pivot_from_two_paths(label, u, v):
    """The |T| = 2 proof: turn temporal paths both ways into a pivot."""
    go = temporal_path(label, u, v)
    back = temporal_path(label, v, u)
    if go is None or back is None:
        return None
    go, back = list(zip(go, go[1:])), list(zip(back, back[1:]))
    common = [a for a in go if a in back]
    if not common:
        return u, back, go
    cut = label[common[0]]
    both = set(go) | set(back)
    return (common[0][0], [a for a in both if label[a] < cut],
            [a for a in both if label[a] >= cut])


def can_connect(terminals, arcs):
    """Exact: does ANY order of the arcs connect all ordered terminal pairs?"""
    arcs = list(arcs)
    number = {v: i for i, v in enumerate(vertices(arcs))}
    ends = [(number[u], number[v]) for u, v in arcs]
    if not all(t in number for t in terminals):
        return False
    everyone = (1 << len(terminals)) - 1
    first = [0] * len(number)
    for bit, t in enumerate(terminals):
        first[number[t]] = 1 << bit
    goals = [number[t] for t in terminals]
    seen = set()

    def search(used, know):
        if all(know[g] == everyone for g in goals):
            return True
        if (used, know) in seen:
            return False
        seen.add((used, know))
        for i, (a, b) in enumerate(ends):
            if not used >> i & 1 and know[a] & ~know[b]:
                after = list(know)
                after[b] |= after[a]
                if search(used | 1 << i, tuple(after)):
                    return True
        return False
    return search(0, tuple(first))


# -------------------------------------------------------------------- tests

def check_shape(terminals, label, n, m, name):
    arcs = set(label)
    check(len(vertices(arcs)) == n and len(arcs) == m, name + ": size")
    check(all(u != v and (v, u) not in arcs for u, v in arcs),
          name + ": not an oriented graph")


def check_positive(terminals, label_or_arcs, name):
    found = partitions(terminals, label_or_arcs)
    check(found is not None, name + ": a pivot was expected")
    check(is_pivot(terminals, label_or_arcs, *found), name + ": bad pivot")
    check(found[0] in cuts(terminals, label_or_arcs),
          name + ": cut test excluded a real pivot")
    check_labelling(terminals, labelling_from_pivot(*found), name)
    return found[0]


def main():
    for name, make, k, n, m in [("grid(4)", grid, 4, 8, 12),
                                ("grid(5)", grid, 5, 9, 14),
                                ("pairs(3)", pairs, 3, 12, 18)]:
        terminals, label = make(k)
        check_shape(terminals, label, n, m, name)
        count = check_labelling(terminals, label, name)
        check(partitions(terminals, label) is None, name + ": pivot found")
        check(cuts(terminals, label) == [], name + ": cut test undecided")
        print("%-9s n=%d m=%d: %d/%d terminal paths; no pivot in all %d "
              "splits; cut test agrees" % (name, n, m, count, count, 2 ** m))

    for k in range(4, 13):
        terminals, label = grid(k)
        check_shape(terminals, label, k + 4, 2 * k + 4, "grid")
        check_labelling(terminals, label, "grid(%d)" % k)
        check(cuts(terminals, label) == [], "grid(%d): cut test" % k)
    print("grid(k)   k=4..12: all terminal paths; no pivot (cut test)")

    for k in range(3, 7):
        terminals, label = pairs(k)
        check_shape(terminals, label, 2 * k + k * (k - 1),
                    k + 5 * k * (k - 1) // 2, "pairs")
        check_labelling(terminals, label, "pairs(%d)" % k)
        check(cuts(terminals, label) == [], "pairs(%d): cut test" % k)
    print("pairs(k)  k=3..6: all terminal paths; no pivot (cut test)")

    # Controls in which a pivot must be found.
    terminals, label = pairs(2)
    check_labelling(terminals, label, "pairs(2)")
    root = check_positive(terminals, label, "pairs(2)")
    print("control   pairs(2) has a pivot, root", root)

    terminals, label = pairs(3)
    glued = {(u.replace("d", "t"), v.replace("d", "t")): time
             for (u, v), time in label.items() if u[0] != "d"}
    root = check_positive(terminals, glued, "glued pairs(3)")
    print("control   pairs(3) with d[i] = t[i] has a pivot, root", root)

    terminals, label = grid(4)
    root = check_positive(terminals[:3], label, "grid(4), three terminals")
    print("control   grid(4) with one terminal demoted has a pivot, root", root)

    for arc in label:
        check(not can_connect(terminals, [a for a in label if a != arc]),
              "grid(4) stays connected without %s -> %s" % arc)
    check(can_connect(terminals, label), "grid(4): schedule search")
    print("minimal   grid(4): deleting any one arc destroys T-connectedness")

    triangle = [("a", "b"), ("b", "c"), ("c", "a")]
    check(partitions("abc", triangle) is None, "triangle pivot")
    check(not can_connect("abc", triangle), "triangle schedule")

    # Random tests: |T| = 2 construction, and cuts() against partitions().
    rng = random.Random(1)
    two = agree = 0
    for _ in range(3000):
        size = rng.randint(3, 7)
        every = list(permutations(range(size), 2))
        chosen = rng.sample(every, min(len(every), rng.randint(3, 14)))
        label = {arc: rng.randint(1, 8) for arc in chosen}
        found = pivot_from_two_paths(label, 0, 1)
        if found:
            check(is_pivot([0, 1], label, *found), "|T| = 2 construction")
            two += 1
        if len(label) <= 9 and {0, 1, 2} <= set(vertices(label)):
            if partitions([0, 1, 2], label) is not None:
                check(cuts([0, 1, 2], label), "cut test is unsound")
                agree += 1
    check(two > 100 and agree > 20, "too few random cases")
    print("random    |T| = 2 construction correct in %d cases; cut test kept a "
          "root in all %d cases with a pivot" % (two, agree))
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
