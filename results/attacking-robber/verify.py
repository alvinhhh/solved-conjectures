#!/usr/bin/env python3
"""Finite checks for a triangle-free graph with c(G) = k and cc(G) = 2k.

Question 7.1 asks, for each k >= 1, for a connected graph G of girth at least
four with cop number k whose cop number against an attacking robber is 2k.
The path P4 serves for k = 1. For k >= 2 the graph is built from a grid.

A point is (side, tag, vec): a bit, one bit for every label (colour, slot),
and k coordinates. A branch of colour i and slot s flips the side and the bit
(i, s). A line is a point with a colour i. The line of colour i through a
point has coordinate i replaced by 0; a line whose own coordinate i is not 0
contains no points. Lines a, b cross if a branch of their common colour joins
their points. The full grid has 4k slots and 2k values per coordinate.

The checks below are finite and do not replace the proof for general k:
  * both games solved exactly on a few very small graphs;
  * incidence counts in the full grid at selected points, for k = 2,...,5;
  * the evasion conditions in grids with fewer slots, seen from one point;
  * the whole graph and the strategy of k = 2 cops on two reduced grids;
  * altered inputs that the same tests have to reject.

Usage: python3 verify.py      (standard library only, Python 3.9 or later)
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product

HUB = ("hub",)


class CheckFailed(Exception):
    pass


def check(condition, message):
    if not condition:
        raise CheckFailed(message)


# The two games on small graphs ------------------------------------------------

def solve(adj, cops, attack):
    """Decide whether the cops win, by iteration to the least fixed point.

    won[m] holds the positions (cops, robber) with m cops, at the start of a
    cops' turn, from which the robber is caught."""
    near = {v: set(adj[v]) | {v} for v in adj}
    won = [set()]
    for m in range(1, cops + 1):
        teams = list(combinations_with_replacement(sorted(adj), m))
        moves = {p: {tuple(sorted(q)) for q in product(*(near[x] for x in p))} for p in teams}
        win = {(p, v) for p in teams for v in adj if any(v in near[x] for x in p)}

        def answered(q, v):
            for w in near[v]:
                if (q, w) not in win:
                    return False
                if attack and w != v and w in q:
                    left = list(q)
                    left.remove(w)
                    if (tuple(left), w) not in won[m - 1]:
                        return False
            return True

        while True:
            new = {(p, v) for p in teams for v in adj
                   if (p, v) not in win and any(answered(q, v) for q in moves[p])}
            if not new:
                break
            win |= new
        won.append(win)
    return any(all((p, v) in won[cops] for v in adj)
               for p in combinations_with_replacement(sorted(adj), cops))


def number(adj, attack):
    return next(m for m in range(1, len(adj) + 1) if solve(adj, m, attack))


def path(n):
    return {v: [u for u in (v - 1, v + 1) if 0 <= u < n] for v in range(n)}


def cycle(n):
    return {v: [(v - 1) % n, (v + 1) % n] for v in range(n)}


# The construction -------------------------------------------------------------

class Grid:
    def __init__(self, k, slots=None, width=None):
        self.k = k
        self.slots = 4 * k if slots is None else slots
        self.width = 2 * k if width is None else width
        self.sides = {}

    def bit(self, i, s):
        return 1 << (i * self.slots + s)

    def vecs(self):
        return product(range(self.width), repeat=self.k)

    def points(self):
        return product((0, 1), range(1 << (self.k * self.slots)), self.vecs())

    def lines(self, *sides):
        """All lines on the given sides, by default on both."""
        for side in sides or (0, 1):
            if side not in self.sides:
                self.sides[side] = [p + (i,) for p in self.points() if p[0] == side
                                    for i in range(self.k)]
        return [a for side in sides or (0, 1) for a in self.sides[side]]

    def jump(self, p, i, s):
        return (1 - p[0], p[1] ^ self.bit(i, s), p[2])

    def targets(self, p, i):
        return [self.jump(p, i, s) for s in range(self.slots)]

    def line(self, p, i):
        side, tag, vec = p
        return (side, tag, vec[:i] + (0,) + vec[i + 1:], i)

    def row(self, a):
        side, tag, vec, i = a
        if vec[i] != 0:
            return []
        return [(side, tag, vec[:i] + (x,) + vec[i + 1:]) for x in range(self.width)]

    def crossing(self, a):
        return [q + (a[3],) for q in self.targets(a[:3], a[3])]

    # The same relations, stated directly as predicates.

    def branches(self, p, i, q):
        flip = p[1] ^ q[1]
        return p[0] != q[0] and p[2] == q[2] and any(
            flip == self.bit(i, s) for s in range(self.slots))

    def crosses(self, a, b):
        return a[3] == b[3] and self.branches(a[:3], a[3], b[:3])

    def neighbours(self, x):
        """All neighbours of a vertex, listed separately for each type."""
        kind = x[0]
        colours, slots = range(self.k), range(self.slots)
        if kind == "pt":
            p = x[1]
            out = [("ln", self.line(p, i)) for i in colours]
            out += [("mid", p, i, s) for i in colours for s in slots]
            out += [("mid", self.jump(p, i, s), i, s) for i in colours for s in slots]
        elif kind == "ln":
            a = x[1]
            cross = self.crossing(a)
            out = [("pt", p) for p in self.row(a)] + [("ln", b) for b in cross]
            out.append(("post", a))
            others = [b for b in self.lines(1 - a[0]) if b not in cross]
            out += [("arch", a, b) for b in others] + [("arch", b, a) for b in others]
            out += [("guard", b) for b in cross if b[0] == 0]
            guards = others if a[0] == 1 else self.lines(0)
            out += [("link", b, a) for b in guards]
        elif kind == "hub":
            out = [(name, a) for a in self.lines() for name in ("post", "guard")]
        elif kind == "mid":
            out = [("pt", x[1]), ("pt", self.jump(*x[1:]))]
        elif kind == "post":
            out = [HUB, ("ln", x[1])]
        elif kind == "arch":
            out = [("ln", x[1]), ("ln", x[2])]
        elif kind == "guard":
            a, out = x[1], [HUB]
            if a[0] == 0:
                cross = self.crossing(a)
                out += [("ln", b) for b in cross]
                out += [("link", a, b) for b in self.lines() if b not in cross]
        else:
            out = [("guard", x[1]), ("ln", x[2])]
        return out

    def order(self):
        """The number of vertices."""
        k, q = self.k, self.slots
        points = 2 * 2 ** (k * q) * self.width ** k
        lines = k * points
        arches = lines * (lines // 2 - q)
        links = lines // 2 * (lines - q)
        return points + 3 * lines + 1 + k * q * points + arches + links

    def graph(self):
        """The component of the hub, as a dictionary of neighbour sets."""
        adj, stack = {}, [HUB]
        while stack:
            x = stack.pop()
            if x not in adj:
                out = self.neighbours(x)
                adj[x] = set(out)
                check(len(out) == len(adj[x]), "repeated neighbour")
                stack.extend(y for y in out if y not in adj)
        return adj


class SharedSlots(Grid):
    """Altered grid: all colours use the same bits."""

    def bit(self, i, s):
        return 1 << s


# Incidence counts in the full grid ----------------------------------------------

def risks(g, v, i):
    """For each point or line, the number of targets of v in colour i that it
    is local to: equal, on a common line, or one branch or crossing away."""
    points, lines = Counter(), Counter()
    for w in g.targets(v, i):
        own = [g.line(w, j) for j in range(g.k)]
        points.update({w} | {u for a in own for u in g.row(a)}
                      | {u for j in range(g.k) for u in g.targets(w, j)})
        lines.update(set(own) | {b for a in own for b in g.crossing(a)})
    return points, lines


def check_counts(g, v):
    k = g.k
    for i in range(k):
        own = g.line(v, i)
        targets = g.targets(v, i)
        check(len(set(targets)) == 4 * k, "a colour needs 4k targets")
        check(len(set(g.row(own))) == 2 * k, "a line needs 2k points")
        check(all(g.line(u, i) == own for u in g.row(own)), "a row is not on its line")
        for w in targets:
            check(g.crosses(own, g.line(w, i)), "a branch must cross in its colour")
            check(not any(g.crosses(g.line(v, j), g.line(w, j)) for j in range(k) if j != i),
                  "a branch crosses in another colour")
        beside = Counter(g.line(w, j) for w in targets for j in range(k))
        check(max(beside.values()) == 1, "two targets share a line")
        points, lines = risks(g, v, i)
        check(points.pop(v) == 4 * k and lines.pop(own) == 4 * k, "wrong exceptional counts")
        check(max(points.values()) == 2 and max(lines.values()) == 2,
              "more than two targets at risk")
        check(all(a[2][a[3]] == 0 for a in lines), "a line without points is at risk")
    shared = [set(g.row(g.line(v, i))) for i in range(k)]
    check(all(a & b == {v} for a, b in combinations(shared, 2)), "two lines meet twice")


def check_definitions(g, v):
    """Recompute the counts from the predicates. Every target has a tag at
    distance 1 from the tag of v, and a local relation changes at most one
    more bit, so only tags at distance at most 2 can contribute."""
    size = g.k * g.slots
    flips = [0] + [1 << a for a in range(size)]
    flips += [1 << a | 1 << b for a, b in combinations(range(size), 2)]
    near = [(side, v[1] ^ f, vec) for side in (0, 1) for f in flips for vec in g.vecs()]
    colours = range(g.k)
    empty = [u + (j,) for u in near for j in colours if u[2][j] != 0]
    for i in colours:
        points, lines = Counter(), Counter()
        for w in g.targets(v, i):
            own = [g.line(w, j) for j in colours]
            for u in near:
                if u == w or any(g.line(u, j) == own[j] or g.branches(u, j, w) for j in colours):
                    points[u] += 1
                for j in colours:
                    a = u + (j,)
                    if a == own[j] or g.crosses(a, own[j]):
                        lines[a] += 1
        check((points, lines) == risks(g, v, i), "the two counts disagree")
        check(not any(lines[a] for a in empty), "a line without points is at risk")
    return len(near), len(empty)


# Evasion conditions in the graph --------------------------------------------------

def common(sets, n):
    """The elements lying in at least n of the sets."""
    return set().union(*(set.intersection(*part) for part in combinations(sets, n)))


def check_evasion(g, v):
    """The conditions used by the robber at v, over all vertices of the graph."""
    def closed(x):
        return set(g.neighbours(x)) | {x}

    here = ("pt", v)
    zones = []
    for i in range(g.k):
        own = g.line(v, i)
        zones.append((closed(("ln", own)) - {here}) | {("guard", own)})
        exits = [closed(("pt", u)) for u in g.row(own)]
        check(common(exits, 2) == {("ln", own)}, "exits are not separate")
        threat = [set().union(*map(closed, closed(("pt", w)))) for w in g.targets(v, i)]
        full = {here, ("ln", own)} | ({("guard", own)} if v[0] == 0 else set())
        check(common(threat, g.slots) == full, "wrong exceptional vertices")
        check(common(threat, 3) == full, "more than two targets threatened")
    check(not any(a & b for a, b in combinations(zones, 2)), "two zones overlap")


# Whole graphs and the cops' strategy ----------------------------------------------

def triangle_free(adj):
    return not any(adj[x] & adj[y] for x in adj for y in adj[x])


class Cops:
    """The strategy of k cops who all start at the hub.

    Against a robber on a line one cop follows and one watches from the guard
    when the line has side 0. Against a robber on a point they are matched to
    its lines. On a branch the matched cops prepare for the far end."""

    def __init__(self, g, adj, watch=True):
        self.g, self.adj, self.watch = g, adj, watch
        self.value = {}

    def near(self, x, y):
        return x == y or y in self.adj[x]

    def step(self, x, y):
        """Go to y, or next to y, in one move; None if y is too far away."""
        if self.near(x, y):
            return y
        return min(self.adj[x] & self.adj[y], default=None)

    def pinch(self, p, ends):
        for i, j in permutations(range(len(p)), 2):
            a, b = self.step(p[i], ends[0]), self.step(p[j], ends[1])
            if a and b:
                return tuple(a if n == i else b if n == j else x for n, x in enumerate(p))
        return None

    def on_line(self, p, v):
        order = sorted(range(len(p)), key=lambda n: p[n] == HUB)
        lead = next((n for n in order if self.step(p[n], v)), None)
        if lead is None:
            return None
        rest = [n for n in order if n != lead]
        q = [HUB] * len(p)
        q[lead] = self.step(p[lead], v)
        if self.watch and v[1][0] == 0:
            q[rest[0]] = ("guard", v[1])
        return tuple(q) if all(self.near(a, b) for a, b in zip(p, q)) else None

    def on_point(self, p, v):
        best = None
        for order in permutations(range(self.g.k)):
            goals = [("ln", self.g.line(v[1], i)) for i in order]
            q = tuple(self.step(x, y) for x, y in zip(p, goals))
            if all(q):
                rank = sum(x != y for x, y in zip(q, goals))
                if best is None or rank < best[0]:
                    best = rank, q
        return best and best[1]

    def on_branch(self, p, v):
        g, c = self.g, v[2]
        u, w = v[1], g.jump(*v[1:])
        for x, y in ((u, w), (w, u)):
            for order in permutations(range(g.k)):
                goals = [g.line(x, i) for i in order]
                if all(self.near(a, ("ln", b)) for a, b in zip(p, goals)):
                    return tuple(("arch", b, g.line(y, i)) if i != c and a == ("ln", b)
                                 else ("ln", b) for a, b, i in zip(p, goals, order))
        lead = next((n for n, x in enumerate(p) if x != HUB), 0)
        q = list(p)
        for x, y in ((u, w), (w, u)):
            a = g.line(x, c)
            if p[lead] == ("ln", a):
                others = iter(i for i in range(g.k) if i != c)
                return tuple(z if n == lead else ("post", g.line(y, next(others)))
                             for n, z in enumerate(p))
            if p[lead] == ("post", a):
                q[lead] = ("ln", a)
                return tuple(q)
        q[lead] = ("post", g.line(u, c))
        return tuple(q)

    def reply(self, p, v):
        if v[0] == "ln":
            return self.on_line(p, v)
        if v[0] == "pt":
            return self.on_point(p, v)
        q = self.pinch(p, sorted(self.adj[v]))
        return self.on_branch(p, v) if q is None and v[0] == "mid" else q

    def moves(self, p, v):
        """The number of cop moves to capture, or None if the robber escapes.
        A repeated position on the current line of play counts as an escape."""
        if (p, v) in self.value:
            return self.value[p, v]
        if any(self.near(x, v) for x in p):
            self.value[p, v] = 1
            return 1
        self.value[p, v] = None
        q = self.reply(p, v)
        if q is None:
            return None
        check(all(self.near(a, b) for a, b in zip(p, q)), "illegal cop move")
        longest = 0
        for w in sorted(self.adj[v] | {v}):
            m = self.moves(q, w)
            if m is None:
                return None
            longest = max(longest, m)
        self.value[p, v] = longest + 1
        return longest + 1

    def capture_time(self):
        start = (HUB,) * self.g.k
        times = [self.moves(start, v) for v in sorted(self.adj)]
        return None if None in times else max(times)


def rejects(test, *args):
    try:
        test(*args)
    except CheckFailed:
        return True
    return False


def main():
    expected = {"P4": (path(4), 1, 2), "C4": (cycle(4), 2, 2), "C7": (cycle(7), 2, 3)}
    for name, (adj, c, cc) in expected.items():
        check((number(adj, False), number(adj, True)) == (c, cc), "wrong values for " + name)
    print("small graphs: (c, cc) is (1, 2) for P4, (2, 2) for C4, (2, 3) for C7")

    for k in range(2, 6):
        g = Grid(k)
        check_counts(g, (0, 0, (0,) * k))
        check_counts(g, (1, g.bit(0, 1) | g.bit(k - 1, 2), tuple(range(1, k + 1))))
    print("full grid, k = 2,...,5: 4k targets, rows of 2k points, at most two targets at risk")

    g = Grid(2)
    size, empty = check_definitions(g, (0, 0, (0, 0)))
    print("full grid, k = 2: counts recomputed over", size, "points with tag weight at most 2;")
    print("  no target is at risk from any of the", empty, "lines without points")
    print("  the full graph for k = 2 has", g.order(), "vertices and is not enumerated")

    for shape in ((2, 4, 2), (3, 3, 2)):
        g = Grid(*shape)
        for side in (0, 1):
            check_evasion(g, (side, 0, (0,) * g.k))
    print("reduced grids: separate exits, disjoint zones, at most two targets threatened")

    for shape in ((2, 1, 2), (2, 2, 1)):
        g = Grid(*shape)
        adj = g.graph()
        check(len(adj) == g.order(), "the graph is not connected or the order is wrong")
        check(all(x in adj[y] for x in adj for y in adj[x]), "adjacency is not symmetric")
        check(not any(x in adj[x] for x in adj), "there is a loop")
        check(triangle_free(adj), "there is a triangle")
        time = Cops(g, adj).capture_time()
        check(time is not None, "the cops' strategy fails")
        print("reduced grid (k, slots, width) = %s: %d vertices, connected, triangle-free," %
              (shape, len(adj)), "two cops win in at most", time, "moves")

    # Altered inputs. The last grid from the loop is used again.
    check(not solve(path(4), 1, True), "one cop should not suffice on P4")
    check(rejects(check_counts, SharedSlots(2), (0, 0, (0, 0))), "shared slots were accepted")
    check(rejects(check_counts, Grid(2, slots=7), (0, 0, (0, 0))), "7 slots were accepted")
    check(Cops(g, adj, watch=False).capture_time() is None, "following alone was accepted")
    a = g.lines(0)[0]
    b = g.crossing(a)[0]
    x, y = ("guard", a), ("ln", b)
    extra = ("link", a, b)
    adj[extra] = {x, y}
    adj[x].add(extra)
    adj[y].add(extra)
    check(not triangle_free(adj), "a link between crossing lines was accepted")
    print("altered inputs: all rejected")
    print("all checks passed")


if __name__ == "__main__":
    try:
        main()
    except CheckFailed as error:
        raise SystemExit("check failed: %s" % error)
