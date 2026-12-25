"""Direct tests of lexicographic core membership. Python 3.10 or later."""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random


def require(ok, case):
    if not ok:
        raise ValueError(case)


def subsets(names):
    for size in range(1, len(names) + 1):
        for t in combinations(names, size):
            yield frozenset(t)


def direct(votes, w):
    """Compare indicator vectors in ballot order for every affordable size."""
    old = [tuple(x in w for x in order) for order in votes]
    for t in subsets(votes[0]):
        if len(t) > len(w):
            continue
        support = sum(tuple(x in t for x in order) > v for order, v in zip(votes, old))
        if len(w) * support >= len(t) * len(votes):
            return True
    return False


def positions(votes):
    return [{x: i for i, x in enumerate(order)} for order in votes]


def axis_for(votes):
    """A triple cannot put a voter's worst of the three in the middle."""
    base = votes[0]
    pos = positions(votes)
    adj = {x: [] for x in base}
    for a, b, c in combinations(base, 3):
        for p in pos:
            if p[b] > max(p[a], p[c]):
                xor = 1
            elif p[a] > max(p[b], p[c]):
                xor = 0
            else:
                continue
            adj[b].append((c, xor))
            adj[c].append((b, xor))
    side = {}
    for x in base:
        if x in side:
            continue
        side[x] = 0
        stack = [x]
        while stack:
            u = stack.pop()
            for v, xor in adj[u]:
                value = side[u] ^ xor
                if v in side:
                    if side[v] != value:
                        return None
                else:
                    side[v] = value
                    stack.append(v)
    return tuple(x for x in reversed(base) if side[x]) + tuple(x for x in base if not side[x])


def crossing_order(votes):
    pos = positions(votes)
    for base in votes:
        inversions = [{(a, b) for a, b in combinations(base, 2) if p[b] < p[a]}
                      for p in pos]
        seq = sorted(range(len(votes)), key=lambda i: len(inversions[i]))
        if all(inversions[i] <= inversions[j] for i, j in zip(seq, seq[1:])):
            return tuple(votes[i] for i in seq)
    return None


def update(states, key, score):
    if key not in states or states[key] < score:
        states[key] = score


def sp(votes, w, axis):
    n, k = len(votes), len(w)
    pos = positions(votes)
    peak = [axis.index(order[0]) for order in votes]
    value = {x: n if x in w else -n for x in axis}
    states = {}
    for j, y in enumerate(axis):
        outside = y not in w
        left = k * outside * sum(h < j for h in peak)
        update(states, (y, outside), value[y] + left)
        for i, x in enumerate(axis[:j]):
            gain = k * sum((x if p[x] < p[y] else y) not in w
                           for p, h in zip(pos, peak) if i <= h < j)
            for flag in (False, True):
                if (x, flag) in states:
                    update(states, (y, flag or outside), states[x, flag] + value[y] + gain)
        if (y, True) in states:
            tail = k * outside * sum(h >= j for h in peak)
            if states[y, True] + tail >= n * k:
                return True
    return False


def sc(votes, w, credit_hidden=True):
    """Voters are in crossing order. Switch indices count the voters on the left."""
    n, k = len(votes), len(w)
    pos = positions(votes)
    names = votes[0]
    states = [dict() for _ in names]
    for i, x in enumerate(names):
        outside = x not in w
        update(states[i], (0, outside), -n if outside else n)
        tail = sum(d in w and pos[-1][x] < pos[-1][d] for d in names[i + 1:])
        for (u, used), score in states[i].items():
            if used and score + k * outside * (n - u) + n * tail * credit_hidden >= n * k:
                return True
        for j in range(i + 1, len(names)):
            y = names[j]
            h = sum(p[x] < p[y] for p in pos)
            if h == n:
                continue
            hidden = sum(d in w and pos[h - 1][x] < pos[h - 1][d]
                         and pos[h][y] < pos[h][d] for d in names[i + 1:j])
            arc = n * hidden * credit_hidden + (n if y in w else -n)
            for (u, used), score in states[i].items():
                if u < h:
                    update(states[j], (h, used or y not in w),
                           score + k * outside * (h - u) + arc)
    return False


def edge_test():
    checks = bad = 0
    for m in range(2, 5):
        vertices = tuple(range(m))
        edges = tuple(combinations(vertices, 2))
        for count in range(1, min(3, len(edges)) + 1):
            for graph in combinations(edges, count):
                for b in (1, 2):
                    k = count * b + 1
                    start = tuple(range(m, m + k - b))
                    tail = tuple(range(m + k - b, m + k))
                    w = frozenset(start + tail)
                    ballots = [start + e + tail + tuple(x for x in vertices if x not in e)
                               for e in graph]
                    covered = any(all(i in u or j in u for i, j in graph)
                                  for u in combinations(vertices, b))
                    actual = direct(ballots, w)
                    require(actual == covered, ("cover", m, graph, b))
                    checks += 1
                    bad += actual
    return checks, bad


def valid_axis(votes, axis):
    pos = positions(votes)
    return all(p[b] < max(p[a], p[c]) for a, b, c in combinations(axis, 3) for p in pos)


def valid_order(votes):
    pos = positions(votes)
    return all(sum(p[a] < p[b] for p in pos) ==
               next((i for i, p in enumerate(pos) if p[b] < p[a]), len(pos))
               for a, b in combinations(votes[0], 2))


def ordered_tests():
    counts = Counter()
    rng = Random(210801987)

    def compare(profile, exhaustive=False):
        ballots = tuple(profile)
        axis = axis_for(ballots)
        order = crossing_order(ballots)
        if exhaustive:
            require((axis is not None) == any(valid_axis(ballots, a)
                    for a in permutations(ballots[0])), ("axis recognition", ballots))
            require((order is not None) == any(valid_order(v)
                    for v in permutations(ballots)), ("order recognition", ballots))
        if axis is not None:
            require(valid_axis(ballots, axis), ("axis", axis, ballots))
        if order is not None:
            require(valid_order(order), ("order", order))
        counts["profiles"] += 1
        for w in subsets(ballots[0]):
            truth = direct(ballots, w)
            if axis is not None:
                require(sp(ballots, w, axis) == truth, ("SP", ballots, axis, w))
                counts["sp"] += 1
            if order is not None:
                require(sc(order, w) == truth, ("SC", order, w))
                counts["sc"] += 1
                if truth and not sc(order, w, False):
                    counts["inactive"] += 1

    for profile in product(permutations(range(3)), repeat=3):
        compare(profile, True)
    for _ in range(40):
        m = rng.choice((4, 5))
        profile = []
        for _ in range(5):
            available = list(range(m))
            worst_first = []
            while available:
                worst_first.append(available.pop(rng.choice((0, -1))))
            profile.append(tuple(reversed(worst_first)))
        compare(profile)
        first = list(range(m))
        chain = [tuple(first)]
        while True:
            pairs = [j for j in range(m - 1) if first[j] < first[j + 1]]
            if not pairs:
                break
            j = rng.choice(pairs)
            first[j], first[j + 1] = first[j + 1], first[j]
            chain.append(tuple(first))
        compare(rng.choices(chain, k=6))
    require(counts["inactive"] > 0, "inactive winner control")
    return counts


if __name__ == "__main__":
    examples, blocked = edge_test()
    print("Edge examples", examples, "blocked", blocked)
    stats = ordered_tests()
    print("Profiles", stats["profiles"], "SP tests", stats["sp"], "SC tests", stats["sc"])
    print("Wrong answers if inactive winners are ignored", stats["inactive"])
