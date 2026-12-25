"""Small exact checks of the interval path and its applications.

Python 3.10+. Run python3 verify.py. No third-party dependencies.
"""
from itertools import combinations, combinations_with_replacement, permutations


def check(condition, message):
    if not condition:
        raise ValueError(message)


def subsets(base, k):
    return tuple(frozenset(row) for row in combinations(sorted(base), k))


def route(a, b):
    """Grow the two ends of a path, fixing a new name on each iteration."""
    left = [a]
    right = [b]
    while a != b:
        x = min(a - b)
        y = min(b - a)
        if x < y:
            a = (a - {x}) | {y}
            left.append(a)
        else:
            b = (b - {y}) | {x}
            right.append(b)
    return left + right[-2::-1]


def validate(path, a, b):
    check(path[0] == a and path[-1] == b, "endpoints")
    check(len(path) - 1 == len(a - b), "length")
    for old, new in zip(path, path[1:]):
        check(len(old - new) == len(new - old) == 1, "adjacency")


def interval_trials():
    count = 0
    for m in range(1, 8):
        axis = range(m)
        intervals = [frozenset(range(i, j+1)) for i in axis for j in range(i, m)]
        for k in range(m+1):
            sets = subsets(axis, k)
            for a in sets:
                for b in sets:
                    path = route(a, b)
                    validate(path, a, b)
                    for s in intervals:
                        low = min(len(a & s), len(b & s))
                        check(all(len(w & s) >= low for w in path), "interval")
                    count += 1
    return count


def single_peaked(order):
    for r in range(1, len(order)+1):
        top = order[:r]
        if max(top) - min(top) + 1 != r:
            return False
    return True


def rules(profile, w):
    """Check the four rules from the rankings, without using an interval test."""
    k = len(w)
    n = len(profile)
    m = len(profile[0])
    stable = True
    for c in set(range(m)) - w:
        count = sum(all(row.index(c) < row.index(x) for x in w) for row in profile)
        if count * k >= n:
            stable = False
    solid = jr = pjr = True
    for r in range(1, m+1):
        tops = [frozenset(row[:r]) for row in profile]
        for top in set(tops):
            if len(w & top) < min(r, k * tops.count(top) // n):
                solid = False
        for size in range(1, n+1):
            q = k * size // n
            if not q:
                continue
            for group in combinations(tops, size):
                shared = frozenset.intersection(*group)
                represented = len(w & frozenset.union(*group))
                if shared and not represented:
                    jr = False
                if represented < min(q, len(shared)):
                    pjr = False
    return stable, solid, jr, pjr


def profile_trials():
    ballots = tuple(b for b in permutations(range(4)) if single_peaked(b))
    check(len(ballots) == 8, "ballot enumeration")
    counts = [0, 0, 0, 0]
    profiles = 0
    for profile in combinations_with_replacement(ballots, 4):
        profiles += 1
        for k in range(1, 5):
            valid = {w: rules(profile, w) for w in subsets(range(4), k)}
            for a, b in combinations(valid, 2):
                path = route(a, b)
                validate(path, a, b)
                for j in range(4):
                    if valid[a][j] and valid[b][j]:
                        check(all(valid[w][j] for w in path), "lost property")
                        counts[j] += 1
    return profiles, counts


def negative_controls():
    # Equality at the Hare threshold blocks. Loosening >= to > misses this.
    p = ((0, 1, 2), (2, 1, 0))
    check(not any(rules(p, frozenset({0, 1}))), "exact threshold")
    check(not single_peaked((0, 2, 1)), "gap in a top set")
    a = frozenset({0, 2})
    b = frozenset({1, 3})
    for path in ([a, b], [b, a], [a, a, b], [a, a, *route(a, b)[1:]]):
        try:
            validate(path, a, b)
        except ValueError:
            continue
        raise ValueError("invalid path accepted")


if __name__ == "__main__":
    negative_controls()
    print("Ordered endpoint pairs through seven candidates", interval_trials())
    total, stats = profile_trials()
    print("Four-voter profiles on four candidates", total)
    print("Distinct pairs for stability, PSC, rank-JR, rank-PJR", *stats)
    print("Negative controls passed")
