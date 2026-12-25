"""Exact small elections for the stability threshold. Python 3.10+."""
from itertools import combinations, permutations, product


def check(ok, label):
    if not ok:
        raise ValueError(label)


def peaked(ballots):
    for row in ballots:
        for r in range(1, len(row)+1):
            if max(row[:r])-min(row[:r])+1 != r:
                return False
    return True


def crossing(ballots):
    for x, y in combinations(ballots[0], 2):
        choices = [row.index(x) < row.index(y) for row in ballots]
        if sum(u != v for u, v in zip(choices, choices[1:])) > 1:
            return False
    return True


def stable(ballots, committee, a, b):
    """Check all excluded names and both subset quantifiers of Definition 10."""
    k = len(committee)
    for c in set(ballots[0]) - set(committee):
        for count in range(a, len(ballots)+1):
            for block in combinations(ballots, count):
                for seats in range(k-b+1, k+1):
                    for d in combinations(committee, seats):
                        if all(row.index(c) < row.index(s) for row in block for s in d):
                            return False
    return True


def elect(ballots, k, a, b, on_axis):
    unused = set(ballots[0])
    for _ in range(b):
        if not unused:
            break
        top = [next(t for t in row if t in unused) for row in ballots]
        if on_axis:
            top.sort()
        unused.difference_update(top[a-1::a])
    chosen = set(ballots[0]) - unused
    check(len(chosen) <= k, "overspend")
    return chosen | set(sorted(unused)[:k-len(chosen)])


def block_profile(m, n, a, b):
    def order(i):
        start = min(m, b * (i // a))
        return tuple(range(start, m)) + tuple(reversed(range(start)))
    return tuple(order(i) for i in range(n))


def trials(m, n):
    profiles = [(rows, peaked(rows), crossing(rows))
                for rows in product(permutations(range(m)), repeat=n)]
    counts = [0, 0, 0]
    for k in range(1, m+1):
        for a, b in product(range(1, n+1), range(1, k+1)):
            if k < m and b*(n//a) > k:
                rows = block_profile(m, n, a, b)
                check(peaked(rows) and crossing(rows), "witness domain")
                for w in combinations(range(m), k):
                    check(not stable(rows, w, a, b), "stable witness committee")
                    counts[2] += 1
            else:
                for rows, sp, sc in profiles:
                    for j, valid in enumerate((sp, sc)):
                        if valid:
                            w = elect(rows, k, a, b, j == 0)
                            check(len(w) == k and stable(rows, w, a, b), "election")
                            counts[j] += 1
    return counts


def controls():
    # In each case a group exactly at quota defeats a proposed committee.
    rows = ((0, 1, 2), (0, 1, 2), (2, 1, 0))
    check(not stable(rows, {1, 2}, 2, 1), "voter threshold")
    check(stable(rows, {0, 2}, 2, 1), "one defender")
    check(not stable(rows, {0, 2}, 2, 2), "distinct defenders")
    check(not peaked(((0, 2, 1),)), "peak gap")
    check(not crossing(((0, 1), (1, 0), (0, 1))), "pair switches twice")
    check(crossing(((1, 0), (0, 1), (0, 1))), "one switch")
    # The last, incomplete group can start past the end of the axis.
    rows = block_profile(4, 5, 2, 3)
    check(rows[-1] == (3, 2, 1, 0) and peaked(rows) and crossing(rows), "overflow")
    check(not any(stable(rows, w, 2, 3) for w in combinations(range(4), 3)), "overflow seats")


if __name__ == "__main__":
    controls()
    for m, n in ((3, 2), (3, 3), (3, 4), (4, 2)):
        print("m, n, single-peaked, single-crossing, excluded committees",
              m, n, *trials(m, n))
    print("All checks passed")
