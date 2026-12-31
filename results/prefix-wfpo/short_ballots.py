"""Exact checks for the tables and short-ballot examples in SHORT.md.

Python 3.10 or later, standard library only. The election loop uses stored
voter loads directly. The separate integer check uses the scheduled times.
"""
from fractions import Fraction as F

COPIES = 11
N = 7242
FIRST = [660, 605, 559, 518, 483, 453, 427, 403, 382, 363, 345, 330, 315, 302, 290, 279, 269, 259]
KEPT = [
    [220, 146,  93,  50,   8,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0],
    [123, 105,  94,  85,  69,  36,   5,   0,   0,   0,   0,   0,   0,   0,   0],
    [ 63,  72,  82,  90,  86,  64,  41,  19,   0,   0,   0,   0,   0,   0,   0],
    [ 37,  34,  59,  82,  91,  78,  63,  47,  26,   0,   0,   0,   0,   0,   0],
    [ 37,  34,  32,  33,  66,  73,  74,  70,  59,  31,   8,   0,   0,   0,   0],
    [ 29,  34,  32,  30,  30,  52,  65,  72,  69,  48,  30,  15,   3,   0,   0],
    [  9,  33,  31,  29,  27,  45,  61,  70,  70,  51,  35,  21,   9,   0,   0],
    [  0,  25,  30,  28,  26,  34,  54,  67,  70,  53,  39,  27,  16,   7,   0],
    [  0,   0,   0,   0,   0,   0,   0,   0,  36, 132, 190, 227, 251, 262, 259],
]
DROPPED = [
    [105,  96,  89],
    [101,  93,  86],
    [ 97,  89,  82],
    [ 94,  86,  79],
    [ 91,  83,  77],
    [ 87,  80,  74],
    [ 85,  78,  72],
]


def check(ok, label):
    if not ok:
        raise ValueError(label)


def counts():
    check(len(FIRST) == 18 and sum(FIRST) == N, "first block")
    check(len(KEPT) == 9 and len(DROPPED) == 7, "second block")
    for table, target in [(KEPT, FIRST[3:]), (DROPPED, FIRST[:3])]:
        check(all(len(row) == len(target) for row in table), "row lengths")
        check(all(type(t) is int and t >= 0 for row in table for t in row), "counts")
        check([sum(col) for col in zip(*table, strict=True)] == target, "column sums")


def integer_check():
    q = 10_000
    lbound = [q*N//x for x in FIRST]
    ubound = [x+1 for x in lbound]
    rows = [[0]*3+v for v in KEPT[:8]] + [v+[0]*15 for v in DROPPED]
    gaps = []
    for row in rows:
        size = sum(row)
        a = b = q*N
        for i, v in enumerate(row):
            gaps.append(a-size*ubound[i])
            a += v*lbound[i]
            b += v*ubound[i]
        lbound.append(a//size)
        ubound.append(1+b//size)
    jump = min(lbound[j+1]-ubound[j] for j in range(32))
    slack = min(q*(j+11)-v for j, v in enumerate(ubound))
    check(len(gaps) == 270, "early comparisons")
    check((jump, slack, min(gaps)) == (7657, 24, 38924), "integer margins")
    print("integer margins", jump, slack, min(gaps))


def election():
    # Shared candidate indices are 0..32. Each copy has three private names,
    # the first two outside and the third padding.
    ballots = {}
    for j in range(COPIES):
        h = 33+3*j
        for first, second, data in [(0, 26, DROPPED), (3, 18, KEPT)]:
            for a, row in enumerate(data):
                for b, weight in enumerate(row):
                    if weight:
                        other = second+a if a < 8 else h+2
                        name = (first+b, other, h, h+1)
                        check(name not in ballots and len(set(name)) == 4, "four names")
                        ballots[name] = weight
    check(sum(ballots.values()) == 79662, "population")
    voters = list(ballots)
    backers = [[] for _ in range(66)]
    for i, names in enumerate(voters):
        for c in names:
            backers[c].append((i, ballots[names]))
    check(all(backers), "empty support")
    return ballots, voters, backers


def run(ballots, voters, backers):
    # Candidate load = (unit cost + previous loads of supporters)/support.
    last = [F(0) for _ in voters]
    pool = set(range(len(backers)))
    chosen = set()
    for j in range(33):
        times = {}
        for c in pool:
            who = backers[c]
            times[c] = (F(1)+sum(w*last[i] for i, w in who))/sum(w for i, w in who)
        t = min(times.values())
        check([c for c in pool if times[c] == t] == [j], "unique minimum")
        for i, _ in backers[j]:
            last[i] = t
        pool.remove(j)
        chosen.add(j)
    print("unique choices", len(chosen), "ballot types", len(voters))
    return chosen


def replacement(winners, challenger, ballots):
    check(len(winners) == len(challenger) == 33, "committee size")
    check(all(len(challenger.intersection(v))-len(winners.intersection(v)) == 1
              for v in ballots), "strict gains")


def lower_examples():
    for a in (1, 2):
        r = 1000
        m = 583*a
        q = 10**9
        check(sum((q+j-1)//j for j in range(583, 583+r)) < q, "mass bound")
        gain = 1-F(m, r) if a == 1 else 2*F(r, m)-1
        check(gain == (F(417, 1000) if a == 1 else F(417, 583)), "near extremizer")
        print("ballot length", a+1, "example gain", gain)


def negative(label, test):
    try:
        test()
    except ValueError as e:
        if str(e) != label:
            raise
    else:
        raise RuntimeError("missed control "+label)


def main():
    counts()
    integer_check()
    ballots, voters, backers = election()
    winners = run(ballots, voters, backers)
    keep = set(range(3)) | set(range(18, 26))
    outside = {j for j in range(33, 66) if j % 3 != 2}
    replacement(winners, keep | outside, ballots)
    print("voters gaining one", sum(ballots.values()))
    lower_examples()
    negative("committee size", lambda: replacement(winners, keep, ballots))
    negative("strict gains", lambda: replacement(winners, (keep | outside)-{33} | {35}, ballots))
    altered = backers.copy()
    altered[-1] = backers[0]
    negative("unique minimum", lambda: run(ballots, voters, altered))
    print("three negative controls passed")


if __name__ == "__main__":
    main()
