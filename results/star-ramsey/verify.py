"""Small finite checks for the nine-vertex argument. Python standard library."""
from itertools import combinations, permutations


def require(condition, evidence):
    if not condition:
        raise ValueError(evidence)


def pairs(v):
    return set(combinations(sorted(v), 2))


def connected(v, edges):
    seen = {min(v)}
    for _ in v:
        seen |= {w for e in edges if seen.intersection(e) for w in e}
    return seen == set(v)


def check():
    rows = [
        ("12 13 14 15", "23 45", "24 35", "25 34"),
        ("12 23 34 45", "13 25", "14 35", "15 24"),
        ("12 13 14 45", "15 23", "24 35", "25 34"),
        ("12 13 23 45", "14 35", "15 24", "25 34"),
    ]
    patterns = set()
    for row in rows:
        blocks = [[tuple(map(int, q)) for q in b.split()] for b in row]
        require(sorted(e for b in blocks for e in b) == sorted(pairs(range(1, 6))), row)
        require(all(len({u for e in b for u in e}) == 4 for b in blocks[1:]), row)
        for p in permutations(range(5)):
            patterns.add(frozenset(tuple(sorted((p[i-1], p[j-1]))) for i, j in blocks[0]))
    deletions = {(i+j, i+j+1) for i in (0, 4) for j in range(3)} | {(0, 3), (4, 7)}
    require(len(pairs(range(9)) - deletions) == 28, deletions)
    for order in (9, 13):
        for s in combinations(range(order-1 if order == 9 else order-2), 5):
            edges = pairs(s) - deletions
            require(len(edges) > 6 or max(sum(x in e for e in edges) for x in s) > 3, s)
    trees = 0
    for es in combinations(sorted(pairs(range(5))), 4):
        if connected(range(5), es):
            require(frozenset(es) in patterns, es)
            trees += 1
    require(trees == 125, trees)
    count = 0
    for n in range(1, 5):
        v = range(n)
        p = sorted(pairs(v))
        for mask in range(1 << len(p)):
            edges = {e for i, e in enumerate(p) if mask >> i & 1}
            if not connected(v, edges):
                continue
            count += 1
            if any(pairs(t) <= edges for t in combinations(v, 3)):
                continue
            require(len(edges) == n - 1 or (n == 4 and len(edges) == 4
                    and all(sum(x in e for e in edges) == 2 for x in v)), edges)
    print("Verified 4 matching decompositions, 56 + 462 five-sets,",
          trees, "labeled trees and", count, "connected small graphs.")


if __name__ == "__main__":
    check()
