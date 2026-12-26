"""Standalone check of the finite Latin squares accompanying SHARPER.md."""
import json
from pathlib import Path


def require(cond, message):
    if not cond:
        raise ValueError(message)


def verify(n, data):
    target = list(range(n))
    C, band, h = data["C"], data["band"], data["shift"]
    D = [[0]*n for _ in range(n)]
    for i, row in enumerate(band):
        require(len(row) == n, (n, "length"))
        D[i] = [d-i for d in row]
    if h is not None:
        extra = ([1, 1]+[2, 0]*(n//2-1), [2, 0]+[1]*(n-2), [0, 2]*(n//2))
        for i, row in enumerate(extra):
            D[len(band)+i] = [row[(x-h) % n]-i for x in target]
    L = [[(i+c+d) % n for c, d in enumerate(row)] for i, row in enumerate(D)]
    require(all(sorted(r) == target for r in L), (n, "rows"))
    require(all(sorted(c) == target for c in zip(*L)), (n, "columns"))
    require(sorted(C) == target, (n, "transversal columns"))
    require(sorted(L[i][c] for i, c in enumerate(C)) == target, (n, "symbols"))
    require(sum(map(min, D)) > -n//2 and sum(map(max, D)) == n//2, (n, "bounds"))
    p = sum(r.count(max(r)) == 1 for r in D)
    require(p >= n//4-1 and (n < 28 or 5*p >= n), (n, "pinned count"))
    return p


if __name__ == "__main__":
    cases = json.loads(Path(__file__).with_name("exceptions.json").read_text())
    require(set(map(int,cases)) == {12,16,18,20,22,24,26,30,32,36,38,42,46}, "coverage")
    for n, data in cases.items():
        print(n, verify(int(n), data))
