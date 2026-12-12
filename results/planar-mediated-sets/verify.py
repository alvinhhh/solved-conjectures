"""Exact finite regression of the source definitions, independent of the proof."""
from itertools import combinations, product
from collections import Counter


def turn(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def inside(a, b, c, p):
    k = [turn(a,b,p), turn(b,c,p), turn(c,a,p)]
    return min(k) >= 0 or max(k) <= 0


def mid(s):
    even = [p for p in s if all(t%2 == 0 for t in p)]
    return {((a+c)//2, (b+d)//2) for (a,b),(c,d) in combinations(even,2)}


def endpoints(vertices, extra=()):
    a,b,c = vertices
    assert turn(a,b,c)
    base = set(vertices).union(extra)
    box = [range(min(v), max(v)+1) for v in zip(a,b,c)]
    full = {p for p in product(*box) if inside(a,b,c,p)}
    assert base <= full
    low = base | mid(base)
    cur = full
    while True:
        nxt = base | mid(cur)
        assert low <= nxt <= cur
        if cur == nxt:
            return low, cur, full
        cur = nxt


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization so all checks execute.")
    tally = Counter()
    for v in combinations(product(range(0,9,2),repeat=2),3):
        if not turn(*v):
            continue
        low,cur,full = endpoints(v)
        assert cur == low or cur == full
        tally['both' if low==full else ('H only' if cur==full else 'M only')] += 1
    assert tally == {"both": 320, "H only": 1612, "M only": 216}
    print('Noncollinear triples in {0,2,4,6,8}²', sum(tally.values()), dict(tally))
    v = ((8,2),(2,4),(0,0))
    low,cur,full = endpoints(v,[(4,2)])
    assert (2,2) in full-cur and (4,3) in cur-low
    print('With an extra generator', sorted(cur-low), sorted(full-cur))
    assert low < cur < full


if __name__ == '__main__':
    main()
