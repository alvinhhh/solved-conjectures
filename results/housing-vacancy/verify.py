"""Compare exact assignment optimization with direct Simpson blocking tests.

A row lists the labels of individual applicants for one unit. An assignment
uses a row-local applicant index, or None for a vacancy. Python 3.10+.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from random import Random


def require(ok, witness):
    if not ok:
        raise ArithmeticError(witness)


def loads(c, rows, a):
    d = list(c)
    for row, k in zip(rows, a, strict=True):
        if k is not None:
            d[row[k]] += 1
    return tuple(d)


def score(d):
    return Fraction(-sum(t*t for t in d), sum(d)**2) if sum(d) else Fraction(-2)


def stable(c, rows, a):
    before = score(loads(c, rows, a))
    for u, row in enumerate(rows):
        for k in range(len(row)):
            if k == a[u]:
                continue
            after = score(loads(c, rows, a[:u] + (k,) + a[u+1:]))
            if after > -2 and after >= before:
                return False
    return True


def hungarian(cost):
    """Rectangular minimum assignment, integer primal-dual augmentation."""
    if not cost:
        return ()
    n, m = len(cost), len(cost[0])
    left, right = [0]*(n+1), [0]*(m+1)
    owner, prev = [0]*(m+1), [0]*(m+1)
    for i in range(1, n+1):
        owner[0] = i
        slack, tree = [None]*(m+1), [False]*(m+1)
        j = 0
        while owner[j]:
            tree[j] = True
            r = owner[j]
            delta = None
            for k in range(1, m+1):
                if tree[k]:
                    continue
                reduced = cost[r-1][k-1] - left[r] - right[k]
                if slack[k] is None or reduced < slack[k]:
                    slack[k], prev[k] = reduced, j
                if delta is None or slack[k] < delta:
                    delta, nxt = slack[k], k
            for k in range(m+1):
                if tree[k]:
                    left[owner[k]] += delta
                    right[k] -= delta
                else:
                    slack[k] -= delta
            j = nxt
        while j:
            owner[j] = owner[prev[j]]
            j = prev[j]
    result = [None]*n
    for j, i in enumerate(owner[1:]):
        if i:
            result[i-1] = j
    require(sum(cost[i][k] for i, k in enumerate(result)) == -right[0], cost)
    return tuple(result)


def trials(c, rows):
    m = len(rows)
    labels = sorted({j for row in rows for j in row})
    return sorted({1 + m + max(c, default=0)} |
                  {c[j]+r for j in labels for r in range(m+1)})


def minimize(c, rows, x):
    m = len(rows)
    labels = sorted({j for row in rows for j in row})
    slots = [(j, 2*c[j]+2*r-1) for j in labels for r in range(1, m+1)]
    # One forbidden edge costs more than leaving the entire house vacant.
    bad = 2*x*m+1
    cost = []
    for u, row in enumerate(rows):
        freq = Counter(row)
        cost.append([w if freq[j] == 1 else bad for j, w in slots] +
                    [2*x if u == v else bad for v in range(m)])
    match = hungarian(cost)
    require(len(set(match)) == m, match)
    for u, k in enumerate(match):
        if k < len(slots):
            require(rows[u].count(slots[k][0]) == 1, (u, k))
        else:
            require(k == len(slots)+u, (u, k))
    return tuple(rows[u].index(slots[k][0]) if k < len(slots) else None
                 for u, k in enumerate(match))


def solve(c, rows):
    for x in trials(c, rows):
        a = minimize(c, rows, x)
        if stable(c, rows, a):
            return a
    return None


def audit(c, rows, counts):
    allowed = {}
    witnesses = set()
    for a in product(*[(None, *range(len(row))) for row in rows]):
        if stable(c, rows, a):
            witnesses.add(a)
        if all(k is None or row.count(row[k]) == 1
               for row, k in zip(rows, a, strict=True)):
            allowed[a] = sum(d*d for d in loads(c, rows, a))
    require(witnesses <= allowed.keys(), (c, rows))
    found = False
    for x in trials(c, rows):
        a = minimize(c, rows, x)
        obj = {b: q+2*x*b.count(None) for b, q in allowed.items()}
        best = min(obj.values())
        opts = {b for b, v in obj.items() if v == best}
        require(a in opts, (c, rows, x, a))
        counts['trials'] += 1
        counts['ties'] += len(opts) > 1
        if opts <= witnesses:
            require(len({loads(c, rows, b) for b in opts}) == 1, (c, rows, x))
            found = True
    require(found == bool(witnesses), (c, rows, 'no robust price'))
    out = solve(c, rows)
    require(out in witnesses if witnesses else out is None, (c, rows, out))
    counts['houses'] += 1
    counts['infeasible'] += not witnesses


def main():
    counts = Counter()
    audit((), (), counts)
    audit((), ((), ()), counts)
    domain = [tuple([0]*p+[1]*q) for p, q in product(range(3), repeat=2)]
    for m in range(4):
        for rows in combinations_with_replacement(domain, m):
            for c in product(range(3), repeat=2):
                audit(c, rows, counts)
    rng = Random(80117)
    for _ in range(180):
        c = tuple(rng.choice([0, 1, 3, 10**50, 10**50+1]) for _ in range(4))
        rows = tuple(tuple(rng.randrange(4) for _ in range(rng.randrange(5)))
                     for _ in range(rng.randrange(1, 6)))
        audit(c, rows, counts)
    # Empty house, equal-label replacement, tie on eviction and safe vacancy.
    require(not stable((0,), ((0,),), (None,)), 'empty')
    require(not stable((0,), ((0, 0),), (0,)), 'repeated')
    require(not stable((0, 0), ((0, 1),), (0,)), 'equal score')
    require(stable((1, 1), ((0, 0),), (None,)), 'strict loss')
    print('PASS', dict(sorted(counts.items())))


if __name__ == '__main__':
    main()
