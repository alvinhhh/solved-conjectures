"""Test both directions against raw Catalan words and Dyck paths."""
from collections import Counter
from itertools import combinations, groupby
from math import comb


def require(ok, *data):
    if not ok:
        raise ValueError(data)


def words(n):
    if n == 1:
        yield (0,)
        return
    for w in words(n-1):
        for i in range(w[-1]+2):
            yield w + (i,)


def dyck(n, u=0, d=0, path=""):
    if d == n:
        yield path
        return
    if u < n:
        yield from dyck(n, u+1, d, path+"U")
    if d < u:
        yield from dyck(n, u, d+1, path+"D")


def nondecreasing(p):
    valley = height = 0
    for i, step in enumerate(p):
        if i and p[i-1:i+1] == "DU":
            if valley > height:
                return False
            valley = height
        height += 1 if step == "U" else -1
    return True


def path_stats(p):
    # Grow the maximal pyramid one step at a time and inspect its predecessor.
    weak = other = 0
    for i in range(1, len(p)):
        if p[i-1:i+1] != "UD":
            continue
        t = 1
        while i > t and i+t < len(p) and p[i-1-t] == "U" and p[i+t] == "D":
            t += 1
        if i == t or p[i-t-1] != "U":
            weak += 1
        else:
            other += 1
    return weak - 1, other


def encode(w):
    p = []
    t = htotal = 0
    while w != (0,):
        if w[1] == 0:
            t += 1
            w = w[1:]
            continue
        if 0 in w[1:]:
            j = w.index(0, 1)
            require(w[1:j] == (1,)*(j-1), w)
            h = j-1
            w = w[j:]
        else:
            h = 0
            w = tuple(i-1 for i in w[1:])
        p.extend(("U"*(t+1+h), "D"*(t+1)))
        htotal += h
        t = 0
    p.extend(("U"*(1+t), "D"*(1+t+htotal)))
    return "".join(p)


def decode(p):
    runs = [sum(1 for _ in g) for _, g in groupby(p)]
    w = (0,)*runs[-2]
    for j in range(len(runs)-4, -1, -2):
        u, d = runs[j:j+2]
        if u == d:
            w = (0,)*d + tuple(a+1 for a in w)
        else:
            w = (0,)*d + (1,)*(u-d) + w
    return w


def run_profile(p):
    """For each peak record the up length, non-weak flag and final up position."""
    r = [len(tuple(g)) for _, g in groupby(p)]
    up_index = 0
    for a, b in zip(r[::2], r[1::2]):
        up_index += a
        yield a, int(a > b), up_index


def cross_check(w, p, partner):
    profile = list(run_profile(p))
    a = Counter(partner)
    d = Counter(y for x, y in zip(partner, partner[1:]) if x > y)
    positions = [i for i, (x, y) in enumerate(zip(w, w[1:]), start=1) if x > y]
    require(len(profile) == max(partner)+1, w, partner, p)
    require([(a[i], d[i]) for i in range(len(profile))] ==
            [(u, b) for u, b, _ in profile], w, partner, p)
    require(positions == [j for _, b, j in profile if b], w, partner, p)
    require(max(partner) == w[-1]+len(positions), w, partner, p)


def check(n):
    source = {w for w in words(n)
              if not any(c < a < b for a, b, c in combinations(w, 3))}
    target = {p for p in dyck(n) if nondecreasing(p)}
    counts = Counter()
    for w in source:
        p = encode(w)
        require(p in target and decode(p) == w, w, p)
        k, d = w[-1], sum(a > b for a, b in zip(w, w[1:]))
        require(path_stats(p) == (k, d), w, p, k, d)
        counts[k, d] += 1
        positions = [i for i, (x, y) in enumerate(zip(w, w[1:]), start=1) if x > y]
        require(positions == [j for _, b, j in run_profile(p) if b], w, p)
    for p in target:
        w = decode(p)
        require(w in source and encode(w) == p, p, w)
    for k in range(n):
        for d in range(n):
            require(counts[k, d] == comb(k+d, d)*comb(n-1, k+2*d), n, k, d)
    print(n, len(source), len(target), len([x for x in counts.values() if x]))


if __name__ == "__main__":
    print("n avoiders paths last_descent_profiles")
    for n in range(1, 11):
        check(n)
