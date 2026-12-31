"""The six-pair section obstruction. All transforms are unnormalized."""
from collections import defaultdict
from itertools import combinations, product


X = range(32)
LABELS = (1, 2, 4, 8, 16, 0)
CUTS = (1, 2, 4, 8, 16, 31)


def check(condition, *data):
    if not condition:
        raise ArithmeticError(data)


def sign(x):
    return 1 - 2 * (x.bit_count() % 2)


def walsh(a):
    a = list(a)
    for b in (1, 2, 4, 8, 16):
        for i in X:
            if not i & b:
                a[i], a[i | b] = a[i] + a[i | b], a[i] - a[i | b]
    return a


def support(c, d):
    return {i for i in X if c[i] + d[i]} | {i + 32 for i in X if d[i] != c[i]}


def possible_images():
    """Multiplicities of the other 20 points on five binary coordinates."""
    c = [12 - 4 * i.bit_count() for i in X]
    fixed = (3, 5, 9, 17)
    varying = [i for i in X if abs(c[i]) == 4 and i not in fixed]
    for values in product((4, -4), repeat=len(varying)):
        d = [0] * 32
        d[0] = 20
        for i in fixed:
            d[i] = 4
        for i, v in zip(varying, values):
            d[i] = v
        # An even-frequency transform gives the sum at antipodal labels.
        if any(x < 0 or x % 16 for x in walsh(d)):
            continue
        allowed = {i for i in X if i.bit_count() == 3}
        for a, b, f in combinations(CUTS, 3):
            # A coherent choice on the three pair sums forbids the triple.
            edges = (a ^ b, b ^ f, f ^ a)
            if sum(c[i] != d[i] for i in edges) % 2 == 0:
                allowed.discard(a ^ b ^ f)
        allowed = sorted(allowed)
        for entries in product((0, 8, -8), repeat=len(allowed)):
            for i, v in zip(allowed, entries):
                d[i] = v
            raw = walsh(d)
            if any(x < 0 or x % 32 for x in raw):
                continue
            n = tuple(x // 32 for x in raw)
            check(sum(n) == 20 and walsh(n) == d)
            yield n


def permutations():
    """Each generator just renames the labels or translates the opposite side."""
    for b in LABELS[:-1]:
        yield tuple(i ^ b for i in X)
    for j in range(5):
        t = list(LABELS)
        t[j], t[j+1] = t[j+1], t[j]
        p = []
        for i in X:
            y = t[-1]
            for b, z in zip(LABELS, t):
                if b & i:
                    y ^= z ^ t[-1]
            p.append(y)
        check(set(p) == set(X) and [p[i] for i in LABELS] == t)
        yield tuple(p)


def representatives(images):
    moves = list(permutations())
    seen = set()
    for n in sorted(images):
        if n in seen:
            continue
        yield n
        todo = [n]
        seen.add(n)
        while todo:
            old = todo.pop()
            for p in moves:
                new = tuple(old[i] for i in p)
                if new not in seen:
                    seen.add(new)
                    todo.append(new)
    check(images <= seen)


def halves(n, indices):
    for counts in product(*(range(n[i]+1) for i in indices)):
        u = 0
        for i, k in zip(indices, counts):
            if k % 2:
                u ^= i
        yield sum(counts) % 4, u, counts


def refinements(n, v):
    """Choose the points with new bit one, using all allowable sign changes."""
    # The two unsplit labels differ by v. Affine flips on the other side
    # whose linear part kills v preserve their normalization.
    flips = [f for f in range(64) if sign(f & v) == 1]
    free = []
    for i in X:
        if n[i] == 0:
            continue
        keep = [f for f in flips if sign(f & (i | 32)) == 1]
        if n[i] == 1 and len(keep) < len(flips):
            flips = keep
        else:
            free.append(i)
    # All signed sums must be multiples of eight.
    # This enforces weight 0 mod 4 and point sum 31 xor v on this side.
    j = len(free) // 2
    left = defaultdict(list)
    for w, u, counts in halves(n, free[:j]):
        left[w, u].append(counts)
    for w, u, counts in halves(n, free[j:]):
        for first in left.get((-w % 4, u ^ 31 ^ v), ()):
            r = list(n)
            for i, m in zip(free, first + counts):
                r[i] -= 2 * m
            yield r


def viable(n, lines, a, b):
    c = [2 * (sign(i & a) + sign(i & b)) for i in X]
    for row in refinements(n, a ^ b):
        d = walsh(row)
        if any(abs(d[i]) not in ((4,) if c[i] else (0, 8)) for i in X):
            continue
        s = support(c, d)
        # A translate in the new frequency coset, over a supported plane,
        # gives the seven nonzero members of a three-space.
        if not any(t ^ u in s and t ^ v in s and t ^ w in s
                   for u, v, w in lines for t in s):
            return True
    return False


def test(n):
    s = support([12 - 4 * i.bit_count() for i in X], walsh(n)) - {0}
    lines = [(i, j, i ^ j) for i, j in combinations(sorted(s), 2)
             if j < i ^ j and i ^ j in s]
    edges = [(a, b) for a, b in combinations(LABELS, 2) if viable(n, lines, a, b)]
    missing = set(LABELS).difference(*(set(e) for e in edges))
    check(missing, n, edges)
    print(''.join(map(str, n)), 'possible pairs', edges, 'isolated', sorted(missing))


if __name__ == '__main__':
    images = set(possible_images())
    reps = list(representatives(images))
    check(images and reps)
    print(len(images), 'normalized projections,', len(reps), 'classes')
    for image in reps:
        test(image)
