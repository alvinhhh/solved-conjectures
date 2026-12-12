"""Finite illustrations of the global infinity-delta interval argument.

Only (4, 6, 51) has a global cutoff here. At fixed third coordinate c the
trade 3*4 = 2*6 connects the layer by changes of peak at most 3. Normalize
the second coordinate to 0 or 1. For x >= 780 the first or third coordinate
must be at least 15, since 14*4 + 6 + 14*51 = 776. For c >= 2, replacing two
51s with seventeen 6s now changes the peak by at most 3. Repetition joins
every layer to the same bottom layer, as x fixes c modulo 2.
"""
from collections import Counter
from functools import cache
from math import gcd, prod

# Parameters a, b, and the inclusive upper endpoint of the sampled elements.
CASES = (
    ((2,), (5,), 140),
    ((3, 2), (5, 3), 180),
    ((2, 2), (3, 17), 779),
    ((2, 7, 2), (3, 17, 7), 1200),
    ((2, 2, 2), (3, 17, 5), 720),
    ((2, 3, 2, 3), (5, 7, 11, 5), 4800),
)


def require(condition, *data):
    if not condition:
        raise ValueError(data)


def gaps(lengths):
    ordered = sorted(set(lengths))
    return set(zip(ordered, ordered[1:]))


def check(a, b, limit):
    n = len(a)
    require(n == len(b) and n > 0, a, b)
    for i in range(n):
        require(1 < a[i] < b[i] and all(gcd(a[i], c) == 1 for c in b[:i+1]), a, b)
    w = tuple(prod(b[:i]) * prod(a[i:]) for i in range(n+1))
    beta = tuple(w[i] * b[i] for i in range(n))
    require(all(beta[i] == w[i+1] * a[i] for i in range(n)), w)

    @cache
    def fiber(k, x):
        """All factorizations using only weights indexed 0 through k."""
        if k == 0:
            q, r = divmod(x, w[0])
            return () if r else ((q,),)
        return tuple(z + (c,) for c in range(x // w[k] + 1)
                     for z in fiber(k-1, x - c*w[k]))

    def adjacent(x):
        return gaps(map(max, fiber(n, x)))

    for d in range(1, b[0]+1):
        t = b[0]**2 - d
        require((t, t+d) in adjacent(t*w[1]), w, d)

    def walk(i, d):
        """Check the translated prefix minima and the gaps they realize."""
        A, B = a[i], b[i]
        previous = {}
        witnessed = set()
        for t in range(A, B+1):
            y = beta[i] + t*w[0]
            M = min(map(max, fiber(i, y)))
            require(all(v <= max(s, M) for s, v in previous.items()), w, y, i)
            previous[t] = M
            for z in fiber(n, y):
                mass = sum(w[j]*z[j] for j in range(i+1))
                require(mass == y or (mass == t*w[0] and max(z) <= t), w, y, z)
            if M > t:
                require((t, M) in adjacent(y), w, y, t, M)
                witnessed.add(M-t)
        H = [max(0, v-t) for t, v in previous.items()]
        require(H[0] >= d and H[-1] == 0, w, i, H)
        require(all(0 <= u-v <= 1 for u, v in zip(H, H[1:])), w, i, H)
        require(set(range(1, d+1)) <= witnessed, w, i, d)

    counts = Counter()
    large = {}
    bare = set()
    for x in range(limit+1):
        for p, q in adjacent(x):
            d = q-p
            require(d <= max(b), w, x, d)
            if d <= b[0]:
                continue
            large.setdefault(d, []).append(x)
            low = [z for z in fiber(n, x) if max(z) <= p]
            high = [z for z in fiber(n, x) if max(z) >= q]
            shared = next((j for j in range(n+1) if any(z[j] for z in low)
                           and any(z[j] for z in high)), None)
            if shared is not None:
                y = x - w[shared]
                require(0 <= y < x, w, x, shared)
                require(any(u <= p and v >= q-1 for u, v in adjacent(y)), w, x, p, q)
                counts['descent'] += 1
            else:
                # The earliest crossing can precede another cut of identical value.
                i = next(k for k in range(n)
                         if any(max(z) <= p for z in fiber(k+1, x))
                         and any(max(z) >= q for z in fiber(k+1, x)))
                require(i > 0 and x == beta[i] and a[i] <= p < q <= b[i], w, x, i)
                require(all(max(z) >= q for z in fiber(i, x)), w, x, i)
                walk(i, d)
                bare.add((x, p, q, i))
                counts['walk'] += 1

    if w == (4, 6, 51):
        require(limit == 779 and large[10] == [108, 112, 116], w)
        require(max(large) == 10 and max(large[9]) == 281, w)
        require(max(max(xs) for xs in large.values()) == 666, w)
    if w == (28, 42, 102, 357):
        require(beta[1] == beta[2] == 714, w)
        require({(714, 2, 7, 2), (714, 7, 11, 1)} <= bare, w)
    print(f'{w}  x=0..{limit}  gaps above {b[0]}: {sorted(large)}'
          f'  descents={counts["descent"]}  walks={counts["walk"]}')
    fiber.cache_clear()
    return counts


if __name__ == '__main__':
    total = sum((check(*case) for case in CASES), Counter())
    require(total['descent'] > 0 and total['walk'] > 0, total)
