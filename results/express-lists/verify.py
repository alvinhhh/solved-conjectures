"""Exact tests for two-pointer back references. Standard library, Python 3.9+.

The tests check paths, ranks and storage. Python running times are unrelated
to the word-operation count in the proof.
"""

from bisect import bisect_left, bisect_right
from functools import lru_cache
from random import Random


def check(ok, *values):
    if not ok:
        raise ArithmeticError(values)


def zero_pair(x, bits):
    for i in range(0, bits, 2):
        if (x >> i) & 3 == 0:
            return i
    return None


def digit_rank(x, pairs):
    """Count smaller admissible digits lexicographically in base four."""
    bad = 0
    for i in reversed(range(pairs)):
        d = (x >> (2 * i)) & 3
        if not d:
            return x - bad
        bad += (d - 1) * 3**i
    raise ValueError("digit without a zero pair")


@lru_cache(None)
def tables(s, tail):
    p = 4**s
    counts = [0]
    for q in range(p):
        counts.append(counts[-1] + (zero_pair(q, 2*s) is None))
    valid = [i for i in range(p**tail) if zero_pair(i, 2*s*tail) is not None]
    return counts, valid


@lru_cache(maxsize=4096)
def select(z, s, chunks):
    """Use the two-candidate chunk rule, with a four-chunk suffix table."""
    p, t = 4**s, 3**s
    check(0 <= z < p**chunks - t**chunks, z, s, chunks)
    bad, valid = tables(s, min(4, chunks))
    v = 0
    for r in range(chunks-1, 3, -1):
        k = p**r
        q = z // k
        if z >= (q+1)*k - bad[q+1]*t**r:
            q += 1
        z -= q*k - bad[q]*t**r
        check(0 <= q < p and 0 <= z < k, q, z, r)
        v = v*p + q
        if bad[q] == bad[q+1]:
            return v*k + z
    return v*p**min(4, chunks) + valid[z]


class Blocks:
    def __init__(self, n, small=None):
        h = max(2, (n-1).bit_length())
        self.s, self.chunks = small or (((h-1).bit_length()+7)//8, 20)
        self.length = 2*self.s*self.chunks
        self.count = (h+self.length-1)//self.length
        self.block = self.length*self.count
        self.radix = (1 << self.length) - 3**(self.length//2)
        self.d = max(1, (self.count-1).bit_length())
        self.local = 4*(self.length+self.d)
        self.cap = n
        check(self.radix**self.count*self.block >= n, n, small)

    def digit(self, y, j):
        return select((y//self.radix**j) % self.radix, self.s, self.chunks)

    @lru_cache(maxsize=512)
    def label(self, y):
        return sum(self.digit(y, j) << (j*self.length) for j in range(self.count))

    def entrance(self, u, j):
        x = self.digit(max(0, u-1), j)
        return u*self.block + j*self.length + 1 + zero_pair(x, self.length)

    def left(self, y, i):
        j, bit = divmod(i, self.length)
        x = self.digit(y, j)
        check((x >> bit) & 1, x, i)
        w = ((x >> (bit+1)) << (bit+1)) + (1 << bit) - 1
        if zero_pair(w, self.length) is None:
            check(bit >= 2, bit)
            w -= 3
        factor = self.radix**j
        high = y//(factor*self.radix)
        return (high*self.radix + digit_rank(w, self.length//2)+1)*factor - 1

    def skip(self, x, growing=False):
        u, i = divmod(x, self.block)
        j, bit = divmod(i, self.length)
        if u and (self.digit(u-1, j) >> bit) & 1:
            return (self.left(u-1, i)+1)*self.block+i-1
        g = self.entrance(u, j)
        if x == g and j:
            return self.entrance(u, j-1)
        if x == g and growing:
            return 0
        k = j-1-self.d*(1 << (j % self.d))
        if x == g-1 and k >= 0:
            return self.entrance(u, k)
        return x-1

    def within(self, a, b):
        u = a//self.block
        check(a >= b and b//self.block == u, a, b)
        ports = [self.entrance(u, j) for j in range(self.count)]
        high = bisect_right(ports, a)-1
        low = bisect_left(ports, b)
        if high <= low:
            return list(range(a, b-1, -1))
        path = list(range(a, ports[high]-1, -1))
        q = max(0, (high-low-self.d)//self.d)
        for step in range(2*self.d):
            if high == low:
                break
            phase = high % self.d
            if step < self.d and (q >> phase) & 1:
                path.append(ports[high]-1)
                high -= self.d*(1 << phase)
            high -= 1
            check(high >= low, a, b, high)
            path.append(ports[high])
        check(high == low, a, b)
        path.extend(range(ports[low]-1, b-1, -1))
        return path

    def route(self, a, b):
        u, t = a//self.block, b//self.block
        if t == u:
            return self.within(a, b)
        path = self.within(a, u*self.block)
        path.append(u*self.block-1)
        if t+1 < u:
            target = self.label(t)
            for i in reversed(range(self.block)):
                y = path[-1]//self.block - 1
                prefix = self.label(y) >> i
                if prefix == target >> i:
                    path.append(path[-1]-1)
                else:
                    check(prefix == (target >> i)+1 and prefix & 1, y, t, i)
                    path.append(self.skip(path[-1]))
        check(path[-1] == (t+1)*self.block-1, a, b)
        return path + self.within(path[-1], b)[1:]


@lru_cache(maxsize=40)
def epoch(i):
    return Blocks(1 << i)


def to_first(a):
    i = a.bit_length()-1
    f = epoch(i)
    x = a-(1 << i)
    u = x//f.block
    if x < f.entrance(u, 0):
        if u == 0:
            return list(range(x, -1, -1))
        path = list(range(x, u*f.block-2, -1))
        path.extend(f.within(path[-1], f.entrance(u-1, 0))[1:])
    else:
        path = f.within(x, f.entrance(u, 0))
    return path + [0]


def growing_skip(a):
    i = a.bit_length()-1
    if a == 1 << i:
        return a//2
    return (1 << i) + epoch(i).skip(a-(1 << i), True)


def growing_route(a, b):
    if a == b:
        return [a]
    i, j = a.bit_length()-1, b.bit_length()-1
    start = 1 << i
    if i == j:
        return [u+start for u in epoch(i).route(a-start, b-start)]
    p = [u+start for u in to_first(a)]
    while i > j+1:
        i -= 1
        p.append(1 << i)
    p.append(p[-1]-1)
    if j >= 0:
        p.extend(u+(1 << j) for u in epoch(j).route((1 << j)-1, b-(1 << j))[1:])
    return p


def audit(path, a, b, jump, limit):
    check(path[0] == a and path[-1] == b and len(path)-1 <= limit, a, b, len(path), limit)
    for v, w in zip(path, path[1:]):
        check(b <= w < v and (w == v-1 or jump(v) == w), a, b, v, w)


def live(n, jump, limit):
    last = {}
    for i in range(1, n):
        t = jump(i)
        check(0 <= t < i, t, i)
        last[t] = i
        last[i-1] = i
    delta = [0]*(n+1)
    for t, until in last.items():
        delta[t] += 1
        delta[until] -= 1
    size = 0
    for t in range(n):
        size += delta[t]
        check(size <= limit, t, size, limit)


def all_pairs(n, jump, limit):
    """Independent dynamic programming on actual pointer targets."""
    edges = [0] + [jump(i) for i in range(1, n)]
    live(n, jump, limit)
    for b in range(n):
        dist = [n+1]*n
        dist[b] = 0
        for a in range(b+1, n):
            dist[a] = min(dist[a-1], dist[edges[a]])+1
            check(dist[a] <= limit, n, a, b)
    return n*(n-1)//2


def main():
    rng = Random(233)
    cases = 0
    for chunks in (5, 6, 8):
        wanted = [z for z in range(4**chunks) if zero_pair(z, 2*chunks) is not None]
        for rank, z in enumerate(wanted):
            check(select(rank, 1, chunks) == z, rank, z)
            check(digit_rank(z, chunks) == rank, rank, z)
        cases += len(wanted)
    for s in (1, 2):
        r = 4**(20*s)-3**(20*s)
        for rank in [0, 1, r-2, r-1] + [rng.randrange(r) for _ in range(3000)]:
            x = select(rank, s, 20)
            check(digit_rank(x, 20*s) == rank, x, rank)
            cases += 1
    graphs = routes = 0
    for n, small in ((1, None), (81, None), (821, None), (1991, (1, 2)), (2115, (1, 3))):
        f = Blocks(n, small)
        limit = f.block + 2*f.local + 1
        graphs += all_pairs(n, f.skip, limit)
        live(n, f.skip, 2*f.block+2)
        for a in range(n):
            for b in {0, a, max(a-1, 0), rng.randrange(a+1)}:
                audit(f.route(a, b), a, b, f.skip, limit)
                routes += 1
    for h in [41, 81, 129, 239, 257, 511, 771, 1322]:
        n = 1 << h
        f = Blocks(n)
        for _ in range(12):
            a = rng.randrange(n//2, n)
            b = rng.randrange(a+1)
            audit(f.route(a, b), a, b, f.skip, f.block+2*f.local+1)
            routes += 1
            top = f.block-1
            bot = rng.randrange(f.block)
            audit(f.within(top, bot), top, bot, f.skip, f.local)
            routes += 1
    graphs += all_pairs(2200, growing_skip, 160)
    live(2200, growing_skip, 2*epoch(11).block+4)
    for i in list(range(15)) + [85, 191, 390]:
        for a in [1 << i, (2 << i)-1] + [rng.randrange(1 << i, 2 << i) for _ in range(8)]:
            for b in {0, 1 << i, (1 << i)-1, a, rng.randrange(a+1)}:
                limit = i+4*epoch(i).local+3*epoch(i).length+6
                audit(growing_route(a, b), a, b, growing_skip, limit)
                routes += 1
    print(f"{cases} rank checks, {graphs} shortest distances, {routes} explicit paths passed")


if __name__ == "__main__":
    main()
