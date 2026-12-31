"""Check fixed composites in a free action and the finite matrix distance formula."""
from collections import deque
from itertools import product


def require(cond, *args):
    if not cond:
        raise ValueError(args)


def compose(f, g):
    return tuple(g[t] for t in f)


def orbit_example():
    # The last bit records which of two points in the named or free orbit.
    def lift(tail):
        table = (0, 0, 0, 0) + tail
        return tuple(2*table[x//2] + x % 2 for x in range(16))

    a, g, h, b = [lift(t) for t in ((1, 1, 3, 3), (1, 3, 1, 3),
                                    (1, 2, 2, 3), (2, 1, 3, 2))]
    s = tuple(x ^ 1 for x in range(16))
    v = tuple(x if x < 8 else x % 2 for x in range(16))
    for f in (a, g, h, b, v):
        require(f[:2] == (0, 1) and compose(f, s) == compose(s, f), "action", f)
    collapse = tuple(x % 2 for x in range(16))
    for f, k in product((a, g, h, b), repeat=2):
        require(compose(f, k) == collapse, f, k)
    pairs = set(zip(a, g)) | set(zip(h, b))
    diagonal = {(0, 0), (1, 1)}
    require(diagonal <= pairs and len(pairs) == 18, "size")
    free = pairs - diagonal
    require({(s[x], s[y]) for x, y in free} == free, "invariance")
    require(len({min((x, y), (s[x], s[y])) for x, y in free}) == 8, "orbits")
    for f in (a, b):
        require(compose(f, v) == f and compose(v, f) == collapse, "other witness")
    print("two moving constants: stage requires 8 free orbits, carrier has 7")
    print("different witnesses give a two-step ladder on the carrier")


def partitions(n, cap):
    if not n:
        yield ()
    for i in range(min(cap, n), 0, -1):
        for tail in partitions(n-i, i):
            yield (i,) + tail


def rank(vectors):
    pivots = {}
    for x in vectors:
        while x:
            j = x.bit_length()
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def check_blocks(left, right, n, m):
    # Zero is a formal zero vector. Each other index names a basis vector.
    a, b, g, h = [0], [0], [0], [0]
    i = j = 0
    for k, l in zip(left, right):
        r = max(0, k-l)
        for t in range(1, k+1):
            a.append(i+t-1 if t > 1 else 0)
            g.append(j+t-r if t > r else 0)
        for t in range(1, l+1):
            b.append(j+t-1 if t > 1 else 0)
            h.append(i+t-(m-r) if t > m-r else 0)
        i, j = i+k, j+l
    require(compose(a, g) == compose(g, b) and compose(b, h) == compose(h, a), left, right)
    aa = bb = [tuple(range(n+1))]
    for _ in range(m):
        aa = aa + [compose(aa[-1], a)]
        bb = bb + [compose(bb[-1], b)]
    require(compose(g, h) == aa[m] and compose(h, g) == bb[m], left, right, m)
    bit = [0] + [1 << k for k in range(n)]
    dims = []
    for t in range(m+1):
        vectors = [bit[x] | (bit[y] << n) for x, y in zip(aa[t], g)]
        vectors += [bit[x] | (bit[y] << n) for x, y in zip(h, bb[m-t])]
        dims.append(rank(vectors))
    require(dims[0] == dims[-1] == n and max(dims) == n, "width", dims)
    require(all(2*dims[k] <= dims[k-1]+dims[k+1] for k in range(1, m)), "convexity", dims)


def check_distances():
    total = 0
    for n in range(1, 11):
        shapes = [p+(0,)*(n-len(p)) for p in partitions(n, n)]
        # Flanders adjacency at the level of partitions.
        neighbors = {a: [b for b in shapes if all(abs(i-j) <= 1 for i, j in zip(a, b))]
                     for a in shapes}
        for a in shapes:
            distance = {a: 0}
            queue = deque([a])
            while queue:
                state = queue.popleft()
                for b in neighbors[state]:
                    if b not in distance:
                        distance[b] = distance[state]+1
                        queue.append(b)
            for b in shapes:
                delta = max(abs(i-j) for i, j in zip(a, b))
                require(distance[b] == delta, "partition distance", a, b)
                check_blocks(a, b, n, max(delta, 1))
                total += 1
    print(f"{total} ordered partition pairs through size 10: distances, lag pairs and stage dimensions pass")


if __name__ == "__main__":
    orbit_example()
    check_distances()
