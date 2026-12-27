"""Finite tests of the product embeddings and the exceptional cylinder."""
from collections import Counter
from itertools import combinations, product

stats = Counter()


def require(ok, info):
    if not ok:
        raise ArithmeticError(info)


def field(p, k):
    """Compare ordered difference classes before choosing the factor graphs."""
    words = list(product(range(p), repeat=k))
    label = {w: w + (sum(i * i for i in w) % p,) for w in words}
    used = {}
    for x, y in product(words, repeat=2):
        d = tuple((i - j) % p for i, j in zip(label[x], label[y]))
        changes = [i for i in range(k) if x[i] != y[i]]
        signature = None
        if len(changes) == 1:
            i = changes[0]
            signature = (i, x[i], y[i])
            s = d[k] * pow(d[i], -1, p)
            inv = pow(2, -1, p)
            require(((s + d[i])*inv % p, (s - d[i])*inv % p) == (x[i], y[i]), d)
        require(used.setdefault(d, signature) == signature, (x, y))
        require((not any(d)) == (x == y), (x, y))
        stats["field ordered pairs"] += 1
    require(sum(v is not None for v in used.values()) == k*p*(p-1), (p, k))


def grids(a, b):
    m = a*b + a + b
    labels = {(u, v): u+(a+1)*v for u in range(a) for v in range(b)}
    require(len(set(labels.values())) == a*b and max(labels.values()) < m, (a, b))
    targets = {1, m-1, a+1, m-a-1}
    for x, y in combinations(labels, 2):
        edge = abs(x[0]-y[0]) + abs(x[1]-y[1]) == 1
        require(edge == ((labels[x]-labels[y]) % m in targets), (a, b, x, y))
        stats["grid pairs"] += 1


def exceptional():
    """Independent exclusion by induced degree sequence, then exact isomorphism."""
    vertices = list(product(range(3), range(4)))
    target = {u: {v for v in vertices
                  if (u[0] == v[0] and (u[1]-v[1]) % 4 in (1, 3)) or
                  (u[1] == v[1] and abs(u[0]-v[0]) == 1)}
              for u in vertices}
    degrees = sorted(map(len, target.values()))
    order = sorted(target, key=lambda u: -len(target[u]))

    def embeds(H, mapping, free):
        if not free:
            return True
        u = order[len(mapping)]
        for w in sorted(free):
            if len(H[w]) != len(target[u]):
                continue
            if all((y in H[w]) == (x in target[u]) for x, y in mapping.items()):
                if embeds(H, {**mapping, u: w}, free-{w}):
                    return True
        return False

    def connection_sets(m):
        # Both orders are squarefree. Enumerate every symmetric subset.
        pairs = sorted({tuple(sorted({x, m-x})) for x in range(1, m)})
        for bits in product((0, 1), repeat=len(pairs)):
            yield {u for take, pair in zip(bits, pairs) if take for u in pair}

    for m in (14, 15):
        for S in connection_sets(m):
            if len(S) < 4:
                continue
            # A translate puts one missing vertex at zero.
            for other in combinations(range(1, m), m-13):
                present = set(range(1, m))-set(other)
                H = {x: {(x+s) % m for s in S} & present for x in present}
                stats["cylinder subsets"] += 1
                if sorted(map(len, H.values())) != degrees:
                    continue
                stats["cylinder degree matches"] += 1
                require(not embeds(H, {}, present), (m, S, other))
    # Positive control for the same backtracking code.
    H = {4*i+j: {4*u+v for u, v in target[i, j]} for i, j in vertices}
    require(embeds(H, {}, set(H)), "missed relabeling")
    stats["positive controls"] += 1


def cylinders():
    for a in range(3, 10):
        for b in range(1, 13):
            vertices = list(product(range(a), range(b)))
            for x, y in combinations(vertices, 2):
                i, j = x
                u, v = y
                e = ((abs(i-u) == 1 and j == v) or
                     (i == u and abs(j-v) in {1, b-1}))
                gen = set()
                for sign in (1, -1):
                    gen.add((sign % (a+1), 0))
                    if b > 1:
                        gen.add((0, sign % b))
                require(e == (((i-u) % (a+1), (j-v) % b) in gen), (a, b, x, y))
                stats["cylinder pairs"] += 1


def main():
    for p, k in [(3, 2), (5, 2), (7, 2), (11, 2), (13, 2), (17, 2),
                 (3, 3), (3, 4), (5, 3), (7, 3)]:
        field(p, k)
    # A nonedge on the same axis collides with an edge if the checksum is omitted.
    require((1-0) % 5 == (2-1) % 5 and (1-0) % 5 != (4-1) % 5,
            "missing-coordinate control")
    stats["negative controls"] += 1
    for a in range(3, 18):
        for b in range(3, 18):
            grids(a, b)
    cylinders()
    exceptional()
    for key, value in sorted(stats.items()):
        print(key, value)


if __name__ == "__main__":
    main()
