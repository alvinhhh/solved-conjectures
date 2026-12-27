"""Finite checks for the cyclic host gap. Python standard library only."""

from collections import Counter, defaultdict
from itertools import permutations, product

counts = Counter()


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def host(moduli):
    points = list(product(*(range(m) for m in moduli)))
    index = {x: j for j, x in enumerate(points)}
    sub = [[index[tuple((x - y) % m for x, y, m in zip(a, b, moduli))]
            for b in points] for a in points]
    return sub


def additive(f, sub, h, block):
    """Enumerate the entire encoding, including the equal-difference diagonal."""
    fibers = defaultdict(list)
    for i, j in product(block, repeat=2):
        fibers[i ^ j, sub[f[i]][f[j]]].append((i, j))
    energy = 0
    code = Counter()
    for rep in fibers.values():
        energy += len(rep) ** 2
        for (x, y), (z, w) in product(rep, repeat=2):
            d, b = z ^ y, sub[f[z]][f[y]]
            require(d ^ w == x, "first-coordinate recovery")
            require(sub[b][f[w]] == sub[sub[f[x]][f[y]]][f[y]],
                    "second-coordinate recovery")
            code[d, b, w] += 1
    require(max(code.values()) <= h, "too many preimages per record")
    size = len(block)
    require(size**4 <= energy * len(fibers), "lower energy")
    require(energy <= h * len(fibers) * size, "upper energy")
    require(size**3 <= h * len(fibers)**2, "support")
    counts["difference sets"] += 1
    counts["encoded quadruples"] += energy
    return fibers


def components(f, sub, sample):
    """Compare the row partition with direct assignment of host differences."""
    n = len(f)
    parent = list(range(n))

    def root(a):
        while parent[a] != a:
            a = parent[a]
        return a

    seen = {}
    pairs = []
    for x, y in product(sample, repeat=2):
        if x == y:
            continue
        a, b = x ^ y, sub[f[x]][f[y]]
        other = seen.setdefault(b, a)
        parent[root(other)] = root(a)
        pairs.append((a, b))
    parts = Counter(root(a) for a in range(1, n))
    incident = sum(k for k in parts.values() if k > 1)
    require(2 * len(parts) + incident <= 2 * (n - 1), "components")
    if n <= 8:
        compatible = 0
        for bits in range(1 << (n - 1)):
            colors = {}
            for a, b in pairs:
                color = (bits >> (a - 1)) & 1
                if colors.setdefault(b, color) != color:
                    break
            else:
                require(all(colors[sub[0][b]] == v for b, v in colors.items()),
                        "connection set symmetry")
                compatible += 1
        counts["color assignments"] += 1 << (n - 1)
        require(compatible == 1 << len(parts), "coloring count")
    counts["restrictions"] += 1


def check(f, sub):
    n = len(f)
    m = len(sub)
    h = sum(sub[0][x] == x for x in range(m))
    require(len(set(f)) == n, "labels")
    counts["injections"] += 1
    fibers = additive(f, sub, h, range(n))
    if n == 4:
        for mask in range(1, (1 << n) - 1):
            additive(f, sub, h, [i for i in range(n) if mask >> i & 1])

    cols = defaultdict(Counter)
    for (a, b), rep in fibers.items():
        cols[b][a] = len(rep)
    for rank in (min, max):
        prediction = {b: rank(a for a in col if col[a] == max(col.values()))
                      for b, col in cols.items()}
        correct = [{y for y in range(n) if prediction[sub[f[x]][f[y]]] == x ^ y}
                   for x in range(n)]
        total = sum(map(len, correct))
        require(total == sum(max(col.values()) for col in cols.values()), "plurality")
        for (a, b), rep in fibers.items():
            if a == prediction[b]:
                continue
            alternatives = [p for t in cols[b] if t != a for p in fibers[t, b]]
            size = sum(cols[b].values())
            require(2 * len(alternatives) >= size, "second row")
            used = set()
            for x, y in alternatives:
                if x not in used and y not in used:
                    used.update((x, y))
            require(2 * len(used) >= len(alternatives), "matching")
            counts["incorrect cells"] += 1
        if 4 * total < 3 * n * n:
            counts["low prediction"] += 1
            continue
        counts["high prediction"] += 1
        block = [x for x in range(n) if 8 * len(correct[x]) >= 5 * n]
        require(3 * len(block) >= n, "dense rows")
        support = additive(f, sub, h, block)
        witnesses = {}
        for d, rep in support.items():
            x, y = rep[0]
            common = correct[x] & correct[y]
            require(4 * len(common) >= n, "common partners")
            for z in common:
                b, c = sub[f[x]][f[z]], sub[f[y]][f[z]]
                require((b, c) not in witnesses, "reused code")
                require((prediction[b] ^ prediction[c], sub[b][c]) == d, "decoder")
                witnesses[b, c] = d
        require(n * len(support) <= 4 * m**2, "difference witnesses")
        require(n**5 <= 432 * m**4 * h, "host lower bound")
    masks = range(1 << n) if n == 4 else [0, 1, 13, 63, 85, (1 << n) - 1]
    for mask in masks:
        components(f, sub, [x for x in range(n) if mask >> x & 1])


def main():
    for shape in [(4,), (5,), (6,), (7,), (8,), (2, 2), (2, 4), (2, 2, 2)]:
        sub = host(shape)
        # Exhaustive on four vertices after translating the zero label to zero.
        for tail in permutations(range(1, len(sub)), 3):
            check((0,) + tail, sub)
    for n in (8, 16):
        for shape in [(n,), (n + 1,), (2, n // 2), (2,) * (n.bit_length() - 1)]:
            sub = host(shape)
            for shift in range(n.bit_length() - 1):
                label = tuple((x ^ ((x << shift) & (n - 1))) if shift else x
                              for x in range(n))
                check(label, sub)
    # On the Boolean group with identity labels, omitting h would be false.
    sub = host((2, 2, 2))
    identity = additive(tuple(range(8)), sub, 8, range(8))
    require(len(identity)**2 < 8**3 == 8 * len(identity)**2, "torsion control")
    require(counts["high prediction"] and counts["low prediction"], "density cases")
    for name in sorted(counts):
        print(name, counts[name])
    print("PASS")


if __name__ == "__main__":
    main()
