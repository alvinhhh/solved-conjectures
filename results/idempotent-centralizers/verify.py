"""Direct finite checks for conjugacy in centralizers of idempotents."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, prod


def check(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def mul(f, g):
    return tuple(g[x] for x in f)


def points(e):
    return range(len(e))


def maps(e, domain, codomain):
    """All e-preserving functions between two unions of pointed subsets."""
    roots = sorted(set(domain) & set(e))
    others = sorted(set(domain) - set(e))
    targets = sorted(set(codomain) & set(e))
    for images in product(targets, repeat=len(roots)):
        f = dict(zip(roots, images))
        choices = [[y for y in codomain if e[y] == f[e[x]]] for x in others]
        for values in product(*choices):
            yield {**f, **dict(zip(others, values))}


def pass_capacity(e, a, b, g, h):
    """The demands on the b side, using actual target-fibre capacities."""
    missing = set()
    supplied = {(e[y], h[y]) for y in h}
    for x in points(e):
        if (g[e[x]], a[x]) not in supplied:
            missing.add((g[e[x]], a[x]))
    need = Counter((s, g[t]) for s, t in missing)
    room = Counter((e[y], b[y]) for y in points(e) if y not in h)
    return all(n <= room[key] for key, n in need.items())


def prescriptions(e, a, g, h):
    outside = [x for x in points(e) if x not in g]
    choices = [[None] + [z for z in h if e[z] == g[e[x]] and h[z] == a[x]]
               for x in outside]
    for seq in product(*choices):
        yield {x: z for x, z in zip(outside, seq) if z is not None}


def extensions(e, a, g, h, left, right):
    args = Counter((g[e[x]], a[x]) for x in points(e) if x not in g and x not in left)
    optional = Counter((e[y], t) for y, t in h.items())
    required = Counter((e[y], t) for y, t in right.items())
    count = 1
    for key in args.keys() | required.keys():
        n, c, k = args[key], optional[key], required[key]
        count *= sum((-1)**j * comb(k, j) * (c+k-j)**n for j in range(k+1))
    return count


def core_count(e, a, b, families):
    left = frozenset(a) | frozenset(e)
    right = frozenset(b) | frozenset(e)
    count = 0
    passes = 0
    for g in families(left, right):
        if not all(g[a[x]] == b[g[x]] for x in left):
            continue
        for h in families(right, left):
            if not (all(h[g[x]] == a[x] for x in left)
                    and all(g[h[y]] == b[y] for y in right)):
                continue
            capacity = pass_capacity(e, a, b, g, h) and pass_capacity(e, b, a, h, g)
            subtotal = sum(extensions(e, a, g, h, lp, rp) * extensions(e, b, h, g, rp, lp)
                           for lp, rp in product(prescriptions(e, a, g, h),
                                                 prescriptions(e, b, h, g)))
            check(capacity == (subtotal > 0), "capacity", e, a, b, g, h)
            count += subtotal
            passes += capacity
    return count, passes


def direct(e):
    carrier = tuple(points(e))
    full = [tuple(f[i] for i in carrier) for f in maps(e, carrier, carrier)]
    check(all(mul(e, f) == mul(f, e) for f in full))
    check(len(full) == len(set(full)))
    check(len(full) == prod(sum(e.count(s)**(e.count(r)-1) for s in set(e)) for r in set(e)))
    swaps = Counter()
    for u in full:
        for v in full:
            swaps[mul(u, v), mul(v, u)] += 1
    return full, swaps


def orbits(e, full):
    units = [f for f in full if len(set(f)) == len(f)]
    ids = {}
    for a in full:
        if a in ids:
            continue
        for u in units:
            inverse = tuple(u.index(i) for i in points(e))
            ids[mul(mul(inverse, a), u)] = a
    return ids


def component_counts(e, full, swaps):
    # Every vertex belongs to the component of its stable permutation system.
    parent = {a: a for a in full}

    def find(a):
        while parent[a] != a:
            a = parent[a]
        return a

    for a, b in swaps:
        parent[find(a)] = find(b)

    def cycles(subset, f):
        remaining = set(subset)
        while remaining:
            x = min(remaining)
            orbit = []
            while x in remaining:
                remaining.remove(x)
                orbit.append(x)
                x = f[x]
            check(x == orbit[0])
            yield orbit

    def signature(a):
        stable = set(points(e))
        for _ in points(e):
            stable = {a[x] for x in stable}
        labels = []
        for roots in cycles(stable & set(e), a):
            powers = tuple(points(e))
            for _ in roots:
                powers = mul(powers, a)
            fibre = {x for x in stable if e[x] == roots[0] and x != roots[0]}
            labels.append((len(roots), tuple(sorted(map(len, cycles(fibre, powers))))))
        return tuple(sorted(labels))

    pairs = {(find(a), signature(a)) for a in full}
    check(len(pairs) == len({x for x, _ in pairs}) == len({y for _, y in pairs}))
    return len(pairs)


def coefficient_count(e):
    roots = set(e)
    n = len(roots)
    caps = [e.count(r)-1 for r in roots]
    bound = [sum(k >= j for k in caps) for j in range(max(caps)+1)]
    p = [1]+[0]*max(caps)
    for part in range(1, len(p)):
        for j in range(part, len(p)):
            p[j] += p[j-part]
    # One multiset factor per first-return type and cycle length.
    ways = Counter({(0,)*len(p): 1})
    for j, total in enumerate(p):
        for m in range(1, n+1):
            for _ in range(total):
                for sizes, count in list(ways.items()):
                    new = list(sizes)
                    while True:
                        new[j] += m
                        if any(sum(new[l:]) > v for l, v in enumerate(bound)):
                            break
                        ways[tuple(new)] += count
    return sum(ways.values())-1


def c_count(e, full, ids):
    """Use all allowed directional witnesses, independently of the cycle description."""
    root = e[0] if len(set(e)) == 1 else None
    pairs = set()
    reps = set(ids.values())
    for a in reps:
        for g in full:
            if root is not None and any(g[x] == root for x in a if x != root):
                continue
            ag = mul(a, g)
            for b in reps:
                if ag == mul(g, b):
                    pairs.add((a, b))
    rows = {frozenset(b for b in reps if (a, b) in pairs and (b, a) in pairs) for a in reps}
    n = len(e)-1 if root is not None else len(set(e))
    total = 0
    for subset in product((False, True), repeat=n):
        parts = [i+1 for i, present in enumerate(subset) if present]
        if sum(parts) > n or any(x % y == 0 for x in parts for y in parts if x != y):
            continue
        total += max(1, n-sum(parts)) if root is not None else int(bool(parts))
    check(total == len(rows), "c count", e, total, len(rows))
    return total


def test(e):
    full, swaps = direct(e)
    ids = orbits(e, full)
    reps = set(ids.values())
    families = lru_cache(None)(lambda l, r: list(maps(e, l, r)))
    small = {(a, b): core_count(e, a, b, families)[0] for a in reps for b in reps}
    for a in full:
        for b in full:
            check(swaps[a, b] == small[ids[a], ids[b]], "witness mismatch", e, a, b)
    rows = {frozenset(b for b in full if swaps[a, b]) for a in full}
    compressed = {frozenset(b for b in reps if small[a, b]) for a in reps}
    check(len(rows) == len(compressed))
    trace = component_counts(e, full, swaps)
    check(trace == coefficient_count(e), "trace count", e, trace)
    print("capacities", tuple(e.count(r)-1 for r in sorted(set(e))),
          "maps", len(full), "unit-orbits", len(reps), "rows", len(rows),
          "trace", trace, "c", c_count(e, full, ids))
    return len(full)**2, len(small)


def example():
    e = (0, 1, 0, 0, 0, 1)
    a, b = (0, 1, 2, 0, 3, 1), (0, 1, 0, 0, 0, 5)
    u, v = (0, 1, 5, 0, 4, 1), (0, 1, 0, 0, 3, 2)
    check(mul(u, v) == a and mul(v, u) == b)
    full, swaps = direct(e)
    check(a in full and b in full and not swaps[a, b])
    families = lru_cache(None)(lambda l, r: list(maps(e, l, r)))
    check(core_count(e, a, b, families) == (0, 0))
    print("six-point obstruction: full swap, no centralizer swap among", len(full)**2, "factor pairs")


def partitions(n, largest):
    if not n:
        yield ()
    for k in range(min(n, largest), 0, -1):
        for rest in partitions(n-k, k):
            yield (k,) + rest


def main():
    cases = []
    for n in range(1, 5):
        for sizes in partitions(n, n):
            e = tuple(range(len(sizes))) + tuple(r for r, size in enumerate(sizes)
                                                for _ in range(size-1))
            cases.append(test(e))
    print("all", len(cases), "idempotent types through size 4,",
          sum(s for s, _ in cases), "pairs,", sum(c for _, c in cases), "pairs of orbit representatives")
    example()


if __name__ == "__main__":
    main()
