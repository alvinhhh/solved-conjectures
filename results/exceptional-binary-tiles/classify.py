"""Enumerate the affine classes of exceptional binary 64-point tiles.

Python 3.10+. Use --list to print one representative of each affine class.
Six-bit integers represent horizontal vectors, least significant bit first.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from math import factorial, prod
import sys


def check(condition, *data):
    if not condition:
        raise ArithmeticError(data)


C = (0, 1, 2, 4, 8, 16, 32, 63)
Z = {x for x in range(64) if x.bit_count() in (3, 4)}
Y = range(8)


def span(basis):
    result = [0]
    for x in basis:
        result += [y ^ x for y in result]
    return result


def geometry():
    """All totally singular three-spaces, each with one basis."""
    bases = {}
    for t in combinations(sorted(Z), 3):
        u = sorted(span(t))
        if u[1] and Z.issuperset(u[1:]):
            bases.setdefault(tuple(u), t)
    spaces = sorted(bases)
    check(len(spaces) == 30)
    check(all(sum(z in u for u in spaces) == 6 for z in Z))
    return spaces, [bases[u] for u in spaces]


U, BASIS = geometry()


def covers():
    """Cover Z by eight generators, allowing repetitions.

    Follow the first selected generator through the least uncovered
    point. Forbid earlier alternatives in that branch. After coverage
    fill any remaining places with arbitrary allowed generators.
    """
    masks = [sum(1 << x for x in u[1:]) for u in U]
    through = {1 << z: [i for i, u in enumerate(U) if z in u] for z in Z}
    out = set()

    def visit(picked, missing, banned):
        left = 8 - len(picked)
        if missing.bit_count() > 7 * left:
            return
        if not missing:
            allowed = (i for i in range(30) if not (banned >> i & 1))
            for extra in combinations_with_replacement(allowed, left):
                out.add(bytes(sorted(picked + extra)))
            return
        for i in through[missing & -missing]:
            if not (banned >> i & 1):
                visit(picked + (i,), missing & ~masks[i], banned)
                banned |= 1 << i

    visit((), sum(1 << z for z in Z), 0)
    return out


def group():
    """An element consists of a permutation of U and its map on H."""
    index = {u: i for i, u in enumerate(U)}
    actions = []
    for p in permutations(C):
        g = bytes(span([x ^ p[0] for x in p[1:7]]))
        check(g[63] == p[0] ^ p[7] and len(set(g)) == 64)
        image = bytes(index[tuple(sorted(g[x] for x in u))] for u in U)
        # Pad the table to use bytes.translate on a string of eight indices.
        actions.append((image.ljust(256, b'\0'), g))
    check(len({g for _, g in actions}) == factorial(8))
    return actions


def multiset_orbits(cover_set, actions):
    seen = set()
    for a in sorted(cover_set):
        if a in seen:
            continue
        orbit = set()
        stabilizer = []
        for f, g in actions:
            b = bytes(sorted(a.translate(f)))
            orbit.add(b)
            if b == a:
                stabilizer.append((f, g))
        check(len(orbit) * len(stabilizer) == len(actions))
        check(orbit <= cover_set and orbit.isdisjoint(seen))
        seen.update(orbit)
        yield a, len(orbit), stabilizer
    check(seen == cover_set)


def inverse(p):
    return tuple(p.index(i) for i in Y)


def compose(p, q):
    return tuple(p[i] for i in q)


def canonical(p):
    """Unique labeling modulo affine changes of the three-bit labels."""
    i, j, k = p.index(0), p.index(1), p.index(2)
    fourth = p[i ^ j ^ k]
    l = p.index(4 if fourth == 3 else 3)
    return (0, 1, 2, fourth, p[l], p[i ^ j ^ l], p[i ^ k ^ l], p[j ^ k ^ l])


def labelings():
    slots = set(Y)
    for h in range(3, 8):
        head = (0, 1, 2, h, 4 if h == 3 else 3)
        for tail in permutations(sorted(slots.difference(head))):
            yield head + tail


def slot_maps(a, stabilizer):
    """All position permutations matching the image directions.

    Choosing a permutation between repeated positions is necessary even
    for the identity on H.
    """
    swaps = [tuple(Y)]
    for j in sorted(set(a)):
        ids = [i for i in Y if a[i] == j]
        if len(ids) > 1:
            swaps = [tuple(p[ids.index(i)] if i in ids else s[i] for i in Y)
                     for s in swaps for p in permutations(ids)]
    for f, g in stabilizer:
        used = Counter()
        dst = {j: [i for i in Y if a[i] == j] for j in set(a)}
        image = []
        for j in a.translate(f):
            image.append(dst[j][used[j]])
            used[j] += 1
        for s in swaps:
            yield compose(s, image), g


def directions(a, stabilizer):
    """Representatives for the placement of a multiset on Y."""
    maps = list(slot_maps(a, stabilizer))
    labels = set(labelings())
    check(len(labels) == 30)
    while labels:
        p = min(labels)
        pinv = inverse(p)
        orbit = set()
        keep = []
        for sigma, g in maps:
            q = compose(sigma, p)
            b = canonical(q)
            orbit.add(b)
            if b == p:
                affine = compose(pinv, q)
                check(all(affine[i ^ j] == affine[i] ^ affine[j] ^ affine[0]
                          for i in Y for j in Y))
                keep.append((affine, g))
        check(orbit <= labels and len(orbit)*len(keep) == len(maps))
        labels -= orbit
        yield compose(a, p), keep


def quotient(d):
    """Eliminate internal translations of layers and affine shears."""
    rows = [x << (6*y) for y in Y for x in BASIS[d[y]]]
    for j in (0, 1, 2, 4):
        for i in range(6):
            rows.append(sum(1 << (6*y + i) for y in Y if j == 0 or y & j))
    echelon = {}
    for v in rows:
        while v:
            h = 1 << (v.bit_length()-1)
            if h not in echelon:
                echelon[h] = v
                break
            v ^= echelon[h]
    free = [1 << i for i in range(48) if 1 << i not in echelon]
    pivots = sorted(echelon.items(), reverse=True)

    def reduce_vector(v):
        for h, u in pivots:
            if v & h:
                v ^= u
        return v

    check(all(reduce_vector(v) == 0 for v in rows))
    return free, reduce_vector


def offsets(d, keep):
    free, reduce_vector = quotient(d)
    values = span(free)
    remaining = set(values)
    matrices = Counter()
    for phi, g in keep:
        cols = []
        for v in free:
            y, i = divmod(v.bit_length()-1, 6)
            cols.append(reduce_vector(g[1 << i] << (6*phi[y])))
        matrices[tuple(cols)] += 1
    actions = [(span(cols), count) for cols, count in matrices.items()]
    check(all(set(table) == remaining for table, _ in actions))
    fixed = sum(count*sum(t == x for t, x in zip(table, values))
                for table, count in actions)
    reps = []
    for i, v in enumerate(values):
        if v not in remaining:
            continue
        orbit = {table[i] for table, _ in actions}
        stab = sum(count for table, count in actions if table[i] == v)
        check(orbit <= remaining and len(orbit)*stab == len(keep))
        reps.append((v, stab))
        remaining -= orbit
    check(not remaining and len(reps)*len(keep) == fixed)
    return len(free), reps


def unpack(x):
    return tuple((x >> (6*y)) & 63 for y in Y)


def enumerate_classes(show):
    universe = covers()
    actions = group()
    order = factorial(8)*1344
    total = 0
    mass = 0
    tally = Counter()
    ranks = Counter()
    offsets_total = 0
    direction_sets = 0
    directions_total = 0
    stacks = 0
    print("covering multisets", len(universe))
    for a, length, stabilizer in multiset_orbits(universe, actions):
        repeats = prod(factorial(n) for n in Counter(a).values())
        expected = length * (factorial(8) // repeats)
        count = 0
        n = len(set(a))
        tally[n, "multisets"] += 1
        for d, keep in directions(a, stabilizer):
            check(order % len(keep) == 0)
            count += order // len(keep)
            direction_sets += 1
            cap, reps = offsets(d, keep)
            tally[n, "directions"] += 1
            tally[n, "classes"] += len(reps)
            ranks[cap] += 1
            offsets_total += 1 << cap
            for v, stab in reps:
                check(order % stab == 0)
                mass += (order // stab) << (24-cap)
                total += 1
                if show:
                    print("class", total, d, unpack(v), "stabilizer", stab << cap)
        check(count == expected, a, count, expected)
        directions_total += count
        stacks += (count << 24)
    check(mass == stacks)
    print("generators", len(U))
    print("multiset orbits", sum(tally[n, "multisets"] for n in range(9)))
    print("ordered covers", directions_total)
    print("direction orbits", direction_sets)
    print("offset dimensions", sorted(ranks.items()))
    print("offsets before stabilizers", offsets_total)
    print("normalized stacks", stacks)
    print("distinct directions / multiset orbits / direction orbits / classes")
    for n in range(9):
        if tally[n, "multisets"]:
            print(n, tally[n, "multisets"], tally[n, "directions"], tally[n, "classes"])
    print("affine classes", total)
    if show:
        print("generator table")
        for i, basis in enumerate(BASIS):
            print(i, basis)


if __name__ == "__main__":
    check(sys.argv[1:] in ([], ["--list"]))
    enumerate_classes(bool(sys.argv[1:]))
