"""Finite reductions for an overlap of four points. Python 3.10+."""

from itertools import permutations, product


def require(test, msg):
    if not test:
        raise ArithmeticError(msg)


def sign(x):
    return 1 - 2 * (x.bit_count() & 1)


# Each of the three planes is specified by two basis vectors.
MODELS = (
    ((1, 2), (1, 2), (1, 2)),
    ((1, 2), (1, 2), (1, 4)),
    ((1, 2), (1, 2), (4, 8)),
    ((1, 2), (1, 4), (1, 6)),
    ((1, 2), (1, 4), (2, 4)),
    ((1, 2), (1, 4), (1, 8)),
    ((1, 2), (4, 8), (1, 4)),
    ((1, 2), (4, 8), (1, 14)),
    ((1, 2), (4, 8), (5, 10)),
    ((1, 2), (1, 4), (8, 16)),
    ((1, 2), (4, 8), (5, 16)),
    ((1, 2), (4, 8), (16, 32)),
)


def check_models():
    """All possible relation spaces on three marked pairs of columns."""
    axes = {a << j for a in (1, 2, 3) for j in (0, 2, 4)}
    level = {frozenset((0,))}
    all_spaces = set()
    while level:
        all_spaces.update(level)
        larger = set()
        for space in level:
            for v in range(1, 64):
                if v not in space:
                    coset = frozenset(v ^ w for w in space)
                    if coset.isdisjoint(axes):
                        larger.add(space | coset)
        level = larger

    def blocks(pair):
        a, b = pair
        return tuple((0, x, y, x ^ y)
                     for x, y in permutations((a, b, a ^ b), 2))

    seen = set()
    sizes = []
    for example in MODELS:
        orbit = set()
        for triple in permutations(example):
            for f, g, h in product(*map(blocks, triple)):
                orbit.add(frozenset(x for x in range(64)
                                    if f[x & 3] ^ g[(x >> 2) & 3] ^ h[x >> 4] == 0))
        require(seen.isdisjoint(orbit), "overlapping models")
        sizes.append(len(orbit))
        seen.update(orbit)
    require(seen == all_spaces, "missing relation space")
    print("relation spaces", len(seen), "orbit sizes", *sizes)


def contains_pair(mask, t):
    return tuple(a for a in range(4)
                 if mask >> a & 1 and mask >> (a ^ t) & 1)


def parallel_triples():
    # Projected triangle with a common direction t in the label plane.
    forbidden = set()
    for t in (1, 2, 3):
        pairs = {a: contains_pair(a, t) for a in range(1, 15)}
        for a, b, c in product(pairs, repeat=3):
            if any(x ^ y in pairs[c] for x in pairs[a] for y in pairs[b]):
                forbidden.add((a, b, c))
    return forbidden


BAD = parallel_triples()


def has_space(masks):
    support = {4*y + e for y, mask in enumerate(masks)
               for e in range(4) if mask >> e & 1}
    for a in support - {0}:
        for b in support - {0, a}:
            if a ^ b not in support:
                continue
            plane = {0, a, b, a ^ b}
            for c in support - plane:
                if {x ^ c for x in plane} <= support:
                    return True
    return False


def options(planes, y):
    ell = [j for j, (a, b) in enumerate(planes, 1)
           if sign(y & a) == sign(y & b) == 1]
    level = tuple(sum(sign(e & j) for j in ell) for e in range(4))
    values = []
    # A missing lift determines d exactly.
    for d in sorted({-u for u in level}):
        w = tuple(d + u for u in level)
        if all(x in (-4, -2, 0, 2, 4) for x in w):
            mask = sum(1 << e for e, x in enumerate(w) if x)
            values.append((d, mask))
    return len(ell), values


def solve(n, planes):
    """n=6 is the plane case. In n=5 look only for double points."""
    U = range(1 << n)
    data = {y: options(planes, y) for y in U if y}
    pending = {y for y in data if data[y][0]}
    order = []
    known = set()
    while pending:
        # Common annihilators first, then close as many triangles as possible.
        def score(y):
            return data[y][0], sum((x ^ y) in known for x in known), -y
        y = max(pending, key=score)
        tests = tuple(x for x in sorted(known) if x < (x ^ y) and x ^ y in known)
        order.append((y, tests, data[y][1]))
        known.add(y)
        pending.remove(y)

    lo, hi = [0], [0]
    for _, _, choices in reversed(order):
        squares = [d*d for d, _ in choices]
        lo.append(lo[-1] + min(squares))
        hi.append(hi[-1] + max(squares))
    target = 80 if n == 6 else 44
    modulus = 1 << (n - 2)
    permitted = (0, modulus) if n == 6 else (0, modulus, 2*modulus)
    d, masks = [0]*len(U), [0]*len(U)
    d[0], masks[0] = 5, 15
    characters = [tuple(sign(x & y) for y in U) for x in U]
    found = [0, 0, 0]

    def search(i, mass):
        rem = len(order) - i
        if mass + lo[rem] > 80 or mass + hi[rem] < target:
            return
        if not rem:
            found[0] += 1
            for row in characters:
                if sum(a*b for a, b in zip(row, d)) not in permitted:
                    return
            found[1] += 1
            if not has_space(masks):
                found[2] += 1
            return

        y, tests, choices = order[i]
        for value, mask in choices:
            if any((masks[x], masks[x ^ y], mask) in BAD for x in tests):
                continue
            d[y], masks[y] = value, mask
            search(i+1, mass + value*value)

    search(0, 25)
    return tuple(found)


def main():
    check_models()
    print("dimension model mass-and-triangle inverse survivors")
    for n, indices in ((6, range(3, 12)), (5, range(1, 11))):
        for index in indices:
            answer = solve(n, MODELS[index])
            print(n, index, *answer)
            require(answer[-1] == 0, (n, index, answer))


if __name__ == "__main__":
    main()
