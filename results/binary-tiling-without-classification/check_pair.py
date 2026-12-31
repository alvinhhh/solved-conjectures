"""Exhaust the overlap-two case in PAIR.md, using only exact integers."""

from functools import cache
from itertools import combinations_with_replacement, product
from math import prod


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


U = range(32)
J = range(4)
MODEL = {
    2: (1, 1, 2, 2, 3, 3),
    3: (0, 0, 4, 5, 6, 7),
    4: (0, 1, 2, 4, 8, 15),
}


def sign(x):
    return 1 - 2 * (x.bit_count() % 2)


CHI = tuple(tuple(sign(x & y) for x in U) for y in U)


def frames(n, k, image=(0,)):
    """The value table of each linear injection from dimension k into n."""
    if not k:
        yield image
        return
    for y in range(1, 1 << n):
        if y not in image:
            yield from frames(n, k - 1, image + tuple(x ^ y for x in image))


@cache
def subspaces(n, k):
    # One frame per image. Images of the first k basis vectors
    # are found in that frame at the power-of-two positions.
    return tuple({tuple(sorted(f)): f for f in frames(n, k)}.values())


@cache
def generators(n):
    a = MODEL[n]
    translations = {tuple(sorted(x ^ t for x in a)) for t in range(1 << n)}
    group = [f for f in frames(n, n) if tuple(sorted(f[x] for x in a)) in translations]
    require(len(group) == {2: 6, 3: 24, 4: 720}[n], ("stabilizer", n))
    generated = {tuple(range(1 << n))}
    gens = []
    for g in group:
        if g in generated:
            continue
        gens.append(g)
        stack = list(generated)
        while stack:
            f = stack.pop()
            for h in gens:
                p = tuple(h[x] for x in f)
                if p not in generated:
                    generated.add(p)
                    stack.append(p)
    require(generated == set(group), ("generators", n))
    return gens


def normal_forms(n, m, r):
    """Classify the possible kernels of the sum of two embeddings."""
    t = n + m - r
    # Fix a basis in the first projection, vary all frames of the second.
    remaining = {
        tuple(sorted(x | (y << n) for x, y in zip(f, g)))
        for f in subspaces(n, t) for g in frames(m, t)
    }
    count = len(remaining)
    require(count * prod((1 << t) - (1 << j) for j in range(t))
            == prod(((1 << n) - (1 << j)) * ((1 << m) - (1 << j))
                    for j in range(t)), ("kernel count", n, m, r))
    mask = (1 << n) - 1
    both = range(1 << (n + m))
    maps = [tuple(f[z & mask] | (z & ~mask) for z in both) for f in generators(n)]
    maps += [tuple((z & mask) | (g[z >> n] << n) for z in both) for g in generators(m)]
    if n == m:
        maps.append(tuple((z >> n) | ((z & mask) << n) for z in both))

    models = []
    while remaining:
        kernel = min(remaining)
        remaining.remove(kernel)
        stack = [kernel]
        while stack:
            current = stack.pop()
            for action in maps:
                nxt = tuple(sorted(action[z] for z in current))
                if nxt in remaining:
                    remaining.remove(nxt)
                    stack.append(nxt)

        # The first copy occupies the first n bits. Extend the prescribed
        # values of the second embedding by new, independent coordinates.
        image = {z >> n: z & mask for z in kernel}
        dim = n
        for j in range(m):
            if 1 << j not in image:
                image.update({x ^ (1 << j): y ^ (1 << dim) for x, y in image.items()})
                dim += 1
        require(dim == r and len(set(image.values())) == len(image) == 1 << m,
                ("extension", kernel))
        require(all(image[x ^ y] == image[x] ^ image[y] for x in image for y in image),
                ("linearity", kernel))
        require(tuple(sorted(y | (x << n) for x, y in image.items() if y <= mask))
                == kernel, ("kernel", kernel))
        models.append((MODEL[n], tuple(image[x] for x in MODEL[m])))
    return count, models


def even_choices(c, d):
    """Return (a, mask of supported labels) for each possible half-sum a."""
    offsets = [c * sign(e & 1) + d * sign(e & 2) + sign(e & 3) for e in J]
    out = []
    for a in sorted({-x for x in offsets}):
        w = [a + x for x in offsets]  # half of each lift
        if any(x not in (-8, -4, 0, 4, 8) for x in w):
            continue
        if any(abs(w[e]) == abs(w[e ^ h]) == 8 for e in J for h in (1, 2)):
            continue
        out.append((a, sum(1 << e for e in J if w[e])))
    require(1 <= len(out) <= 2 and all(abs(a) in (1, 3) for a, _ in out),
            ("choices", c, d, out))
    return out


def obstructions(k):
    """Required label subsets over a frame of a k-dimensional image."""
    if k == 2:
        for t, a, b in product((1, 2, 3), J, J):
            yield tuple((1 << e) | (1 << (e ^ t)) for e in (a, b, a ^ b))
    else:
        for a, b, c in product(J, repeat=3):
            yield tuple(1 << e for e in (a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c))


def restrictions(choices):
    """Tabulate admissible choices locally, including their prefix projections."""
    tests = [[] for _ in U]
    for k in (2, 3):
        size = (1 << k) - 1
        length = 1 << size
        full = (1 << length) - 1
        # Bit u records the local assignment encoded by the integer u.
        ones = [sum(1 << u for u in range(length) if u >> j & 1) for j in range(size)]
        needs = tuple(obstructions(k))
        require(len(subspaces(5, k)) == 155, ("subspaces", k))
        for frame in subspaces(5, k):
            points = sorted(frame[1:])
            table = []
            for y in frame[1:]:
                j = points.index(y)
                m = [mask for a, mask in choices[y]] + [0]
                table.append([((full ^ ones[j]) if m[0] & req == req else 0)
                              | (ones[j] if m[1] & req == req else 0) for req in range(16)])
            allowed = full
            for req in needs:
                blocked = full
                for row, labels in zip(table, req):
                    blocked &= row[labels]
                allowed &= ~blocked

            # Expand local assignments to the bit positions of the global state.
            expanded = [0]
            for y in points:
                expanded += [w | (1 << y) for w in expanded]
            for j in reversed(range(size)):
                h = 1 << j
                lo = allowed & ((1 << h) - 1)
                hi = allowed >> h
                if lo != hi or j == 0:
                    mask = expanded[2 * h - 1]
                    valid = {expanded[u] for u in range(2 * h) if allowed >> u & 1}
                    if len(valid) < 2 * h:
                        tests[points[j]].append((mask, valid))
                allowed = lo | hi
    for row in tests:
        row.sort(key=lambda pair: len(pair[1]) << (7 - pair[0].bit_count()))
    return tests


def projections(c, d):
    choices = [[(9, 15)]] + [
        even_choices(sum(row[x] for x in c) // 2, sum(row[x] for x in d) // 2)
        for row in CHI[1:]
    ]
    tests = restrictions(choices)
    half = [9] + [0] * 31
    feasible = 0
    survivors = []

    def visit(y, state, threes):
        nonlocal feasible
        if y == 32:
            feasible += 1
            if not (4 <= threes <= 22 and threes % 2 == 0):
                return
            f = []
            for row in CHI:
                value = sum(x * a for x, a in zip(row, half))
                if value not in (0, 16, 32):
                    return
                f.append(value // 16)
            require(sum(f) == 18, "total multiplicity")
            survivors.append(tuple(x for x in U if f[x] == 1))
            return
        for bit, (a, _) in enumerate(choices[y]):
            nxt = state | (bit << y)
            for mask, valid in tests[y]:
                if nxt & mask not in valid:
                    break
            else:
                half[y] = a
                visit(y + 1, nxt, threes + (abs(a) == 3))

    visit(1, 0, 0)
    return feasible, survivors


def character_masks(points):
    return [sum(1 << i for i, x in enumerate(points) if row[x] == -1) for row in CHI]


def odd_supports(points):
    singles = [x for x in points if points.count(x) == 1]
    masks = character_masks(singles)
    n = len(singles)
    result = set()
    for bits in range(1 << n):
        if (bits.bit_count() + (6 - n) // 2) % 2 == 0:
            continue
        magnitudes = [abs(n - 2 * (bits ^ m).bit_count()) for m in masks]
        require(set(magnitudes) <= {0, 4}, ("odd slice", points))
        result.add(sum(1 << y for y in U if magnitudes[y]))
    return result


def odd_trials(c, d, survivors):
    possible = {}
    for left, right in product(odd_supports(c), odd_supports(d)):
        possible.setdefault(left ^ right, set()).add(left & right)
    tried = bounded = compatible = 0
    for singles in survivors:
        # Put an affine basis first. Its signs can all be made positive.
        origin = singles[0]
        span = {0}
        fixed, free = [origin], []
        for x in singles[1:]:
            if x ^ origin in span:
                free.append(x)
            else:
                fixed.append(x)
                span |= {z ^ x ^ origin for z in span}
        require(len(fixed) == 6, "affine rank")
        masks = character_masks(free + fixed)
        for bits in range(1 << len(free)):
            tried += 1
            four = eight = 0
            for y, m in enumerate(masks):
                value = abs(len(singles) - 2 * (bits ^ m).bit_count())
                if value == 4:
                    four |= 1 << y
                elif value == 8:
                    eight |= 1 << y
                elif value:
                    break
            else:
                bounded += 1
                if any(eight & ~allowed == 0 for allowed in possible.get(four, ())):
                    compatible += 1
    return tried, bounded, compatible


def main():
    total = [0] * 7
    print("n m r kernels models even inverses signs bounded compatible")
    for n, m in combinations_with_replacement(MODEL, 2):
        for r in range(4, min(5, n + m) + 1):
            count, models = normal_forms(n, m, r)
            row = [count, len(models), 0, 0, 0, 0, 0]
            for c, d in models:
                even, survivors = projections(c, d)
                row[2] += even
                row[3] += len(survivors)
                if survivors:
                    for j, value in enumerate(odd_trials(c, d, survivors)):
                        row[4 + j] += value
            print(n, m, r, *row)
            total = [a + b for a, b in zip(total, row)]
    print("total", *total)
    require(total == [62571, 25, 73350, 50, 57344, 21276, 0], total)


if __name__ == "__main__":
    main()
