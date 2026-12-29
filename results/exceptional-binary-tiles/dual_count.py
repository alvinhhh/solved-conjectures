"""Count exceptional stacks by fixed points on the dual of the offset space."""

from itertools import chain, combinations, combinations_with_replacement, permutations, product
from math import factorial, prod


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def exact(n, d):
    q, r = divmod(n, d)
    check(r == 0, f"nonintegral quotient {n}/{d}")
    return q


def canonical(mask):
    # Choose the member of the complementary pair omitting vertex 7.
    return mask ^ 255 if mask & 128 else mask


def geometry():
    points = [x for x in range(128) if x.bit_count() == 4]
    spaces = {}
    for a, b, c in combinations(points, 3):
        span = (a, b, c, a ^ b, b ^ c, c ^ a, a ^ b ^ c)
        if all(x.bit_count() == 4 for x in span):
            spaces.setdefault(tuple(sorted(span)), (a, b, c))
    check(len(points) == 35 and len(spaces) == 30, "unexpected geometry")
    return points, list(spaces), list(spaces.values())


def symmetric_group(spaces):
    # Each entry gives the actions on point masks and generator indices.
    # Pad byte maps to 256 entries for composition by bytes.translate.
    identity = bytes(range(256))
    group = {bytes(range(8)): (identity, identity)}
    index = {space: i for i, space in enumerate(spaces)}
    for j in range(1, 8):
        previous = list(group.items())
        for i in range(j):
            swap = bytes.maketrans(bytes([i, j]), bytes([j, i]))
            pair = (1 << i) | (1 << j)
            masks = bytes(canonical(x ^ pair if (x & pair).bit_count() == 1 else x)
                          for x in range(128)) + identity[128:]
            dirs = bytes(index[tuple(sorted(masks[x] for x in space))]
                         for space in spaces) + identity[len(spaces):]
            # Left coset representatives are determined by the image of j.
            for p, (m, d) in previous:
                group[p.translate(swap)] = m.translate(masks), d.translate(dirs)
        check(len(group) == factorial(j + 1), "incomplete symmetric group")
    return group


def affine_structures(spaces, group):
    # Each generator encodes seven pairs of complementary planes on the slots.
    standard = tuple(sorted(canonical(sum(1 << i for i in range(8)
                                          if (i & a).bit_count() % 2))
                            for a in range(1, 8)))
    seed = spaces.index(standard)
    images = {d[seed] for _, d in group.values()}
    check(images == set(range(30)), "incomplete orbit of affine structures")
    check(sum(d[seed] == seed for _, d in group.values()) == 1344,
          "unexpected affine group order")
    return [tuple(y for x in space for y in (x, x ^ 255)) for space in spaces]


def representatives(pool, group):
    # The pool need only meet each desired orbit. Remove every image in it.
    while pool:
        rep = min(pool)
        stabilizer = []
        for masks, dirs in group.values():
            image = bytes(sorted(rep.translate(dirs)))
            pool.discard(image)
            if image == rep:
                stabilizer.append((masks, dirs))
        yield rep, stabilizer


def multiplicity_order(word):
    return prod(factorial(word.count(i)) for i in set(word))


def covers(points, spaces, group):
    # Split the eight slots into two groups of four. Only the first half
    # is reduced by symmetry. Count ordered words too, before deduplication.
    bits = {x: 1 << i for i, x in enumerate(points)}
    full = (1 << len(points)) - 1
    masks = [sum(bits[x] for x in space) for space in spaces]
    halves = {}
    for half in combinations_with_replacement(range(len(spaces)), 4):
        a, b, c, d = half
        halves[bytes(half)] = (masks[a] | masks[b] | masks[c] | masks[d],
                               exact(24, multiplicity_order(half)))
    check(sum(w for _, w in halves.values()) == 30**4, "missing half words")
    pool = set()
    mass = 0
    for left, stabilizer in representatives(set(halves), group):
        seen, weight = halves[left]
        factor = weight * exact(len(group), len(stabilizer))
        for right, (other, ways) in halves.items():
            if seen | other == full:
                pool.add(bytes(sorted(left + right)))
                mass += factor * ways
    return pool, mass


def insert(pivots, rows):
    for row in rows:
        while row:
            column = row.bit_length() - 1
            if not pivots[column]:
                pivots[column] = row
                break
            row ^= pivots[column]


def coordinates(slot, basis):
    # Three coefficient bits per slot. The low six bits determine a point
    # since the representative omits vertex 7 and has even weight.
    return tuple(sum(1 << (3 * slot + j) for j, x in enumerate(basis) if x & (1 << k))
                 for k in range(6))


def plane_constraints(blocks, structures):
    # Blocks have disjoint variables, so integer addition here is XOR.
    sums = {plane: tuple(map(sum, zip(*(blocks[i] for i in range(8) if plane & (1 << i)))))
            for plane in set(chain.from_iterable(structures))}
    equations = []
    for planes in structures:
        pivots = [0] * 24
        for plane in planes:
            insert(pivots, sums[plane])
        equations.append(tuple(filter(None, pivots)))
    return equations


def burnside(word, stabilizer, bases, structures, group):
    local = [bases[u] for u in word]
    blocks = [coordinates(i, b) for i, b in enumerate(local)]
    equations = plane_constraints(blocks, structures)
    positions = {u: [j for j, v in enumerate(word) if v == u] for u in sorted(set(word))}
    order = len(stabilizer) * multiplicity_order(word)
    matches = direction_sum = class_sum = 0
    for masks, dirs in stabilizer:
        moved = [coordinates(i, tuple(masks[x] for x in b)) for i, b in enumerate(local)]
        # The source word is sorted. Concatenate the target slots for its
        # successive runs, including every bijection within each run.
        choices = [permutations(positions[dirs[u]]) for u in positions]
        for runs in product(*choices):
            sigma = bytes(chain.from_iterable(runs))
            matches += 1
            action = group[sigma][1]
            fixed = [s for s in range(len(structures)) if action[s] == s]
            direction_sum += len(fixed)
            if not fixed:
                continue
            # Impose h[sigma(i)] = P h[i], then the plane sums for each
            # preserved structure. Each free binary variable doubles the count.
            transport = [0] * 24
            for i, j in enumerate(sigma):
                insert(transport, (a ^ b for a, b in zip(moved[i], blocks[j])))
            for s in fixed:
                pivots = transport.copy()
                insert(pivots, equations[s])
                class_sum += 1 << pivots.count(0)
    check(matches == order, "missing slot matchings")
    directions = exact(direction_sum, order)
    classes = exact(class_sum, order)
    check(classes >= directions > 0, "inconsistent fixed point counts")
    return exact(len(group)**2, order), directions, classes


def main():
    points, spaces, bases = geometry()
    group = symmetric_group(spaces)
    structures = affine_structures(spaces, group)
    pool, mass = covers(points, spaces, group)
    totals = {}
    orbit_mass = 0
    for word, stabilizer in representatives(pool, group):
        size, directions, classes = burnside(word, stabilizer, bases, structures, group)
        orbit_mass += size
        row = totals.setdefault(len(set(word)), [0, 0, 0])
        row[0] += 1
        row[1] += directions
        row[2] += classes
    check(mass == orbit_mass, "ordered cover counts disagree")
    overall = tuple(map(sum, zip(*totals.values())))
    print("ordered covers", mass)
    print("distinct  multiset_orbits  direction_orbits  affine_classes")
    for k, row in sorted(totals.items()):
        print(k, *row)
    print("total", *overall)
    check(overall == (41, 187, 723), "unexpected orbit totals")
    check({k: row[2] for k, row in totals.items()} == {6: 44, 7: 242, 8: 437},
          "unexpected affine class distribution")


if __name__ == "__main__":
    main()
