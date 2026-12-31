"""Independent finite reduction for PAIR.md. Run with Python 3.10+."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def dimension(points):
    """Rank of a set containing the origin."""
    span = {0}
    for p in points:
        if p not in span:
            span.update([x ^ p for x in span])
    return len(span).bit_length() - 1


def translate(points):
    """The least translate contains zero."""
    return min(tuple(sorted(x ^ p for x in points)) for p in set(points))


def sixes():
    # Translate one point to zero. Four more determine the sixth by XOR.
    classes = {2: set(), 3: set(), 4: set()}
    for a, b, c, d in combinations_with_replacement(range(32), 4):
        e = a ^ b ^ c ^ d
        if e < d:
            continue
        points = (0, a, b, c, d, e)
        if any(x == y for x, y in zip(points, points[2:])):
            continue
        classes[dimension(points)].add(translate(points))
    check([len(group) for group in classes.values()] == [155, 1085, 868],
          "six-point translation classes")
    return classes


def linear(columns):
    return tuple(xor_columns(columns, bits) for bits in range(32))


def xor_columns(columns, bits):
    value = 0
    for j, col in enumerate(columns):
        if bits & (1 << j):
            value ^= col
    return value


def symmetries(first, n):
    """Verified maps preserving the first multiset up to translation.

    Even a proper subgroup suffices, since all second multisets are visited.
    """
    basis = [1, 2, 4, 8, 16]
    candidates = []
    # Interchange consecutive distinct points of equal multiplicity.
    points = sorted(set(first))
    for p, q in zip(points, points[1:]):
        if first.count(p) == first.count(q):
            swap = {p: q, q: p}
            candidates.append([swap.get(x, x) ^ swap.get(0, 0)
                               for x in basis[:n]] + basis[n:])
    # Add any other basis vector to a complementary basis vector.
    for i in range(n, 5):
        for x in basis:
            if x != basis[i]:
                cols = basis.copy()
                cols[i] ^= x
                candidates.append(cols)
    for cols in candidates:
        g = linear(cols)
        check(len(set(g)) == 32 and translate([g[x] for x in first]) == first,
              ("invalid symmetry", first, cols))
        yield g


def pairs():
    classes = sixes()
    for n, group in classes.items():
        first = min(group)
        actions = list(symmetries(first, n))
        for m in range(n, 5):
            unused = classes[m].copy()
            while unused:
                second = min(unused)
                unused.remove(second)
                stack = [second]
                while stack:
                    current = stack.pop()
                    for g in actions:
                        other = translate([g[x] for x in current])
                        if other in unused:
                            unused.remove(other)
                            stack.append(other)
                yield (n, m, dimension(first + second)), first, second


def spaces():
    """All three-spaces of the seven-bit frequency space, in row echelon form."""
    for i, j, k in combinations(range(7), 3):
        rows = []
        for pivot in (i, j, k):
            rows.append([x for x in range(1 << pivot, 2 << pivot)
                         if not any(x & (1 << p) for p in (i, j, k) if p != pivot)])
        for a, b, c in product(*rows):
            yield (a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c)


def walsh(data):
    out = list(data)
    step = 1
    while step < len(out):
        for base in range(0, len(out), 2 * step):
            for i in range(base, base + step):
                x, y = out[i], out[i + step]
                out[i], out[i + step] = x + y, x - y
        step *= 2
    return out


def spectrum(points):
    return walsh(points.count(p) for p in range(32))


def fibres(first, second):
    """Enumerate all even values of the full D coefficient, without dividing."""
    left, right = spectrum(first), spectrum(second)
    rows = [[(18, (32, 16, 16, 8))]]
    for y in range(1, 32):
        options = []
        for value in range(-18, 19, 2):
            lifts = walsh((value, left[y], right[y], 2))
            large = [e for e, w in enumerate(lifts) if abs(w) == 16]
            if 0 not in lifts or any(abs(w) not in (0, 8, 16) for w in lifts):
                continue
            if any(a ^ b in (1, 2) for a, b in combinations(large, 2)):
                continue
            options.append((value, lifts))
        check(1 <= len(options) <= 2, ("fibre", y, options))
        rows.append(options)
    return rows


def conflicts(rows, spaces3):
    """A supported space forbids one partial assignment, or is impossible.

    Bits 2*y and 2*y+1 denote the two settings at y. Label bits are low.
    """
    demands = []
    for y, choices in enumerate(rows):
        for e in range(4):
            hits = [i for i, (_, w) in enumerate(choices) if w[e]]
            if not hits:
                demands.append(None)
            elif len(hits) == len(choices):
                demands.append(0)
            else:
                demands.append(1 << (2 * y + hits[0]))
    patterns = set()
    for space in spaces3:
        mask = 0
        for p in space:
            if demands[p] is None:
                break
            mask |= demands[p]
        else:
            if not (mask & (mask >> 1) & 0x5555555555555555):
                patterns.add(mask)
    return patterns


def solutions(rows, patterns):
    """Bit i of 'live' means forbidden pattern i still agrees with the prefix."""
    if 0 in patterns:
        return
    last = [0] * 64
    contains = [0] * 64
    for i, mask in enumerate(patterns):
        bit = 1 << i
        last[mask.bit_length() - 1] |= bit
        while mask:
            j = mask.bit_length() - 1
            contains[j] |= bit
            mask ^= 1 << j
    steps = []
    for y, choices in enumerate(rows):
        if len(choices) == 2:
            steps.append([(last[j], ~contains[j ^ 1], j % 2 << y)
                          for j in (2 * y, 2 * y + 1)])

    def search(depth, live, word):
        if depth == len(steps):
            yield word
            return
        for blocked, keep, value in steps[depth]:
            if not live & blocked:
                yield from search(depth + 1, live & keep, word | value)

    yield from search(0, (1 << len(patterns)) - 1, 0)


def invert(rows, word):
    coeffs = [opts[(word >> y) & 1][0] for y, opts in enumerate(rows)]
    if sum(coeffs) not in (0, 32, 64):
        return None
    values = walsh(coeffs)
    if all(v in (0, 32, 64) for v in values):
        check(sum(values) == 32 * 18, "inverse mass")
        return tuple(i for i, v in enumerate(values) if v == 32)
    return None


def supports(points):
    singles = [x for x in points if points.count(x) == 1]
    doubles = (6 - len(singles)) // 2
    family = set()
    for signs in product((-1, 1), repeat=len(singles)):
        if (signs.count(-1) + doubles) % 2:
            data = [0] * 32
            for x, sign in zip(singles, signs):
                data[x] = sign
            values = walsh(data)
            check(set(values) <= {-4, 0, 4}, ("odd spectrum", points))
            family.add(frozenset(i for i, v in enumerate(values) if v))
    return family


def powers(first, second, size):
    # Multiplying all three signed functions by the same character translates
    # every support. Fix the first support if its translates exhaust the family.
    family = supports(first)
    left = next(iter(family))
    check({frozenset(x ^ t for x in left) for t in range(32)} == family,
          "first support orbit")
    for right in supports(second):
        four = left ^ right
        count, rem = divmod(2 * size - len(four), 4)
        if rem or count < 0:
            continue
        for eight in combinations(left & right, count):
            power = [0] * 32
            for x in four:
                power[x] = 16
            for x in eight:
                power[x] = 64
            yield power


def possible_correlation(singles, power):
    """Recover sign constraints from each shift, then test any free signs."""
    scaled = walsh(power)
    equations = {}
    for h in range(1, 32):
        mask = sum(1 << i for i, x in enumerate(singles) if x ^ h in singles)
        n = mask.bit_count()
        # A(h) = n - 4q, where q unordered pairs have opposite signs.
        q, rem = divmod(32 * n - scaled[h], 128)
        if rem or not 0 <= 2 * q <= n:
            return False

        # Each pair contributes its two sign bits to q modulo two.
        rhs = q % 2
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in equations:
                equations[pivot] = mask, rhs
                break
            row, bit = equations[pivot]
            mask ^= row
            rhs ^= bit
        else:
            if rhs:
                return False

    # Each pivot depends only on lower bits. Try every free assignment.
    free = [i for i in range(len(singles)) if i not in equations]
    for bits in product((0, 1), repeat=len(free)):
        word = sum(b << i for i, b in zip(free, bits))
        for pivot in sorted(equations):
            row, rhs = equations[pivot]
            word |= (rhs ^ ((word & row).bit_count() % 2)) << pivot
        data = [0] * 32
        for i, x in enumerate(singles):
            data[x] = -1 if word & (1 << i) else 1
        if [w * w for w in walsh(data)] == power:
            return True
    return False


def forced_triple(rows):
    # A plane of forced magnitude 16 contradicts the no-four-intersection
    # hypothesis. Check this explicitly even for the low ranks.
    forced = {y for y, row in enumerate(rows)
              if all(abs(lifts[0]) == 16 for _, lifts in row)}
    return any(x ^ y in forced for x, y in combinations(forced, 2))


def main():
    spaces3 = list(spaces())
    check(len({frozenset(s) for s in spaces3}) == len(spaces3) == 11811,
          "distinct three-spaces")
    low = 0
    counts = {}
    for key, first, second in pairs():
        rows = fibres(first, second)
        if key[2] < 4:
            check(forced_triple(rows), ("small rank", first, second))
            low += 1
            continue
        stats = counts.setdefault(key, Counter())
        stats["pairs"] += 1
        for word in solutions(rows, conflicts(rows, spaces3)):
            stats["assignments"] += 1
            singles = invert(rows, word)
            if singles is None:
                continue
            stats["inverses"] += 1
            for power in powers(first, second, len(singles)):
                stats["powers"] += 1
                check(not possible_correlation(singles, power),
                      ("unresolved power", first, second, singles, power))

    print("low rank pairs", low)
    print("n m r pairs assignments inverses powers")
    for key, stats in sorted(counts.items()):
        print(*key, stats["pairs"], stats["assignments"],
              stats["inverses"], stats["powers"])
    total = sum(counts.values(), Counter())
    check(low == 6 and total["pairs"] == 27 and total["assignments"] == 78080
          and total["inverses"] == 50, (low, total))
    print("No compatible spectrum.")


if __name__ == "__main__":
    main()
