"""Exhaustive examples for arXiv:2608.25092v1, Problem 15.1.

Run with Python 3.9 or later. No dependencies or input files are needed.
Matrices are tuples of rows. Vectors act on the right, so the product
checked throughout is X f(X). Every check runs even with python -O.

Each positive-rank layer uses X = pi[i] g iota[lam], where pi[i] is a
surjection and iota[lam] an injection. Their indices specify the kernel
and image. In the two exceptional types of proper layer, we construct
a multiset of reduced pairs before assigning the two outer indices.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def identity(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def transpose(matrix):
    return tuple(zip(*matrix))


def matrices(q, rows, cols):
    return product(product(range(q), repeat=cols), repeat=rows)


class Field:
    """Small prime fields and F_4 in the basis 1, x with x^2 = x + 1."""

    def __init__(self, q):
        require(q in (2, 3, 4, 5, 7), "unsupported field order")
        self.q = q

        def multiply(a, b):
            if q != 4:
                return a * b % q
            c = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
            return c ^ (7 if c & 4 else 0)

        self.add = [[a ^ b if q == 4 else (a + b) % q for b in range(q)]
                    for a in range(q)]
        self.mul = [[multiply(a, b) for b in range(q)] for a in range(q)]
        self.neg = [row.index(0) for row in self.add]
        self.inv = [None] + [row.index(1) for row in self.mul[1:]]

        # Small fields make it cheap to reuse scalar products of short rows.
        @cache
        def dot(row, col):
            value = 0
            for a, b in zip(row, col):
                value = self.add[value][self.mul[a][b]]
            return value

        self.dot = dot

    def scale(self, a, row):
        return tuple(self.mul[a][b] for b in row)

    def plus(self, x, y):
        return tuple(self.add[a][b] for a, b in zip(x, y))

    def mm(self, x, y):
        require(len(x[0]) == len(y), "incompatible matrix dimensions")
        cols = transpose(y)
        return tuple(tuple(self.dot(row, col) for col in cols) for row in x)

    def rref(self, matrix):
        """Return the nonzero rows of the reduced row echelon form."""
        rows = list(matrix)
        rank = 0
        for c in range(len(rows[0])):
            pivot = next((j for j in range(rank, len(rows)) if rows[j][c]), None)
            if pivot is None:
                continue
            rows[rank], rows[pivot] = rows[pivot], rows[rank]
            row = rows[rank]
            if row[c] != 1:
                row = self.scale(self.inv[row[c]], row)
                rows[rank] = row
            for j, other in enumerate(rows):
                if j != rank and other[c]:
                    rows[j] = self.plus(other, self.scale(self.neg[other[c]], row))
            rank += 1
            if rank == len(rows):
                break
        return tuple(rows[:rank])

    def inverse(self, matrix):
        n = len(matrix)
        unit = identity(n)
        rows = self.rref(tuple(a + b for a, b in zip(matrix, unit)))
        require(tuple(row[:n] for row in rows) == unit, "singular matrix")
        return tuple(row[n:] for row in rows)


def frame_count(q, d, k):
    return prod(q**d - q**i for i in range(k))


def general_linear(field, k):
    group = [g for g in matrices(field.q, k, k) if len(field.rref(g)) == k]
    require(len(group) == frame_count(field.q, k, k), "incorrect group order")
    return group


def exceptional(q, k):
    return (k == 1 and q % 2 == 1) or (k == 2 and q == 2)


def blocks(values, operation):
    """Complete mapping on an abelian power, in blocks of size 2 or 3."""
    require(len(values) >= 2, "a single coordinate cannot be blocked")
    result = []
    if len(values) % 2:
        x, y, z = values[:3]
        result.extend((z, operation[x][z], y))
        values = values[3:]
    for x, y in zip(values[::2], values[1::2]):
        result.extend((y, operation[x][y]))
    return tuple(result)


def lift(field, act, representatives, h, value):
    """For each point i, take r = h^-1 i and emit (z_i h y_r, y_r^-1 f(h))."""
    inverse = field.inverse(h)
    for i, (_, _, z) in representatives.items():
        r = act(inverse, i)
        y, y_inv, _ = representatives[r]
        yield field.mm(field.mm(z, h), y), field.mm(y_inv, value)


def binary_base(field, group):
    """GL_3(2) acts by conjugation on its eight subgroups of order seven."""
    unit = identity(3)
    subgroups = set()
    for g in group:
        power = unit
        powers = []
        for _ in range(7):
            powers.append(power)
            power = field.mm(power, g)
        if power == unit and g != unit:
            subgroups.add(tuple(sorted(powers)))
    require(len(subgroups) == 8, "incorrect Sylow subgroup count")
    base, *others = sorted(subgroups)
    owner = {a: p for p in subgroups for a in p if a != unit}
    inverses = {g: field.inverse(g) for g in group}

    def act(g, point):
        generator = next(a for a in point if a != unit)
        return owner[field.mm(field.mm(g, generator), inverses[g])]

    stabilizer = [g for g in group if act(g, base) == base]
    require(len(stabilizer) == 21, "incorrect binary stabilizer order")
    reps = {base: (unit, unit, unit)}
    for i, target in zip(others, others[1:] + others[:1]):
        y = next(g for g in group if act(g, base) == i and act(g, i) == base)
        z = next(g for g in group if act(g, base) == target and act(g, i) == i)
        reps[i] = y, inverses[y], z

    # On this odd-order stabilizer the identity is a complete mapping.
    for h in stabilizer:
        yield from lift(field, act, reps, h, h)


def projective_action(field, n):
    """Auxiliary left action on columns, with representatives y, y^-1, z."""
    basis = identity(n)
    base = basis[0]

    def act(g, point):
        image = tuple(field.dot(row, point) for row in g)
        pivot = next((a for a in image[1:] if a), None)
        return base if pivot is None else field.scale(field.inv[pivot], image)

    # The first nonzero entry of the tail of a nonbase point is 1.
    reps = {base: (basis, basis, basis)}
    for j in range(1, n):
        rest = basis[1:j] + basis[j + 1:]
        for a, *tail in product(range(field.q), repeat=n - j):
            point = (a,) + (0,) * (j - 1) + (1,) + tuple(tail)
            change = field.inverse(transpose((base, point) + rest))
            y = field.mm(transpose((point, base) + rest), change)
            z = field.mm(transpose((field.plus(base, point), point) + rest), change)
            reps[point] = y, y, z  # y swaps two basis vectors.
    return act, reps


def group_mapping(field, k, group):
    """Tabulate F on GL_k(q) by lifting from point stabilizers."""
    q = field.q
    require(not exceptional(q, k), "exceptional group has no complete mapping")

    def complete(n):
        # A pair of (torus, matrix) elements of (F_q^*)^(k-n) x GL_n(q).
        if n == 1:
            for t in product(range(1, q), repeat=k):
                u = blocks(t, field.mul) if k > 1 else t
                yield (t[:-1], ((t[-1],),)), (u[:-1], ((u[-1],),))
            return
        if q == 2 and n == 3:
            binary = group if k == 3 else general_linear(field, 3)
            t = (1,) * (k - n)
            for g, value in binary_base(field, binary):
                yield (t, g), (t, value)
            return

        act, reps = projective_action(field, n)
        for (t, lower), (u, mapped) in complete(n - 1):
            for v in product(range(q), repeat=n - 1):
                if q == 2:
                    w = blocks(v, field.add)
                else:
                    w = field.scale(2 if q == 4 else 1, v)
                # The stabilizer input is s(t, lower) U(v). Its output
                # reverses these factors, giving U(w) s(u, mapped).
                top = (t[-1],) + field.scale(t[-1], v)
                image = (u[-1],) + field.mm((w,), mapped)[0]
                h = (top,) + tuple((0,) + row for row in lower)
                f_h = (image,) + tuple((0,) + row for row in mapped)
                for g, value in lift(field, act, reps, h, f_h):
                    yield (t[:-1], g), (u[:-1], value)

    mapping = {}
    for (_, g), (_, value) in complete(k):
        require(g not in mapping, "repeated group input")
        mapping[g] = value
    require(set(mapping) == set(group), "incomplete group domain")
    return mapping


def perfect_matching(neighbors):
    """Find one perfect matching by augmenting paths."""
    owner = {}

    def augment(left, seen):
        for right in neighbors[left]:
            if right not in owner:
                owner[right] = left
                return True
        for right in neighbors[left]:
            if right in seen:
                continue
            seen.add(right)
            if augment(owner[right], seen):
                owner[right] = left
                return True
        return False

    for left in neighbors:
        require(augment(left, set()), "no perfect matching")
    return {left: right for right, left in owner.items()}


def split(edges, degree):
    """Color distinct edge occurrences of a regular bipartite multigraph."""
    neighbors = defaultdict(lambda: defaultdict(list))
    for index, (left, right) in enumerate(edges):
        neighbors[left][right].append(index)
    require(len(edges) == degree * len(neighbors), "incorrect edge count")
    labels = [None] * len(edges)
    for color in range(degree):
        for left, right in perfect_matching(neighbors).items():
            bucket = neighbors[left][right]
            labels[bucket.pop()] = color
            if not bucket:
                del neighbors[left][right]
    require(None not in labels, "uncolored edge")
    return labels


def frames(field, d, k, size):
    """Select one frame per subspace, reserving the rectangle when needed."""
    bases = {b for x in matrices(field.q, k, d) if len(b := field.rref(x)) == k}
    require(len(bases) == size, "incorrect subspace count")
    if not exceptional(field.q, k):
        injections = sorted(bases)
        return injections, list(map(transpose, injections))

    def extend(column):
        return tuple(row[:k] + (a,) + row[k + 1:]
                     for row, a in zip(identity(d)[:k], column))

    def first(a, b):
        remaining = bases - {field.rref(a), field.rref(b)}
        require(len(remaining) == size - 2, "degenerate rectangle")
        return [a, b] + sorted(remaining)

    flat = identity(d)[:k]
    u = identity(k)[0]
    v = ((-2) % field.q,) if k == 1 else (0, 1)
    # Zero-based order: iota_1, iota_0 and pi_0, pi_1.
    injections = first(extend(u), flat)
    projections = list(map(transpose, first(flat, extend(v))))
    return injections, projections


def support(field, injections, projections):
    """Return the invertible sandwich entries and a matching of their support."""
    entries = {}
    neighbors = {}
    k, d = len(injections[0]), len(projections[0])
    degree = field.q ** (k * (d - k))
    for lam, injection in enumerate(injections):
        neighbors[lam] = []
        for j, projection in enumerate(projections):
            p = field.mm(injection, projection)
            if len(field.rref(p)) == k:
                entries[lam, j] = p
                neighbors[lam].append(j)
        require(len(neighbors[lam]) == degree, "incorrect support row degree")
    counts = Counter(j for _, j in entries)
    require(all(counts[j] == degree for j in range(len(projections))),
            "incorrect support column degree")
    return entries, perfect_matching(neighbors)


def quotient(field, k, group):
    """Cyclic labels, a section and the odd kernel for an exceptional group."""
    require(exceptional(field.q, k), "expected an exceptional group")
    if k == 1:
        for generator in range(1, field.q):
            labels = {}
            a = 1
            while ((a,),) not in labels:
                labels[((a,),)] = len(labels)
                a = field.mul[a][generator]
            if len(labels) == len(group):
                break
    else:
        vectors = ((0, 1), (1, 0), (1, 1))

        def sign(g):
            x, y, z = field.mm(vectors, g)
            return ((x > y) + (x > z) + (y > z)) % 2

        labels = {g: sign(g) for g in group}

    order = field.q - 1 if k == 1 else 2
    section = {label: g for g, label in labels.items()}
    kernel = [g for g in group if labels[g] == 0]
    require(set(section) == set(range(order)), "quotient is not onto")
    require(len(kernel) % 2 == 1, "kernel must have odd order")
    for g, h in product(group, repeat=2):
        require(labels[field.mm(g, h)] == (labels[g] + labels[h]) % order,
                "invalid quotient homomorphism")
    # A group complete mapping would force this sum to equal twice itself.
    require(sum(labels.values()) % order == order // 2, "missing obstruction")
    return labels, section, kernel


def quotient_pairs(size, entries, matching, labels, order):
    """Balance the cyclic symbols, trading on two copies for odd size."""
    s = order // 2
    diagonal = [(0, 0), (1, 1)]
    copies = diagonal + [edge for edge in entries if edge not in diagonal]
    degree = len(entries) // size
    copies += list(matching.items()) * (size - degree)
    require(len(copies) == size**2, "incorrect number of support copies")
    # Before the trade, each copy contributes symbols 2a + delta.
    # For odd size this leaves one extra of each even symbol and one
    # missing of each odd symbol. The first two copies have delta = 0.
    for index, (lam, j) in enumerate(copies):
        delta = int(index >= (size**2 + 1) // 2)
        for a in range(order):
            if size % 2 and index == 0 and a < s:
                # Advance along row 0, then cross the edge of label s.
                yield (0, a, 0, a + 1) if a < s - 1 else (0, a, 1, 0)
            elif size % 2 and index == 1 and a == 0:
                yield 1, 0, 0, 0
            else:
                yield lam, a, j, (a + delta - labels[entries[lam, j]]) % order


def balanced(values, count, multiplicity, name):
    counts = Counter(values)
    require(len(counts) == count and set(counts.values()) == {multiplicity},
            f"incorrect {name} multiplicities")


def exceptional_pairs(field, k, group, entries, matching):
    """Lift cyclic pairs first, then factor the two occurrence graphs."""
    size = len(matching)
    labels, section, kernel = quotient(field, k, group)
    order = len(section)
    unit = identity(k)
    require(entries[0, 0] == entries[1, 1] == entries[1, 0] == unit
            and labels[entries[0, 1]] == order // 2, "invalid rectangle")

    pairs = list(quotient_pairs(size, entries, matching, labels, order))
    balanced(((lam, a) for lam, a, _, _ in pairs), size * order, size, "cyclic row")
    balanced(((j, b) for _, _, j, b in pairs), size * order, size, "cyclic column")
    balanced(((a + labels[entries[lam, j]] + b) % order for lam, a, j, b in pairs),
             order, size**2, "cyclic symbol")

    inverses = {g: field.inverse(g) for g in group}
    rows, columns, symbols = [], [], []
    mm = field.mm
    for lam, a, j, b in pairs:
        p = entries[lam, j]
        # The product g p h is section[a] z^2 p section[b].
        for z in kernel:
            g = mm(section[a], z)
            h = mm(mm(inverses[p], z), mm(p, section[b]))
            rows.append((lam, g))
            columns.append((j, h))
            symbols.append(mm(mm(g, p), h))
    balanced(rows, size * len(group), size, "lifted row")
    balanced(columns, size * len(group), size, "lifted column")
    balanced(symbols, len(group), size**2, "lifted symbol")

    # Split each symbol into size clones of degree size. Occurrences retain
    # their positions in all lists, even when their endpoints coincide.
    seen = Counter()
    clones = []
    for symbol in symbols:
        clones.append((symbol, seen[symbol] // size))
        seen[symbol] += 1
    left = split(list(zip(rows, clones)), size)
    right = split(list(zip(columns, zip(left, symbols))), size)
    for i, (lam, g), (j, h), mu in zip(left, rows, columns, right):
        yield (i, g, lam), (j, h, mu)


def layer_pairs(field, d, k):
    """Yield actual matrix pairs (X, f(X)) on one rank layer."""
    require(0 <= k <= d and d > 0, "invalid dimension or rank")
    if k == 0:
        zero = ((0,) * d,) * d
        yield zero, zero
        return
    group = general_linear(field, k)
    if k == d:
        yield from group_mapping(field, k, group).items()
        return

    size = frame_count(field.q, d, k) // len(group)
    injections, projections = frames(field, d, k, size)
    entries, matching = support(field, injections, projections)

    def matrix(i, g, lam):
        return field.mm(field.mm(projections[i], g), injections[lam])

    if exceptional(field.q, k):
        for x, y in exceptional_pairs(field, k, group, entries, matching):
            yield matrix(*x), matrix(*y)
    else:
        mapping = group_mapping(field, k, group)
        for lam, j in matching.items():
            inverse = field.inverse(entries[lam, j])
            for g, value in mapping.items():
                h = field.mm(inverse, value)
                for i in range(size):
                    yield matrix(i, g, lam), matrix(j, h, (i + lam) % size)


def verify_layer(field, d, k):
    """Check both permutations against the entire rank-k matrix set."""
    expected = frame_count(field.q, d, k)**2 // frame_count(field.q, k, k)
    inputs, outputs, products = set(), set(), set()
    for x, y in layer_pairs(field, d, k):
        require(x not in inputs, "repeated input")
        require(len(x) == d and all(len(row) == d for row in x), "wrong matrix size")
        require(len(field.rref(x)) == k, "incorrect input rank")
        inputs.add(x)
        outputs.add(y)
        products.add(field.mm(x, y))
    require(len(inputs) == expected, "incomplete rank layer")
    # Set equality also checks both output ranks, including the actual product.
    require(outputs == inputs, "f is not a permutation of the rank layer")
    require(products == inputs, "X f(X) is not a permutation of the rank layer")
    return inputs


def verify_monoid(q, d):
    field = Field(q)
    layers = [verify_layer(field, d, k) for k in range(d + 1)]
    whole = set().union(*layers)
    require(whole == set(matrices(q, d, d)), "incomplete matrix monoid")
    counts = [len(layer) for layer in layers]
    require(sum(counts) == q ** (d * d), "rank layers overlap")
    print(f"M_{d}(F_{q})  ranks 0..{d}: {counts}  total {len(whole)}  OK")


def main():
    for q, d in [(2, 1), (2, 3), (3, 2), (4, 2), (5, 2)]:
        verify_monoid(q, d)
    for q in (3, 5):
        layer = verify_layer(Field(q), 3, 1)
        print(f"M_3(F_{q})  rank 1: {len(layer)}  OK")
    group = verify_layer(Field(3), 3, 3)
    print(f"GL_3(F_3)  order {len(group)}  OK")
    for q, k in [(3, 1), (5, 1), (2, 2)]:
        field = Field(q)
        group = general_linear(field, k)
        quotient(field, k, group)
        print(f"GL_{k}(F_{q})  order {len(group)}  obstruction verified")


if __name__ == "__main__":
    main()
