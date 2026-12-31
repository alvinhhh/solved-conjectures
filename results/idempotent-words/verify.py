"""Verify positional pencil formulas against composition of type A pairings."""

from itertools import product


# Bit m*d+i represents t^d in coordinate i of a polynomial column.
def leading_basis(columns, m):
    """Reduce by highest degree, breaking ties by highest coordinate.

    Carry a second column through every swap and polynomial shear. With
    identity labels the labels of zero columns form a full kernel basis.
    Distinct leading positions imply independent leading coefficients.
    """
    basis, kernel = {}, []
    for v, label in columns:
        while v:
            i = (v.bit_length() - 1) % m
            if i not in basis:
                basis[i] = v, label
                break
            w, other = basis[i]
            if v.bit_length() < w.bit_length():
                basis[i] = v, label
                v, label, w, other = w, other, v, label
            shift = v.bit_length() - w.bit_length()
            v ^= w << shift
            label ^= other << shift
        else:
            kernel.append(label)
    return [v for v, _ in basis.values()], kernel


def smith_orders(image, m):
    """Reduce an independent image basis at zero, retaining positive orders."""
    pivots, orders = {}, []
    while image:
        j = min(range(len(image)), key=lambda h: image[h] & -image[h])
        v = image.pop(j)
        if not v:
            raise ValueError("dependent image basis")
        d, i = divmod((v & -v).bit_length() - 1, m)
        if i in pivots:
            b, w = pivots[i]
            image.append(v ^ (w << (m * (d - b))))
        else:
            pivots[i] = d, v
            if d:
                orders.append(d)
    # Dividing each pivot by its t^d gives independent columns mod t,
    # hence a unit maximal minor over the local ring.
    return tuple(orders)


def restricted(kernel, word):
    """Adapt the basis to evaluation at 1, then multiply pivots by t+1."""
    m = len(word)
    pivots = {}
    for z in kernel:
        value, bits = 0, z
        while bits:
            i = (bits & -bits).bit_length() - 1
            value ^= 1 << word[i % m]
            bits &= bits - 1
        while value:
            i = value.bit_length()
            if i not in pivots:
                pivots[i] = value, z
                yield z ^ (z << m)
                break
            u, w = pivots[i]
            value ^= u
            z ^= w
        else:
            yield z


def pencil(word):
    m = len(word)
    columns = []
    for j, x in enumerate(word):
        v = sum(1 << (i + m * (i < j)) for i, y in enumerate(word)
                if abs(x - y) == 1)
        columns.append((v, 1 << j))
    image, kernel = leading_basis(columns, m)
    basis, relations = leading_basis(((z, 0) for z in restricted(kernel, word)), m)
    if relations or len(basis) + len(image) != m:
        raise ValueError(("invalid restricted basis", word))
    degrees = tuple(sorted((v.bit_length() - 1) // m for v in basis))
    return smith_orders(image, m), degrees


def odd_count(word):
    """Compute d by binary row elimination and count permutations modulo 2."""
    rows, counts = {}, {0: 1}
    for i, x in enumerate(word):
        choices = [j for j, y in enumerate(word) if abs(x - y) == 1]
        row = sum(1 << j for j in choices if j < i)
        while row and row.bit_length() in rows:
            row ^= rows[row.bit_length()]
        if row:
            rows[row.bit_length()] = row

        # Each used-position mask stores the parity polynomial in excedances.
        new = {}
        for mask, poly in counts.items():
            for j in choices:
                bit = 1 << j
                if not mask & bit:
                    key = mask | bit
                    new[key] = new.get(key, 0) ^ (poly << (j > i))
        counts = new
    m = len(word)
    return bool(counts.get((1 << m) - 1, 0) & (1 << (m - len(rows))))


# A diagram is a mate array (top then bottom, both left to right) and a scalar.
def tile(n, i=0):
    mate = list(range(n, 2*n)) + list(range(n))
    if i:
        for j in (i, n+i):
            mate[j-1], mate[j] = j, j-1
    return tuple(mate), 0


def compose(upper, lower):
    a, c = upper
    b, d = lower
    n = len(a) // 2
    parent = list(range(3*n))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    circles = c + d
    for offset, mates in ((0, a), (n, b)):
        for i, j in enumerate(mates):
            if i < j:
                u, v = root(offset+i), root(offset+j)
                if u == v:
                    circles += 1
                else:
                    parent[u] = v
    ends, result = {}, [-1] * (2*n)
    for i in range(2*n):
        u = root(i if i < n else i+n)
        if u in ends:
            j = ends.pop(u)
            result[i], result[j] = j, i
        else:
            ends[u] = i
    if ends:
        raise ValueError("unpaired exterior endpoint")
    return tuple(result), circles


def check(n, word, expected=None):
    e, delta = pencil(word)
    if expected is not None and (e, delta) != expected:
        raise ValueError((word, "invariants", (e, delta), expected))
    index = max((1,) + e + delta)
    parity = odd_count(word) if len(word) <= 6 else None
    identity = tile(n)
    base = identity
    for i in word:
        base = compose(base, tile(n, i))
    for a in (0, 2):
        factor = base[0], base[1] + a
        power = identity
        for k in range(n + 3):
            mates, circles = power
            rank = sum(j >= n for j in mates[:n])
            want = (n - 2*sum(min(k, d) for d in e + delta),
                    k*a + sum(max(0, k-d) for d in delta))
            if (rank, circles) != want:
                raise ValueError((n, word, a, k, e, delta, (rank, circles), want))
            if k >= 2:
                same = mates == previous[0], power == previous
                stable = k > index
                if same != (stable, stable and not delta and not a):
                    raise ValueError((n, word, a, k, "stabilization", same, index))
                if k == 2 and parity is not None and same[1] != (not a and parity):
                    raise ValueError((n, word, a, "permutation parity", parity, same))
            if k < n + 2:
                previous, power = power, compose(power, factor)


def main():
    cases = [(n, w, None) for n in range(6) for m in range(7)
             for w in product(range(1, n), repeat=m)]
    cases += [(6, w, None) for m in range(5) for w in product(range(1, 6), repeat=m)]
    fixtures = [
        (65, tuple(range(1, 65)), ((32,), ())),
        (64, tuple(range(1, 64)), ((), (32,))),
        (64, tuple(range(1, 64, 2))*3, ((), (0,)*64 + (1,)*32)),
        (39, tuple(i for i in range(1, 32) if i not in (9, 19, 26)) +
         (33, 33, 36, 38), ((3, 4), (0, 1, 1, 1, 3, 5))),
        (13, (2, 1, 4, 3, 2, 2, 6, 7, 5, 4, 3, 9, 11, 8, 2, 1, 7, 11, 12), None),
    ]
    for n, w, expected in fixtures:
        cases.extend([(n, w, expected), (n, w[::-1], expected)])
    for case in cases:
        check(*case)
    print("OK:", len(cases), "words,", 2*sum(n+3 for n, _, _ in cases),
          "powers including scalars,", 2*sum(len(w) <= 6 for _, w, _ in cases),
          "parity checks")


if __name__ == "__main__":
    main()
