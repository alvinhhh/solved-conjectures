"""Exact checks on the two smallest cases, using only the Python standard library."""
from itertools import combinations, product


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def kernel(rows, size, p):
    """Row reduce over the prime field and solve once for each free variable."""
    pivots = {}
    for row in rows:
        for i, b in enumerate(row):
            if not b:
                continue
            if i not in pivots:
                inv = pow(b, -1, p)
                pivots[i] = [(a * inv) % p for a in row]
                break
            row[:] = [(a - b * c) % p for a, c in zip(row, pivots[i])]
    basis = []
    for free in range(size):
        if free not in pivots:
            x = [0] * size
            x[free] = 1
            for i in sorted(pivots, reverse=True):
                x[i] = -sum(a * b for a, b in zip(pivots[i], x)) % p
            basis.append(x)
    return basis


def check(q):
    # For q = 4 use digits 0, 1, t, t+1 in F_2[t]/(t^2+t+1).
    p, s = {4: (2, 2), 5: (5, 1)}[q]
    field = range(q)
    times = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))

    def scale(a, v):
        if q == 4:
            return tuple(times[a][b] for b in v)
        return tuple(a * b % q for b in v)

    def add(u, v):
        if q == 4:
            return tuple(a ^ b for a, b in zip(u, v))
        return tuple((a + b) % q for a, b in zip(u, v))

    # Perform the set replacements H_(i,gamma) -> U_(i,gamma) literally.
    vectors = list(product(field, repeat=3))
    zero = (0, 0, 0)
    U = {x + zero for x in vectors}
    for i, gamma, a in product(range(3), range(1, q), field):
        x, y = list(zero), list(zero)
        x[i] = a
        x[(i + 1) % 3] = y[i] = gamma
        U.remove(tuple(x) + zero)
        U.add(tuple(x + y))
    V = {tuple(int(b == 1) for b in y) + y for y in vectors}
    require(len(U) == len(V) == q**3, "wrong tile size")
    require(len({add(u, v) for u in U for v in V}) == q**6, "tiling failed")

    columns = [v for v in sorted(U) if any(v) and next(b for b in v if b) == 1]
    # Variables are indexed by coordinate and nonzero symbol. Their labels are
    # also the syndromes of the corresponding words of weight one.
    labels = [scale(a, v) for v in columns for a in range(1, q)]
    size = len(labels)
    require(size == q**3 - 1 and set(labels) == U - {zero * 2}, "wrong columns")
    rows = []
    for i, j, k in combinations(range(size), 3):
        if i // (q - 1) == j // (q - 1) or j // (q - 1) == k // (q - 1):
            continue
        if add(add(labels[i], labels[j]), labels[k]) in V:
            row = [0] * size
            row[i] = row[j] = row[k] = 1
            rows.append(row)
    basis = kernel((row.copy() for row in rows), size, p)
    require(len(basis) == 3 * (s - 1), "wrong nullity")
    for x in basis:
        require(all(sum(a*b for a, b in zip(row, x)) % p == 0 for row in rows),
                "invalid null vector")
    # For q = 4 the three high bits of the horizontal syndrome vanish on V.
    # Check all eight possible sums agree with the computed binary nullspace.
    def span(vectors):
        return {tuple(sum(c*a for c, a in zip(coeffs, col)) % p for col in zip(*vectors))
                for coeffs in product(range(p), repeat=len(vectors))}

    if q == 4:
        high = [[v[i] >> 1 for v in labels] for i in range(3)]
        require(len(span(high)) == 8 and span(high) == span(basis), "wrong check space")
    # A field-valued affine equation after relabelling would induce one
    # prime-field check per digit. On each coordinate its normalized values
    # would be either all zero or all distinct, including the zero symbol.
    digits = span(basis) if basis else {(0,) * size}
    tested = 0
    for checks in product(digits, repeat=s):
        if not any(any(d) for d in checks):
            continue
        tested += 1
        values = list(zip(*checks))
        counts = [len({(0,) * s, *values[i:i + q - 1]}) for i in range(0, size, q - 1)]
        require(any(1 < n < q for n in counts), "possible hyperplane")
    print(f"q={q}, m=3, n={len(columns)}, weight-3 words={len(rows)}, "
          f"rank over F_{p}={size-len(basis)}/{size}, "
          f"nullity={len(basis)}, nonzero field checks excluded={tested}")


if __name__ == "__main__":
    for order in (4, 5):
        check(order)
