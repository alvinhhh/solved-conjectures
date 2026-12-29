"""Small checks for the row-permutation criterion. Python 3.10+, standard library."""
from collections import Counter
from itertools import combinations, permutations
from math import gcd


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def cycle_types(m):
    # One representative per partition of m into parts of size >=2, for m<=5.
    yield (*range(1, m), 0)
    if m >= 4:
        yield (1, 0, *range(3, m), 2)


def patterns(m):
    for p in cycle_types(m):
        for q in permutations(range(m)):
            if any(q[i] in (i, p[i]) for i in range(m)):
                continue
            reached = {0}
            for _ in range(m):
                reached |= {r[i] for i in reached for r in (p, q)}
            if len(reached) == m:
                yield p, q


def cofactor(p, q):
    """M(t) with last index grounded. Each entry is constant plus t times slope."""
    return [[(int(q[i] == j) - int(p[i] == j), int(i == j) - int(q[i] == j))
             for j in range(len(p) - 1)] for i in range(len(p) - 1)]


def determinant(a):
    n = len(a)
    coeff = [0] * (n + 1)
    for sigma in permutations(range(n)):
        term = [(-1) ** sum(x > y for x, y in combinations(sigma, 2))]
        for i, j in enumerate(sigma):
            c, d = a[i][j]
            term = [c * u + d * v for u, v in zip(term + [0], [0] + term)]
        coeff = [u + v for u, v in zip(coeff, term)]
    require(any(coeff), "zero polynomial")
    while coeff[-1] == 0:
        coeff.pop()
    return coeff


def primitive(f):
    f = f[:]
    while f[0] == 0:
        f.pop(0)
    while not sum(f):
        g = [-f[0]]
        for c in f[1:-1]:
            g.append(g[-1] - c)
        require(f[-1] == g[-1], "factor t-1")
        f = g
    content = gcd(*f) * (1 if f[-1] > 0 else -1)
    return tuple(c // content for c in f)


def rank_mod(rows, p):
    # Copy the argument because each test appends only one difference row.
    a = [[c % p for c in row] for row in rows]
    pivot = 0
    for j in range(len(a[0])):
        pick = next((i for i in range(pivot, len(a)) if a[i][j]), None)
        if pick is None:
            continue
        a[pivot], a[pick] = a[pick], a[pivot]
        inv = pow(a[pivot][j], -1, p)
        for i in range(pivot + 1, len(a)):
            ratio = inv * a[i][j] % p
            a[i] = [(u - ratio * v) % p for u, v in zip(a[i], a[pivot])]
        pivot += 1
    return pivot


def linear_test(p, m, data):
    possible, separated = set(), set()
    differences = [[int(i == a) - int(i == b) for i in range(m - 1)]
                   for a, b in combinations(range(m), 2)]
    for matrix, f in data:
        for k in range(2, p):
            singular = sum(c * k**i for i, c in enumerate(f)) % p == 0
            a = [[c + k * d for c, d in row] for row in matrix]
            rank = rank_mod(a, p)
            require(singular == (rank < m - 1), ("rank", p, m, k))
            if singular:
                possible.add(k)
                if all(rank_mod(a + [u], p) > rank for u in differences):
                    separated.add(k)
    return possible, separated


def direct(p, m):
    """Normalize an arbitrary moved arrow to 0 -> 1 by affine conjugation."""
    if m > p:
        return set()
    slopes = set()
    for tail in combinations(range(2, p), m - 2):
        rows = (0, 1, *tail)
        for rest in permutations((0, *tail)):
            image = (1, *rest)
            if any(r == y for r, y in zip(rows, image)):
                continue
            pi = list(range(p))
            for i, j in zip(rows, image):
                pi[i] = j
            for k in range(2, p):
                if k in slopes:
                    continue
                # Use the entire difference permutation, independently of the pencils.
                if len({(k * r - pi[r]) % p for r in range(p)}) == p:
                    pairs = {((pi[r] + c) % p, (k * r + c) % p)
                             for r in range(p) for c in range(p)}
                    require(len(pairs) == p * p, ("cells", p, m, k))
                    slopes.add(k)
    return slopes


# The complete signed lists for the last index grounded. Coefficients
# are in ascending order. In particular the factor 2 at m=4 is retained.
RAW = {
    2: {},
    3: {(1, -1, 1): 1},
    4: {(0, -2, 2): 2, (-1, 1, -1, 1): 2, (1, -2, 2): 1, (0, 2, -2, 1): 1},
    5: {(0, -2, 3, -2, 1): 6, (-1, 2, -3, 2): 6, (1, -2, 3, -2, 1): 5,
        (0, 2, -3, 2): 5, (1, -3, 4, -2, 1): 1, (1, -1, 1, -1, 1): 1,
        (1, -2, 4, -3, 1): 1},
}


def cycles():
    """Check both list constructions against the full prime-field permutation."""
    counts = [0, 0]
    for p in range(3, 212, 2):
        if any(p % q == 0 for q in range(2, p)):
            continue
        for d in range(1, 11):
            if p <= d*d + d:
                continue
            for linear in (0, 1):
                for t in range(p):
                    if (t*t - linear*t + d) % p:
                        continue
                    case = (p, d, linear, t)
                    require(t not in (0, 1), ("slope", case))
                    u = list(range(d + 1 - linear))
                    v = [(t+i) % p for i in range(-linear, d + 1 - linear)]
                    points = u + v[::-1]
                    require(len(set(points)) == 2*d+2-linear, ("support", case))
                    pi = list(range(p))
                    for y, x in zip(points, points[1:] + points[:1]):
                        pi[x] = (y + t * (x - y)) % p
                    require(len(set(pi)) == p, ("images", case))
                    require({r for r in range(p) if pi[r] != r} == set(points),
                            ("moved", case))
                    require(len({(t*r - pi[r]) % p for r in range(p)}) == p,
                            ("orthogonality", case))
                    counts[linear] += 1
    require(min(counts) > 0, "both cycles exercised")
    print("cycle witnesses, even and odd", counts)


def main():
    all_data = {}
    for m in range(2, 6):
        matrices = [cofactor(a, b) for a, b in patterns(m)]
        data = [(a, determinant(a)) for a in matrices]
        require(Counter(tuple(f) for _, f in data) == RAW[m], ("cofactors", m))
        all_data[m] = data
        factors = sorted({primitive(f) for _, f in data})
        print("rows", m, "patterns", len(data), "primitive low to high", factors)
        if m == 3:
            require(factors == [(1, -1, 1)], "three-row polynomial")
        if m == 4:
            require(set(factors) == {(1,), (1, 0, 1), (1, -2, 2), (2, -2, 1)},
                    "four-row polynomials")

    for p in [3, 5, 7, 11, 13, 17, 19]:
        lengths = []
        for m, data in all_data.items():
            possible, separated = linear_test(p, m, data)
            exact = direct(p, m)
            require(exact <= separated <= possible, ("necessary", p, m))
            if p > m * (m - 1) // 2:
                require(separated == exact, ("sufficient", p, m))
            if exact:
                lengths.append(m)
        require(2 not in lengths, "no two-row trade")
        if p > 3:
            require((3 in lengths) == (p % 3 == 1), ("three rows", p))
            require((4 in lengths) == (p % 4 == 1), ("four rows", p))
        if p > 7:
            require((not lengths) == (p % 12 == 11 and p % 5 != 1 and p % 7 in (3, 5, 6)),
                    ("through five", p))
        print("prime", p, "possible moved-row counts through five", lengths)
    cycles()
    print("All checks passed.")


if __name__ == "__main__":
    main()
