"""Finite checks for the alternating and mixed packing criteria (Python 3.10+).

Use direct finite-field ranks for every coefficient vector of each example.
Separately test the dimension bound at exposed faces sampled by small weights.
"""
from fractions import Fraction
from itertools import combinations, product
from random import Random


def check(condition, *detail):
    if not condition:
        raise ValueError(detail)


class Field:
    """Tables for prime fields and F4 = F2[t]/(t^2+t+1), with t encoded as 2."""

    def __init__(self, q):
        self.q = q
        r = range(q)
        self.add = [[(a ^ b) if q == 4 else (a+b) % q for b in r] for a in r]
        self.neg = [self.add[a].index(0) for a in r]
        if q == 4:
            self.mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
        else:
            self.mul = [[a*b % q for b in r] for a in r]
        self.inv = [0] + [self.mul[a].index(1) for a in range(1, q)]
        for a, b, c in product(r, repeat=3):
            check(self.mul[a][self.add[b][c]] ==
                  self.add[self.mul[a][b]][self.mul[a][c]], "distributivity")
            check(self.mul[a][self.mul[b][c]] == self.mul[self.mul[a][b]][c],
                  "associativity")

    def rank(self, vectors):
        add, mul = self.add, self.mul
        basis = {}
        for v in vectors:
            for j in range(len(v)):
                if not v[j]:
                    continue
                if j not in basis:
                    scale = mul[self.inv[v[j]]]
                    basis[j] = [scale[a] for a in v]
                    break
                minus = mul[self.neg[v[j]]]
                v = [add[a][minus[b]] for a, b in zip(v, basis[j])]
        return len(basis)

    def matrix(self, a, b, marked):
        add, mul = self.add, self.mul
        c = [add[u][v] for u, v in zip(a, b)] if marked else b
        return [[add[mul[u][v]][self.neg[mul[x][y]]] for v, y in zip(c, a)]
                for u, x in zip(a, b)]

    def spans(self, matrices):
        """The maximum rank attainable on every subset, including the empty one."""
        n, d = len(matrices), len(matrices[0])
        scaled = [[[[self.mul[t][x] for x in row] for row in a]
                   for t in range(self.q)] for a in matrices]
        result = [0]*(1 << n)

        def visit(i, mask, m):
            if i == n:
                result[mask] = max(result[mask], self.rank(m))
                return
            visit(i+1, mask, m)
            for delta in scaled[i][1:]:
                nxt = [[self.add[x][y] for x, y in zip(row, extra)]
                       for row, extra in zip(m, delta)]
                visit(i+1, mask | (1 << i), nxt)

        visit(0, 0, [[0]*d for _ in range(d)])
        return close(result)


def close(values):
    for m in range(1, len(values)):
        for i in range(m.bit_length()):
            if m & (1 << i):
                values[m] = max(values[m], values[m ^ (1 << i)])
    return values


def pack(field, pairs):
    n = len(pairs)
    values = [0]*(1 << n)
    rows = {}
    for counts in product(*[(0, 1, 2) if mark else (0, 2) for _, _, mark in pairs]):
        vectors = [v for pair, c in zip(pairs, counts) for v in pair[:c]]
        if field.rank(vectors) != len(vectors):
            continue
        m = sum(1 << i for i, c in enumerate(counts) if c)
        size = len(vectors)
        values[m] = max(values[m], size)
        k = (size+1)//2
        if k >= 2:
            rows.setdefault(k, []).append(counts)
    return close(values), rows


def rational_rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for j in range(len(v)):
            if v[j] == 0:
                continue
            if j not in basis:
                basis[j] = [a/v[j] for a in v]
                break
            v = [a-v[j]*b for a, b in zip(v, basis[j])]
    return len(basis)
def exposed(k, rows, mixed):
    """Test distinct minimizer sets from the indicated integer weight box."""
    seen = set()
    n = len(rows[0])
    box = (0, 1, 2) if mixed else (-1, 0, 1)
    for w in product(box, repeat=n):
        costs = [sum(x*y for x, y in zip(row, w)) for row in rows]
        low = min(costs)
        if mixed and low == 0:
            continue
        face = tuple(row for row, cost in zip(rows, costs) if cost == low)
        if face in seen:
            continue
        seen.add(face)
        support = sum(any(col) for col in zip(*face))
        check(support-rational_rank(face) <= 3*k-3, k, w, face)
    return len(seen)


def trial(field, pairs):
    mixed = any(mark for _, _, mark in pairs)
    check(not mixed or field.q == 4, "unexpected marking")
    matrices = [field.matrix(*item) for item in pairs]
    check(all(field.rank(m) == 2 for m in matrices), "generator rank")
    check(all(all(row[i] == 0 for i, row in enumerate(m))
              for m, pair in zip(matrices, pairs) if not pair[2]), "diagonal")
    direct = field.spans(matrices)
    packed, rows = pack(field, pairs)
    check(direct == packed, field.q, pairs, direct, packed)
    total = sum(exposed(k, choices, mixed) for k, choices in rows.items())
    return len(direct), field.q ** len(pairs), total


def basis(n):
    return [tuple(int(i == j) for i in range(n)) for j in range(n)]


def example(field, n, seed, mixed):
    """Include genuinely non-coordinate planes, dependencies and repeated labels."""
    rng = Random(seed)
    unit = basis(n)
    result = [(unit[j], unit[j+1], bool(mixed and (j == 0 or seed % 2)))
              for j in range(0, n-1, 2)]
    while len(result) < 6:
        a, b = (tuple(rng.randrange(field.q) for _ in range(n)) for _ in range(2))
        if field.rank([a, b]) == 2:
            result.append((a, b, bool(mixed and rng.randrange(2))))
    if seed % 3 == 0:
        result[-1] = result[0]
    elif seed % 3 == 1:
        result[-1] = (unit[0], unit[2], mixed)
    return result


def counterexample():
    field = Field(2)
    unit = basis(4)
    edges = list(combinations(range(4), 2))
    matrices = [field.matrix(unit[a], unit[b], False) for a, b in edges]
    for (a, b), m in zip(edges, matrices):
        check(m == [[int({i, j} == {a, b}) for i in range(4)] for j in range(4)],
              "not the stated generator")
        check(field.rank(m) == 2, "rank")
    rho = field.spans(matrices)
    faces = [m for m, r in enumerate(rho) if r <= 2]
    facets = [m for m in faces if not any(m != t and m & t == m for t in faces)]
    check(len(faces) == 27 and len(facets) == 8 and max(map(int.bit_count, faces)) == 3,
          "octahedron")
    for m, r in enumerate(rho):
        has_pair = any((m & mask) == mask for mask in (33, 18, 12))
        check(r == (4 if has_pair else 2 if m else 0), m, r)
    for m in faces:
        count = sum(m & t == m for t in facets)
        check(count == 2**(3-m.bit_count()), m, count)
    print("K4 over F2: 64 supports, 27 faces, 8 facets, minimum free cardinality 3")


def main():
    counterexample()
    for q, mixed in [(2, False), (3, False), (4, False), (4, True)]:
        field = Field(q)
        stats = [trial(field, example(field, n, k+n, mixed))
                 for k, n in enumerate((4, 5, 6, 6, 7, 8))]
        a, b, c = map(sum, zip(*stats))
        print(f"F{q} {'mixed' if mixed else 'alternating'}: {len(stats)} families,"
              f" {a} supports, {b} coefficient vectors, {c} exposed faces")
    left, right = [[1,0,0],[0,1,0],[0,0,0]], [[0,0,0],[0,1,0],[0,0,1]]
    for q, rank in [(2, 2), (4, 3)]:
        check(Field(q).spans([left, right])[-1] == rank, "binary exception", q)
    print("Diagonal pair: maximum rank 2 over F2 and 3 over F4")


if __name__ == "__main__":
    main()
