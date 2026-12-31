"""Exact integer replay of six-coordinate support certificates."""
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, prod

UNIT = 10**16
BOUND = 610000

def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def pair(value):
    require(type(value) is list and len(value) == 2, "expected pair")
    return value


class Support:
    def __init__(self, atoms):
        columns = [tuple(a >> j & 1 for a in atoms) for j in range(6)]
        roles = list(dict.fromkeys(columns))
        self.partition = tuple(atoms) == (7, 24, 32)
        self.size = [columns.count(c) for c in roles]
        self.bits = [1 << i for i in range(len(roles))]
        self.atoms = [sum(b * v for b, v in zip(self.bits, row))
                      for row in zip(*roles)]
        self.full = sum(self.bits)
        self.masks = range(self.full + 1)
        self.directions = (sorted(self.atoms[1:]) +
                           [s for s in self.masks if s not in self.atoms])

        indices = range(len(roles))
        self.pairs = []
        for i, j in combinations_with_replacement(indices, 2):
            count = self.pair_count(self.size, i, j)
            if count:
                self.pairs.append((i, j, count))
        self.k = 1 + len(roles) + len(self.pairs)
        self.f = [self.k + (self.full if (self.full ^ s) in self.bits else s)
                  for s in self.masks]
        self.rows = list(self.local_rows())
        self.norm = self.full + len(atoms) * len(self.rows)

    @staticmethod
    def pair_count(counts, i, j):
        return comb(counts[i], 2) if i == j else counts[i] * counts[j]

    def local_rows(self):
        choices = prod(self.size)
        for counts in product(*(range(n + 1) for n in self.size)):
            h = [1, *counts] + [self.pair_count(counts, i, j) for i, j, _ in self.pairs]
            row = [(i, choices * x) for i, x in enumerate(h) if x]
            options = []
            for bit, n, c in zip(self.bits, self.size, counts):
                options.append([(b, m) for b, m in ((0, n - c), (bit, c)) if m])
            for outcome in product(*options):
                mask, multiplicities = zip(*outcome)
                row.append((self.f[sum(mask)], -prod(multiplicities)))
            yield row

        for a, b in combinations(self.bits, 2):
            for s in self.masks:
                if not s & (a | b):
                    yield [(self.f[s | a], 1), (self.f[s | b], 1),
                           (self.f[s], -1), (self.f[s | a | b], -1)]

        start = 1 + len(self.bits)
        for index, (i, j, _) in enumerate(self.pairs, start):
            if i == j:
                yield [(index, 1)]
        differences = {tuple(bool(a & b) - bool(c & b) for b in self.bits)
                       for a, c in combinations(self.atoms, 2)}
        for v in sorted(differences):
            yield [(index, count * v[i] * v[j])
                   for index, (i, j, count) in enumerate(self.pairs, start)]

    def moment(self, weights):
        return [sum(w for s, w in weights if s & b) for b in self.bits]

    def leaf(self, cell, entries, scale, exact):
        require(type(entries) is list, "expected sparse multipliers")
        first = self.atoms[0]
        t = {first: scale}
        local = [[] for _ in cell]
        margin = 0
        seen = set()
        for entry in entries:
            index, value = pair(entry)
            require(type(index) is int and type(value) is int, "noninteger entry")
            require(0 <= index <= self.norm and index not in seen, "invalid row index")
            seen.add(index)
            require(index < len(cell) - 1 or value >= 0, "negative multiplier")
            if index == self.norm:
                margin = value
            elif index < self.full:
                t[self.directions[index]] = -value
                t[first] += value
            else:
                block, row = divmod(index - self.full, len(self.rows))
                local[block].append((row, value))

        u = self.moment(t.items())
        loss = 0
        for w, terms in zip(cell, local):
            d = sum(w)
            x = self.moment(list(zip(self.atoms, w)))
            r = [622 * d * scale]
            r.extend(311 * n * (scale * xi + d * ui)
                     for n, xi, ui in zip(self.size, x, u))
            r.extend(311 * n * (x[i] * u[j] + x[j] * u[i])
                     for i, j, n in self.pairs)
            r.extend([0] * len(self.masks))
            for s, v in t.items():
                r[self.f[s]] -= 230 * d * v
            for s, v in zip(self.atoms, w):
                r[self.f[s]] -= (230 * scale + margin) * v
            for row, value in terms:
                for j, coeff in self.rows[row]:
                    r[j] -= coeff * value
            for j, z in enumerate(r):
                if j < self.k or (j > self.k and z < 0):
                    loss += (BOUND * abs(z) + d - 1) // d
        if exact:
            require(loss == 0, "inexact identity")
        else:
            require(margin > loss, "insufficient margin")
        return margin - loss

    def check(self, tree, tick=lambda: None):
        def visit(node, cell, depth):
            tick()
            require(depth <= 64, "tree too deep")
            if type(node) is list:
                yield self.leaf(cell, node, UNIT, False)
                return
            require(type(node) is dict, "expected branch or leaf")
            if node.keys() == {"exact"}:
                scale, entries = pair(node["exact"])
                require(type(scale) is int and scale > 0, "invalid exact scale")
                self.leaf(cell, entries, scale, True)
                yield None
                return
            require(node.keys() == {"e", "children"}, "invalid branch")
            i, j = pair(node["e"])
            require(type(i) is int and type(j) is int and
                    0 <= i < j < len(cell), "invalid edge")
            a, b = cell[i], cell[j]
            p, q = sum(a), sum(b)
            nums = [q * x + p * y for x, y in zip(a, b)]
            divisor = gcd(*nums)
            midpoint = [x // divisor for x in nums]
            for k, child in zip((i, j), pair(node["children"])):
                subcell = cell.copy()
                subcell[k] = midpoint
                yield from visit(child, subcell, depth + 1)

        root = [[int(i == j) for j in self.atoms] for i in self.atoms]
        result = list(visit(tree, root, 0))
        if self.partition:
            require(self.size == [3, 2, 1] and self.atoms == [1, 2, 4] and
                    len(self.rows) == 35 and result == [None] * 7, "partition shape")
            check_contacts(tree)
        return result


def rank(rows):
    """Integer elimination without division. The entries to the left stay zero."""
    basis = {}
    for row in rows:
        for i in range(len(row)):
            a = row[i]
            if not a:
                continue
            if i not in basis:
                basis[i] = row
                break
            pivot = basis[i]
            row = tuple(pivot[i]*x - a*y for x, y in zip(row, pivot))
    return len(basis)


def check_contacts(tree):
    """Read the seven exact identities after verifying the same tree in full."""
    central = [(2, 1, 1), (1, 1, 0), (1, 1, 2)]
    twice_q = (1, 3, 5, 11, 1, 1, -1, -3, -4)
    grid = [(a, b, w) for a in range(4) for b in range(3) for w in range(2)]
    ranks = []

    def visit(node, vertices, path):
        if "exact" not in node:
            i, j = node["e"]
            a, b = vertices[i], vertices[j]
            mid = [x * sum(b) + y * sum(a) for x, y in zip(a, b)]
            divisor = gcd(*mid)
            midpoint = tuple(x // divisor for x in mid)
            for digit, k in enumerate((i, j)):
                child = vertices[:k] + [midpoint] + vertices[k+1:]
                visit(node["children"][digit], child, path + str(digit))
            return

        _, cert = node["exact"]
        positive = {idx for idx, value in cert if value > 0}
        contacts = []
        for j in range(3):
            # Seven shared rows. Each vertex has 24 count rows, six score
            # inequalities, two repeated-role coefficients and three curvatures.
            offset = 7 + 35*j
            require(all(offset+k in positive for k in (25, 27, 29)), "missing full score")
            rows = [(1, a, b, w, comb(a, 2), comb(b, 2), a*b, a*w, b*w,
                     6 - (1-w)*(3-a)*(2-b))
                    for k, (a, b, w) in enumerate(grid) if offset+k in positive]
            contacts.append(rows)
        if path == "1010":
            require(vertices == central, "central triangle")
            for rows in contacts:
                require(rank([r[:-1] for r in rows]) == 9, "underdetermined contacts")
                require(all(sum(x*y for x, y in zip(r, twice_q)) == 2*r[-1] for r in rows),
                        "wrong contact solution")
        else:
            require(all(min(v) == 0 or v in central for v in vertices), "stray vertex")
            for left, right in combinations(contacts, 2):
                rows = left + right
                ranks.append((rank([r[:-1] for r in rows]), rank(rows)))

    visit(tree, [(1, 0, 0), (0, 1, 0), (0, 0, 1)], "")
    require(sorted(ranks) == [(8, 9)]*4 + [(9, 10)]*14, "wrong contact ranks")
