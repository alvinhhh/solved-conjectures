"""Test the translations on small multiplication tables. No dependencies."""

from itertools import combinations, product
from math import prod


def check(condition):
    if not condition:
        raise ArithmeticError("factorization check failed")


class Group:
    def __init__(self, elements, law):
        labels = list(elements)
        index = {g: i for i, g in enumerate(labels)}
        self.labels = labels
        self.G = range(len(labels))
        self.table = [[index[law(g, h)] for h in labels] for g in labels]
        m = self.mul
        check(all(m(0, x) == m(x, 0) == x for x in self.G))
        self.inv = [next(y for y in self.G if m(x, y) == m(y, x) == 0)
                    for x in self.G]
        check(all(m(m(x, y), z) == m(x, m(y, z))
                  for x, y, z in product(self.G, repeat=3)))

    def mul(self, x, y):
        return self.table[x][y]

    def factors(self, blocks):
        values = {0}
        for block in blocks:
            values = {self.mul(g, x) for x in block for g in values}
        return len(values) == len(self.G) == prod(map(len, blocks))

    def check_new(self, old, new):
        check(list(map(len, old)) == list(map(len, new)))
        check(len(set().union(*new)) == sum(map(len, new)))
        check(self.factors(new))

    def triple(self, blocks):
        A, B, C = blocks
        m, inv = self.mul, self.inv
        a, other = A[:2]
        b, c = B[0], C[0]
        d = m(inv[a], m(other, m(b, c)))
        D = {m(inv[d], m(y, c)) for y in B}
        E = {m(inv[c], z) for z in C}
        check(D.isdisjoint(E))
        pairs = [m(q, inv[m(x, d)]) for x in A for q in D | E]
        check(pairs.count(inv[m(other, d)]) >= 2)
        check(len(set(pairs)) < len(pairs) <= len(self.G))
        v = next(x for x in self.G if x not in pairs)
        self.check_new(blocks, [{m(v, m(x, d)) for x in A}, D, E])

    def greedy(self, blocks):
        used, new = set(), []
        last = 0
        for block in blocks:
            base = {self.mul(self.inv[last], x) for x in block}
            banned = {self.mul(self.inv[x], y) for x in base for y in used}
            last = next(x for x in self.G if x not in banned)
            moved = {self.mul(x, last) for x in base}
            new.append(moved)
            used.update(moved)
        self.check_new(blocks, new)


def order_eight():
    for shape in [(8,), (4, 2), (2, 2, 2)]:
        def law(x, y):
            return tuple((a + b) % n for a, b, n in zip(x, y, shape))
        yield str(shape), Group(product(*map(range, shape)), law)

    # Elements are x^i y^j with yx = x^-1 y and y^2 = x^s.
    for name, s in [("dihedral", 0), ("quaternion", 2)]:
        def law(x, y):
            i, j = x
            k, t = y
            return (i + (-1)**j * k + s*j*t) % 4, (j + t) % 2
        yield name, Group(product(range(4), range(2)), law)


def larger():
    # C5 acted on faithfully by C4, with an optional extra C2.
    for n in (1, 2):
        def law(x, y):
            a, b, c = x
            i, j, k = y
            return (a + 2**b * i) % 5, (b + j) % 4, (c + k) % n
        group = Group(product(range(5), range(4), range(n)), law)
        ix = group.labels.index
        blocks = [[0, ix((0, 2, 0))], [ix((i, 0, 0)) for i in range(5)],
                  [0, ix((0, 1, 0))]]
        if n == 2:
            blocks.append([0, ix((0, 0, 1))])
        check(group.factors(blocks))
        if n == 1:
            group.triple(blocks)
        else:
            group.greedy(blocks)
        print("checked order", len(group.G), "sizes", list(map(len, blocks)))


def main():
    total = 0
    for name, group in order_eight():
        pairs = list(combinations(group.G, 2))
        count = 0
        for blocks in product(pairs, repeat=3):
            if group.factors(blocks):
                group.triple(blocks)
                count += 1
        print(name, "ordinary triples checked", count)
        total += count
    check(total == 31744)
    larger()


if __name__ == "__main__":
    main()
