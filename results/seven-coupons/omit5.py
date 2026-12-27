"""Exact verification for five independent omitted triples on [7], Python 3.10+."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
import json
from pathlib import Path


def require(condition, detail="certificate check failed"):
    if not condition:
        raise ArithmeticError(detail)


# Integer pairs represent a + b sqrt(14). Keep denominators outside the kernels.
def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c + 14*b*d, a*d + b*c


def scale(x, n):
    return x[0]*n, x[1]*n


def sign(x):
    a, b = x
    if b < 0:
        return -sign((-a, -b))
    if a >= 0:
        return int(a != 0 or b != 0)
    return 1 if 14*b*b > a*a else -1


def check_matrix(G):
    for i, row in enumerate(G):
        require(len(row) == len(G))
        gap = row[i]
        for j, entry in enumerate(row):
            require(G[j][i] == entry)
            if i != j:
                gap = add(gap, scale(entry, -sign(entry)))
        require(sign(gap) > 0)


def integer_tree(x):
    return type(x) is int or (type(x) is list and all(map(integer_tree, x)))


data = json.loads(Path(__file__).with_name("omit5.json").read_text())
S, D = data["scale"], data["denominator"]
require(type(S) is type(D) is int and S > 0 and D > 0)
DEN = 144*S*S*D
WEIGHTS = defaultdict(list)
for kind, c, main, aux, G in data["blocks"]:
    require(type(c) is int and -1 <= c <= 7 and integer_tree([main, aux, G]))
    require(len(G) == len(aux))
    check_matrix(G)
    WEIGHTS[kind].append((c, main, aux, G))


@cache
def prepare(kind, sizes):
    profiles = [p for p in product(*(range(n+1) for n in sizes)) if sum(p) == 3]
    result = []
    for c, main, aux, G in WEIGHTS[kind]:
        eligible = [p for p in profiles if c == -1 or 0 < p[c] < sizes[c]]
        require(all(len(row) == len(eligible) for row in main + aux))
        result.append((c, {p: i for i, p in enumerate(eligible)}, main, aux, G))
    return result


@cache
def entry(kind, sizes, index, i, j):
    _, _, main, aux, G = prepare(kind, sizes)[index]
    acc = (0, 0)
    for row in main:
        acc = add(acc, scale(mul(row[i], row[j]), D))
    for s, u in enumerate(aux):
        for t, v in enumerate(aux):
            acc = add(acc, scale(mul(mul(u[i], v[j]), G[s][t]), S*S))
    return acc


def pop(x):
    return x.bit_count()


def label(q):
    x, y, z = q
    return ''.join(map(str, (pop(x & y), pop(x & z), pop(y & z), pop(x & y & z))))


def single(kind, q, u, v):
    x, y, z = q
    cells = [a & b & c for a, b, c in product((127 ^ x, x), (127 ^ y, y), (127 ^ z, z))]
    sizes = tuple(map(pop, cells))
    a = tuple(pop(m & u) for m in cells)
    b = tuple(pop(m & v) for m in cells)
    acc = (0, 0)
    for index, (c, ix, *_) in enumerate(prepare(kind, sizes)):
        if a not in ix or b not in ix:
            continue
        factor = 1 if c == -1 else sizes[c]*pop(cells[c] & u & v) - a[c]*b[c]
        acc = add(acc, scale(entry(kind, sizes, index, ix[a], ix[b]), factor))
    return acc


def average_numerator(q):
    # 60 is a common denominator for the ten choices of roots
    # and the one, two or six orderings tying for the smallest label.
    total = (0, 0)
    for ix in combinations(range(5), 3):
        roots = tuple(q[i] for i in ix)
        u, v = [x for i, x in enumerate(q) if i not in ix]
        orders = list(permutations(roots))
        key = min(map(label, orders))
        selected = [p for p in orders if label(p) == key]
        require(len(selected) in (1, 2, 6))
        for p in selected:
            total = add(total, scale(single(key, p, u, v), 6//len(selected)))
    return total


TRIPLES = [i for i in range(128) if pop(i) == 3]


@cache
def relabel(n):
    return [[sum(1 << j for j, i in enumerate(p) if code & (1 << i))
             for code in range(1 << n)] for p in permutations(range(n))]


def key(q):
    # Sort seven rows of the incidence matrix for each order of the columns.
    codes = [sum(1 << j for j, x in enumerate(q) if x & (1 << i)) for i in range(7)]
    return min(tuple(sorted(t[c] for c in codes)) for t in relabel(len(q)))


def check():
    # Build all orbits by adjoining every possible next triple to each representative.
    outcomes = [()]
    for n in range(1, 6):
        expanded = (p+(t,) for p in outcomes for t in TRIPLES)
        outcomes = list({key(q): q for q in expanded}.values())
        print(n, len(outcomes))
    require(len(outcomes) == 272)
    # sqrt(14)/(4+sqrt(14)) = 2 sqrt(14) - 7
    h2 = mul((-7, 2), (-7, 2))
    L = add((1, 0), scale(mul(h2, h2), -1))
    counts = Counter()
    for q in outcomes:
        x, y, z, u, v = q
        success = int(x & y & z & u & v == 0)
        target = scale(add(L, (-success, 0)), 60*DEN)
        diff = add(target, scale(average_numerator(q), -1))
        good = any(all(t == m or not (t & m) for t in q) for m in TRIPLES)
        if good:
            require(diff == (0, 0), (q, diff))
        else:
            require(sign(add(scale(diff, 500), (-60*DEN, 0))) > 0, (q, diff))
        counts[good] += 1
    require(counts == {True: 15, False: 257})
    print("All 272 patterns checked, 15 zero and 257 above 1/500.")


if __name__ == "__main__":
    check()
