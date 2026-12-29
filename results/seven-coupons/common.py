"""Verify the balanced comparison for draws 3 through 12. Python 3.10+."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, groupby, permutations, product
from math import comb
from pathlib import Path
import json


def require(ok, detail="invalid certificate"):
    if not ok:
        raise ArithmeticError(detail)


T = tuple(m for m in range(128) if m.bit_count() == 3)
POINTS = tuple(1 << i for i in range(7))
MEMBERS = {t: tuple(b for b in POINTS if b & t) for t in T}
U = Q(7, 4)
COUNTS = (1, 1, 4, 14, 62, 272, 1307, 6178)


@cache
def tied_orders(lengths):
    """Translations of binary column masks by permutations of tied rows."""
    runs = []
    first = 0
    for size in lengths:
        runs.append(tuple(permutations(range(first, first + size))))
        first += size
    maps = []
    for parts in product(*runs):
        table = bytearray(256)
        for i, j in enumerate(sum(parts, ())):
            for b in range(1 << j, 1 << first, 2 << j):
                for a in range(b, b + (1 << j)):
                    table[a] |= 1 << i
        maps.append(bytes(table))
    return maps


def canonical(word):
    """Return the least sorted column vector and one realizing point order."""
    counts = {p: sum(bool(t & p) for t in word) for p in POINTS}

    def tag(t):
        return (tuple(sorted(counts[p] for p in MEMBERS[t])),
                tuple(sorted((t & u).bit_count() for u in word)))

    tagged = sorted((tag(t), t) for t in word)
    shape = tuple(len(list(g)) for _, g in groupby(tagged, key=lambda a: a[0]))
    cols = bytes(sum(1 << i for i, (_, t) in enumerate(tagged) if t & p)
                 for p in POINTS)
    best = None
    for order in tied_orders(shape):
        moved = cols.translate(order)
        key = bytes(sorted(moved))
        if best is None or key < best:
            best = key
            chosen = moved
    return best, tuple(sorted(POINTS, key=lambda p: chosen[p.bit_length() - 1]))


def relabel(word, order, representative, reference):
    """Return the triple permutation taking word to representative."""
    sigma = dict(zip(order, reference))
    image = {t: sum(sigma[p] for p in MEMBERS[t]) for t in T}
    require(sorted(image[t] for t in word) == sorted(representative),
            "invalid orbit identification")
    return tuple(T.index(image[t]) for t in T)


def catalogue():
    reps = [[()]]
    weight = [[1]]
    edge = []
    for d in range(1, 8):
        ids = {}
        next_reps, orders, total, level = [], [], [], []
        for prefix, count in zip(reps[-1], weight[-1]):
            row = []
            for t in T:
                word = prefix + (t,)
                key, order = canonical(word)
                if key not in ids:
                    ids[key] = len(next_reps)
                    next_reps.append(word)
                    orders.append(order)
                    total.append(0)
                j = ids[key]
                total[j] += count
                move = relabel(word, order, next_reps[j], orders[j]) if d in (3, 5, 6) else ()
                row.append((j, move))
            level.append(row)
        require(len(total) == COUNTS[d] and sum(total) == 35**d, "orbit count")
        reps.append(next_reps)
        weight.append(total)
        edge.append(level)
    return reps, weight, edge


def split_forms(d):
    ans = [tuple((-6, 17, 19, 0)[(t & a).bit_count()] for t in T) for a in T]
    if d == 4:
        return ans
    pairs = [m for m in range(128) if m.bit_count() == 2]
    for a, b in combinations(pairs, 2):
        if a & b:
            continue
        s = [int((t & a).bit_count() == 1) + int((t & b).bit_count() == 1) for t in T]
        ans.append(tuple(16*y - 1 for y in s))
        ans.append(tuple(35*(t & (a | b)).bit_count() + 70*y - 64 for t, y in zip(T, s)))
    require(len(ans) == 245)
    return ans


def adjustment(data, d, edge):
    """Sum all ordered coefficients of the squares and cuts in each orbit."""
    total = [0] * COUNTS[d]
    for i, rows in data["matrices"]:
        require(type(i) is int and 0 <= i < COUNTS[d-2])
        require(all(1 <= len(row) <= 35 and all(type(a) is int for a in row)
                    for row in rows))
        # Leading zero entries have been suppressed.
        vectors = [[0] * (35-len(row)) + row for row in rows]
        for j, (prefix, move) in enumerate(edge[d-2][i]):
            for l in range(j, 35):
                index = edge[d-1][prefix][move[l]][0]
                total[index] += (1 + (l > j)) * sum(x[j]*x[l] for x in vectors)
    forms = split_forms(d)
    for i, m, c in data["cuts"]:
        require(type(i) is int and 0 <= i < COUNTS[d-1])
        require(type(m) is int and 0 <= m < len(forms))
        require(type(c) is int and c >= 0)
        for (index, _), v in zip(edge[d-1][i], forms[m]):
            total[index] += c*v
    return total


def reduce_power(k, d):
    """Coefficients of the truncated Chebyshev series and the total error."""
    n = k - 1
    basis = [[1]+[0]*(d-1), [-1, 2]+[0]*(d-2)]
    for _ in range(d-2):
        p, q = basis[-2:]
        basis.append([4*r-2*v-u for r, v, u in zip([0]+q, q, p)])
    a = [Q((1+(j > 0))*comb(2*n, n-j), 4**n) if j <= n else 0 for j in range(d)]
    return [sum(t*w for w, t in zip(a, row)) for row in zip(*basis)], 15*U*(1-sum(a))


def intersections(word):
    """Unnormalized inclusion-exclusion counts on all subsets of positions."""
    d = len(word)
    counts = [0]*(d+1)
    for m in range(1, 128):
        rank = m.bit_count()
        if rank <= 4:
            counts[sum(not t & m for t in word)] += (-1)**(rank+1)
    return tuple(sum(c*comb(j, i) for j, c in enumerate(counts)) for i in range(1, d+1))


def check(k, d, data, counts, weight, edge):
    require((data["d"], data["k"]) == (d, k))
    scale = data["scale"]
    require(type(scale) is int and scale > 0)
    cost = adjustment(data, d, edge)
    p, loss = reduce_power(k, d)
    coeff = [a*U**i/comb(d, i) for i, a in enumerate(p, 1)]
    target = 5-3*Q(3,4)**k-4*Q(1,4)**k
    # The two shortest certificates are in probability units.
    factor = (U**k if d == 4 else Q(1)) / scale**2
    margin = min(sum(a*b for a, b in zip(coeff, row)) - factor*c/w
                 for row, c, w in zip(counts, cost, weight[d])) - loss - target
    require(margin > 0, (d, k, margin))
    print("draws", k, "degree", d, "orbits", len(counts), "margin", margin, flush=True)


def main():
    reps, weight, edge = catalogue()
    for d, horizons in ((4, range(3, 5)), (6, range(5, 9)), (7, range(9, 13))):
        counts = [intersections(word) for word in reps[d]]
        for k in horizons:
            path = Path(__file__).with_name(f"common{k}.json")
            data = json.loads(path.read_text(encoding="utf-8"))
            check(k, d, data, counts, weight, edge)
    print("Verified all ten balanced comparisons.")


if __name__ == "__main__":
    main()
