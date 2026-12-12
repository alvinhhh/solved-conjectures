"""Check finite support constructions in units of one target, using exact arithmetic."""
from fractions import Fraction as F
from itertools import combinations
from math import ceil, factorial, floor, isqrt


def require(condition, message):
    if not condition:
        raise ValueError(message)


def envelope(m, n):
    s = m * (m - 1)
    h = 1
    while h * (h + 1) * n < s:
        h += 1
    return F((h - 1) * n, 2) + F(s, 2 * h), h


def check(m, n, columns, lower, exact=False):
    """Every stored incidence must be positive. Zeroes are implicit."""
    require(len(columns) == n, "column count")
    loads = [F(0)] * m
    used = set()
    edges = 0
    for col in columns:
        require(sum(col.values()) == 1, "column margin")
        for i, mass in col.items():
            require(0 <= i < m and mass > 0, "invalid incidence")
            loads[i] += mass
        for pair in combinations(sorted(col), 2):
            require(pair not in used, "positive rectangle")
            used.add(pair)
        edges += len(col)
    require(all(x == F(n, m) for x in loads), "row margin")
    upper, _ = envelope(m, n)
    require(lower <= edges - n <= upper, "excess bounds")
    if exact:
        require(edges - n == lower, "exact excess")
    if m <= 12 and n <= 24:
        # Distinct row differences test all alternating sums for this row pair.
        cost = [[0 if i in col else 4 ** (n * i + j)
                 for j, col in enumerate(columns)] for i in range(m)]
        for u, v in combinations(cost, 2):
            require(len({x - y for x, y in zip(u, v)}) == n, "cost tie")
        require(all(cost[i][j] == 0 for j, col in enumerate(columns) for i in col),
                "positive cost on support")


def pair_plan(m, n):
    if m == 1:
        return [{0: F(1)} for _ in range(n)]
    if m == 2:
        columns = [{i: F(1)} for i in range(2) for _ in range(n // 2)]
        if n % 2:
            columns.append({0: F(1, 2), 1: F(1, 2)})
        return columns
    base, extra = divmod(n - m * (m - 1) // 2, m)
    private = [base + (i < extra) for i in range(m)]
    columns = [{i: F(1)} for i, count in enumerate(private) for _ in range(count)]
    for i, j in combinations(range(m), 2):
        w = F(1, 2) + F(private[j] - private[i], m)
        columns.append({i: w, j: 1 - w})
    return columns


def complete(m, n, a, core):
    """Put each core remainder on its own columns, then fill in order."""
    d = F(n, m)
    residual = [d] * a
    columns = list(core)
    for col in core:
        require(sum(col.values()) == 1, "partial core column")
        for i, mass in col.items():
            residual[i] -= mass
    require(min(residual) >= 0, "core overload")
    require(sum(x > 0 for x in residual) <= (m - a) * d, "reserve")
    for i, x in enumerate(residual):
        columns.extend({i: F(1)} for _ in range(floor(x)))
        if x > floor(x):
            columns.append({i: x - floor(x)})
    require(len(columns) <= n, "too many columns")
    columns.extend({} for _ in range(n - len(columns)))
    j = len(core)
    for i in range(a, m):
        supply = d
        while supply:
            require(j < n, "supply left over")
            demand = 1 - sum(columns[j].values())
            sent = min(supply, demand)
            if sent:
                columns[j][i] = sent
                supply -= sent
            if sent == demand:
                j += 1
    return columns


def plane(m, n, q):
    d = F(n, m)
    require(q >= 2 and all(q % p for p in range(2, isqrt(q) + 1)), "prime")
    require(q > d and q*q + 2*q*d <= n, "plane parameters")
    h = ceil(q / d)
    core = []
    for x in range(q):
        for y in range(q):
            col = {s*q + (y - s*x) % q: d/q for s in range(h - 1)}
            col[(h - 1)*q + (y - (h - 1)*x) % q] = 1 - (h - 1)*d/q
            core.append(col)
    lower = (h - 1) * q*q
    require(lower >= q**3 / d - q*q, "plane estimate")
    check(m, n, complete(m, n, h*q, core), lower)


def packing(vertices, k, depth):
    if len(vertices) < k or not depth:
        return []
    step = factorial(k)
    t = 1 + (len(vertices) // k - 1) // step * step
    groups = [vertices[i*t:(i+1)*t] for i in range(k)]
    blocks = [tuple(group[(x + i*y) % t] for i, group in enumerate(groups))
              for x in range(t) for y in range(t)]
    for group in groups:
        blocks.extend(packing(group, k, depth - 1))
    return blocks


def template(size, k, depth):
    blocks = packing(range(size), k, depth)
    pairs = set()
    for block in blocks:
        require(len(set(block)) == k, "block size")
        for pair in combinations(sorted(block), 2):
            require(pair not in pairs, "repeated pair in packing")
            pairs.add(pair)
    deficit = size**2 - len(blocks)*k*(k - 1)
    require(deficit <= F(size**2, k**depth) + 2*depth*k*factorial(k)*size,
            "packing estimate")
    return blocks


def transition(m, n, size=4, bound=12):
    s = m * (m - 1)
    require(2*n <= s <= bound*n, "transition parameters")
    u, h = envelope(m, n)
    h = max(2, h)
    require(h + 1 <= size, "template too small")
    step = factorial(size)
    q = 1 + ((m - 2*bound) // size - 1) // step * step
    require(q > 0, "insufficient rows")
    left, right = F(1, h*(h - 1)), F(1, h*(h + 1))
    weight = (F(n, s) - right) / (left - right)
    require(0 <= weight <= 1, "interpolation")
    require(s * (weight/h + (1 - weight)/(h + 1)) == u, "envelope")
    t = floor(weight*q)
    blocks = {k: template(size, k, 4) for k in (h, h + 1)}
    core = []
    for y in range(q):
        k = h if y < t else h + 1
        for x in range(q):
            for block in blocks[k]:
                core.append({i*q + (x + i*y) % q: F(1, k) for i in block})
    lower = q * (t*len(blocks[h])*(h - 1) + (q - t)*len(blocks[h + 1])*h)
    require(sum(len(col) - 1 for col in core) == lower, "transition count")
    check(m, n, complete(m, n, size*q, core), lower)


def main():
    count = 0
    for m in range(1, 21):
        start = max(m, m * (m - 1) // 2)
        for n in range(start, start + 3*m):
            value = n % 2 if m == 2 else m * (m - 1) // 2
            check(m, n, pair_plan(m, n), value, exact=True)
            count += 1
    planes = [(12, 12, 2), (18, 19, 3), (40, 40, 5), (40, 41, 5),
              (100, 101, 7), (100, 200, 11), (235, 450, 19)]
    for args in planes:
        plane(*args)
    packings = [(size, k, depth) for size in (5, 44, 150)
                for k in range(2, 7) for depth in (1, 3, 6)]
    for args in packings:
        template(*args)
    count_mixed = 0
    for m in (124, 220):
        s = m * (m - 1)
        for n in (s//12, s//10, s//6 - 1, s//6, s//6 + 1, s//4, s//2 - 1, s//2):
            transition(m, n)
            count_mixed += 1
    print(f"Verified {count} pair and small-row plans, {len(planes)} affine plans, "
          f"{len(packings)} packings and {count_mixed} transition plans.")


if __name__ == "__main__":
    main()
