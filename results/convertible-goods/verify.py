"""Small exact checks of the conversion argument. Uses only the standard library."""
from fractions import Fraction as Q
from itertools import permutations, product


def require(condition, problem):
    if not condition:
        raise ArithmeticError(problem)


def validate(values, alpha, shares, converted):
    """Rows of shares are bundles. Columns are physical goods, before discount."""
    n, m = len(values), len(values[0])
    require(0 < alpha <= 1 and len(shares) == n, "dimensions or rate")
    require(all(len(row) == m for row in values + shares), "ragged table")
    require(converted <= set(range(m)), "invalid index")
    for g in range(m):
        col = [s[g] for s in shares]
        require(min(col) >= 0 and sum(col) == 1, "conservation")
        require(g in converted or max(col) == 1, "split whole good")
    for i, row in enumerate(values):
        effective = [v * (alpha if g in converted else 1) for g, v in enumerate(row)]
        u = [sum(x * y for x, y in zip(effective, s)) for s in shares]
        require(u[i] == max(u), "envy")


def equal_pair(row, goods, width):
    seen = {}
    for take in product((0, 1), repeat=len(goods)):
        chosen = {g for g, b in zip(goods, take) if b}
        value = sum((row[g] for g in chosen), Q(0))
        key = value // width
        if key in seen:
            old = seen[key]
            return old - chosen, chosen - old
        seen[key] = chosen
    raise ArithmeticError("no subset collision")


def two_agents(values, alpha):
    m = len(values[0])
    k = 1
    while 2**k <= 1 + k / alpha:
        k += 1
    shares = [[Q(0)] * m for _ in range(2)]
    row = values[0]
    if not any(row):
        shares[1] = [Q(1)] * m
        validate(values, alpha, shares, set())
        return 0
    reserve = max(range(m), key=row.__getitem__)
    width = alpha * row[reserve]
    free = set(range(m)) - {reserve}
    sides, totals = [set(), set()], [Q(0), Q(0)]
    while len(free) >= k:
        petals = equal_pair(row, sorted(free)[:k], width)
        require(bool(set.union(*petals)) and not set.intersection(*petals), "cancellation")
        for j, petal in zip(sorted((0, 1), key=totals.__getitem__),
                            sorted(petals, key=lambda p: -sum(row[g] for g in p))):
            free -= petal
            sides[j].update(petal)
            totals[j] += sum(row[g] for g in petal)
        require(abs(totals[0] - totals[1]) <= width, "orientation")
    for j in range(2):
        for g in sides[j]:
            shares[j][g] = Q(1)
        for g in free:
            shares[j][g] = Q(1, 2)
        shares[j][reserve] = (1 + (totals[1-j] - totals[j]) / width) / 2
    converted = free | {reserve}
    require(len(converted) <= k, "conversion count")

    def chooser(s):
        return sum(v * s[g] * (alpha if g in converted else 1)
                   for g, v in enumerate(values[1]))

    if chooser(shares[0]) > chooser(shares[1]):
        shares.reverse()
    validate(values, alpha, shares, converted)
    return len(converted)


def dependence(columns, active):
    """Produce a null direction on active columns by rational elimination."""
    basis = {}
    for j in active:
        col = list(columns[j])
        coeff = {j: Q(1)}
        for r in range(len(col)):
            x = col[r]
            if not x:
                continue
            if r not in basis:
                basis[r] = ([a / x for a in col], {u: a / x for u, a in coeff.items()})
                break
            vec, comb = basis[r]
            col = [a - x*b for a, b in zip(col, vec)]
            for u, a in comb.items():
                coeff[u] = coeff.get(u, Q(0)) - x*a
        else:
            return coeff
    return None


def balance(groups, n):
    """groups[t][j][i] is agent i's value for petal j in batch t."""
    b = len(groups)
    cols = []
    for t, group in enumerate(groups):
        for shift in range(n):
            cols.append([Q(s == t) for s in range(b)] +
                        [group[(j + shift) % n][i] for i in range(n) for j in range(n)])
    weights = [Q(1, n)] * (b*n)
    while True:
        dep = dependence(cols, [j for j, v in enumerate(weights) if v])
        if dep is None:
            break
        step = min(weights[j]/v for j, v in dep.items() if v > 0)
        for j, v in dep.items():
            weights[j] -= step*v
        require(all(v >= 0 for v in weights), "infeasible weights")
    for t in range(b):
        require(sum(weights[t*n:(t+1)*n]) == 1, "shift mass")
    for i in range(n):
        expected = sum(p[i] for group in groups for p in group) / n
        for j in range(n):
            actual = sum(w*c[b+i*n+j] for w, c in zip(weights, cols))
            require(actual == expected, "unbalanced shift")
    choices = [[s for s in range(n) if weights[t*n+s]] for t in range(b)]
    count = sum(len(s) > 1 for s in choices)
    require(sum(map(len, choices)) <= b+n*n and count <= n*n, "vertex support")
    return [s[0] for s in choices], count


def many_agents(n, alpha, b, seed):
    # Explicit normalized instances with one good per petal and one leftover.
    delta = alpha / (2*n**3)
    groups = [[[Q(1, 3) + delta * Q((seed*t + i*j + j*j + t*j + seed*i) % 7, 7)
                for i in range(n)] for j in range(n)] for t in range(b)]
    shifts, split = balance(groups, n)
    positions = [[sum((group[(j+s) % n][i] for group, s in zip(groups, shifts)), Q())
                  for j in range(n)] for i in range(n)]
    for row in positions:
        require(max(row)-min(row) <= 2*split*delta <= alpha/n, "dispersion")
    perm = max(permutations(range(n)), key=lambda p: sum(positions[i][p[i]] for i in range(n)))
    arcs = [[positions[i][perm[j]] - positions[i][perm[i]] for j in range(n)] for i in range(n)]
    subsidy = [Q(0)] * n
    for _ in range(n-1):
        subsidy = [max(w+s for w, s in zip(row, subsidy)) for row in arcs]
    for i, row in enumerate(arcs):
        require(0 <= subsidy[i] <= (n-1)*alpha/n, "price range")
        require(all(w + s <= subsidy[i] for w, s in zip(row, subsidy)), "price inequality")
    q = [Q(1) + Q(i, n) for i in range(n)]
    vals = [[q[g] if g == i else q[g]/2 for g in range(n)] +
            [p[i] for group in groups for p in group] + [Q(i+1, n)] for i in range(n)]
    shares = [[Q(0)] * len(vals[0]) for _ in range(n)]
    for g in range(n):
        cut = subsidy[g]/(alpha*q[g])
        for i in range(n):
            shares[i][g] = (1-cut)/n + (cut if i == g else 0)
    for i in range(n):
        shares[i][-1] = Q(1, n)
        for t, s in enumerate(shifts):
            shares[i][n + t*n + (perm[i]+s) % n] = Q(1)
    validate(vals, alpha, shares, set(range(n)) | {len(vals[0])-1})
    return split, max(subsidy) > 0


def lower(n, alpha):
    gamma = 1 - (1-alpha)/n
    m = 0
    while gamma**(m+1) > alpha:
        m += 1
    amounts = [gamma**j/n for j in range(m)]
    total = sum(amounts)
    for i, v in enumerate(amounts):
        optimistic = alpha*total + (1-alpha)*sum(amounts[i:])
        require(optimistic < n*v, "geometric obstruction")
    return m


def main():
    rates = [Q(1), Q(1, 2), Q(1, 3), Q(1, 5), Q(1, 16)]
    pairs = 0
    for rate in rates:
        for row in product(range(3), repeat=5):
            two_agents([list(map(Q, row)), [Q(k) for k in reversed(row)]], rate)
            pairs += 1
        for seed in range(20):
            two_agents([[Q((seed + g*g + i*g) % 19) for g in range(20)] for i in range(2)], rate)
            pairs += 1
    cases = [many_agents(n, rate, b, seed) for n, b in [(3, 1), (3, 14), (4, 2), (4, 7)]
             for rate in rates for seed in (1, 3)]
    require(any(s for s, _ in cases) and any(p for _, p in cases), "untested rounding or prices")
    tests = sum(lower(n, Q(1, 2**k)) for n in range(2, 10) for k in range(1, 11))
    for shares, converted in [([[Q(1, 2)], [Q(1, 2)]], set()), ([[Q(1)], [Q(0)]], {0}),
                              ([[Q(1)], [Q(1)]], {0})]:
        try:
            validate([[Q(1)], [Q(1)]], Q(1, 2), shares, converted)
        except ArithmeticError:
            continue
        raise ArithmeticError("invalid allocation passed")
    print("Two-agent allocations:", pairs)
    print("Cyclic shift and subsidy examples:", len(cases), "with positive subsidy:",
          sum(p for _, p in cases))
    print("Geometric first-whole-good tests:", tests)
    print("Rejected controls: 3")


if __name__ == "__main__":
    main()
