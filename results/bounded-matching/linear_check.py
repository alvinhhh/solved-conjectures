"""Exact checks for LINEAR.md. Python 3.10+, standard library only.

Finite examples omit the singleton finish and cap replacement. They test the
uncensored transition laws and are not all-degree bounds for the capped model.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod


def require(test):
    if not test:
        raise ArithmeticError("internal cross-check failed")


def split(n, count):
    q, r = divmod(n, count)
    return (q + 1,) * r + (q,) * (count - r)


@cache
def loss(w, s):
    """Number of missed arrivals in a shrinking row, in expectation."""
    if s == 0:
        return F(w)
    p = F(s - 1, w)
    ans = (1 - p) * loss(w - 1, s - 1)
    return ans if not p else ans + p * loss(w - 1, s - 2)


def closed_loss(w, s):
    return w + sum(F((-1)**j * (w + 1 - j) * comb(s, j),
                     factorial(j) * comb(w, j)) for j in range(1, s + 1))


def kernel(widths):
    """Count placements of free labels and choices of one retirement per row.

    Coefficients index pre-layer free count and total free depletion.
    For s>0 free spots, service uses one before the uniform retirement.
    """
    table = {(0, 0): 1}
    for w in widths:
        options = [(0, 0, w)]
        for s in range(1, w + 1):
            options.append((s, 1, comb(w, s) * (w + 1 - s)))
            if s > 1:
                options.append((s, 2, comb(w, s) * (s - 1)))
        new = defaultdict(int)
        for (j, r), c in table.items():
            for s, z, a in options:
                new[j + s, r + z] += c * a
        table = new
    law = [dict() for _ in range(sum(widths) + 1)]
    for (j, r), c in table.items():
        law[j][j - r] = F(c, prod(widths) * comb(sum(widths), j))
    require(all(sum(row.values()) == 1 for row in law))
    return law


def literal(widths, j, last):
    """Enumerate free positions and uniform retirements directly."""
    rows, start = [], 0
    for w in widths:
        rows.append(tuple(range(start, start + w)))
        start += w
    counts, misses = defaultdict(int), 0
    for initial in combinations(range(start), j):
        available = set(initial)
        for row in rows:
            free = [i for i in row if i in available]
            if free:
                available.remove(free[last])
            else:
                misses += 1
        for retired in product(*rows):
            counts[len(available.difference(retired))] += 1
    return ({i: F(v, sum(counts.values())) for i, v in counts.items()},
            F(misses, comb(start, j)))


def empty_rows(widths, j):
    return F(sum(comb(sum(widths) - w, j) for w in widths), comb(sum(widths), j))


def regroup_only(d, k, m):
    """Special case b=1, no singleton finish or degree enforcement."""
    n = a = k * d
    law, missed, layers = {a: F(1)}, F(0), 0
    while a > m * d:
        widths = split(a, (a + d - 1) // d)
        require(1 <= min(widths) <= max(widths) <= d)
        step = kernel(widths)
        nxt = defaultdict(F)
        for s, p in law.items():
            missed += p * empty_rows(widths, s)
            for b, q in step[s].items():
                nxt[b] += p * q
        a -= len(widths)
        layers += 1
        law = nxt
        require(sum(law.values()) == 1 and min(law) >= 0 and max(law) <= a)
    tail = split(a, m)
    require(0 <= min(tail) <= max(tail) <= d)
    for s, p in law.items():
        for w in tail:
            conditional = sum(comb(w, j) * comb(a - w, s - j) * loss(w, j)
                              for j in range(min(w, s) + 1)) / comb(a, s)
            missed += p * conditional
    return layers + max(tail), d * (missed / n - F(d - 1, d)**d)


@cache
def reuse_row(d, h, j):
    """Count pairs (set of h omissions, distinct retiree) after service.

    Each returned triple carries the omitted free count, the retired free
    count and the exact number of pairs with these counts.
    """
    require(0 <= h < d and 0 <= j <= d)
    free = max(j - 1, 0)
    counts = []
    for w in range(max(h + free - d, 0), min(free, h) + 1):
        ways = comb(free, w) * comb(d - free, h - w)
        live = free - w
        if live:
            counts.append((w, 1, ways * live))
        if live < d - h:
            counts.append((w, 0, ways * (d - h - live)))
    require(sum(c for _, _, c in counts) == comb(d, h) * (d - h))
    return tuple(counts)


def compare_rows():
    """Compare the count law to literal retire-first permutations."""
    n = 0
    for d in range(2, 7):
        for h in range(d):
            a = d + h + 1
            for j in range(d + 1):
                den = comb(d, h) * (d - h)
                law = {(w, r): F(c, den) for w, r, c in reuse_row(d, h, j)}
                for choice in (0, -1):
                    free = set(range(j))
                    if free:
                        free.remove(sorted(free)[choice])
                    actual = defaultdict(int)
                    for order in permutations(range(d)):
                        retired = int(order[0] in free)
                        omitted = len(free.intersection(order[1:h + 1]))
                        actual[omitted, retired] += 1
                    require(law == {t: F(v, factorial(d)) for t, v in actual.items()})
                    n += 1
                if not j:
                    continue
                # Include arbitrary free counts outside the row.
                for k in range(j, j + a - d + 1):
                    x, delta = F(k, a), F(1, d) - F(1, a)
                    diff, r = F(j, d) - x, F(a*h, d*(a - 1))
                    ex, eb = F(0), F(0)
                    for (w, retired), mass in law.items():
                        new_k = k - 1 - retired
                        new_j = new_k - w
                        require(0 <= new_j <= d and 0 <= new_k <= a - 1)
                        ex += mass * F(new_k, a - 1)
                        eb += mass * (F(new_j, d) - F(new_k, a - 1))
                    require(ex == x - F(1, a) - (diff - delta) / (a - 1))
                    require(eb == -r * (diff - delta))
    return n


def reuse_only(d, n):
    """Single group, all labels free, arbitrary-width triangular finish."""
    require(d <= n <= 2*d)
    weights, den = {(n, d): 1}, 1
    for a in range(n, d, -1):
        h = a - 1 - d
        step = defaultdict(int)
        for (k, j), wt in weights.items():
            require(k >= 2*(a - d) and j >= a - d)
            for w, retired, ways in reuse_row(d, h, j):
                z = k - 1 - retired
                step[z, z - w] += wt * ways
        den *= comb(d, h) * (d - h)
        require(sum(step.values()) == den)
        weights = step
    require(all(k == j and 0 <= k <= d for k, j in weights))
    missed = sum(wt * loss(d, k) for (k, _), wt in weights.items()) / den
    return d * (missed / n - F(d - 1, d)**d)


def lo(t):
    require(0 <= t <= 1)
    return sum(F(t**j, factorial(j)) for j in range(19))


def hi(t):
    return lo(t) + F(t**19, factorial(19)) / (1 - F(t, 20))


def constants():
    b = F(9, 5)
    gamma = (6 - 2*hi(1) - 1/b) / (2*hi(1)*b)
    require(gamma > F("0.0008053"))
    p, z = F(449, 1000), F(88226, 100000)
    for width, start, rho in [(b, F(1), F(5, 8)), (1/z, p, F(7, 10))]:
        require(1 <= width < 2 and 2*(1-1/width) < start <= 1)
        require(width < lo(start + rho - 1))
        require(rho * hi(start) < width)
    g = (p - 2*z*(hi(p) - 1 - p) - (1 - z)**2)/(2*hi(1))
    require(g > F("0.04182319"))
    corr = z*(4/hi(1 - p) - 2*(1 + p))/(2*lo(1))
    require(corr < 0)
    for m, size, gap in [(64, 126, "0.04032"), (10**6, 2*10**6, "0.04182310")]:
        require(m * hi(1 - p)/z < size)
        require(g + corr/m > F(gap))
    print("All rational bounds on exponents, cutoffs, sizes and gap coefficients passed")


def run():
    checks = 0
    for w in range(41):
        for s in range(w + 1):
            require(loss(w, s) == closed_loss(w, s))
            checks += 1
    tested = 0
    for widths in [(1,), (2, 1), (3, 2), (2, 2, 2), (3, 3, 2), (1, 1, 1, 1)]:
        for j, row in enumerate(kernel(widths)):
            for last in (0, -1):
                dist, missed = literal(widths, j, last)
                require(dist == row and missed == empty_rows(widths, j))
                tested += 1
    print(f"{checks} triangular identities, {tested} regroup and {compare_rows()} reuse comparisons passed")
    constants()
    print("Finite examples before singleton finish and cap replacement")
    print("Construction | d | N | d times gap (rounded for display)")
    for d in (12, 13, 18, 23, 24):
        degree, gamma = regroup_only(d, 4, 2)
        require(degree <= 2*d)
        # Negative examples rule out extrapolating a positive sign to all d.
        require(gamma < 0 if d in (13, 18, 23) else gamma > 0)
        print("Regroup", d, 4*d, f"{float(gamma):.10f}")
    for d, n, center in [(40, 72, "0.00136750"), (60, 108, "0.00117579"),
                         (40, 80, "0.00637640"), (60, 120, "0.00619035")]:
        gamma = reuse_only(d, n)
        require(abs(gamma - F(center)) <= F(1, 2*10**8))
        print("Reuse", d, n, f"{float(gamma):.10f}")


if __name__ == "__main__":
    run()
