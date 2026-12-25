"""Test the layer formula against the original staircase problem, in integers."""
from itertools import accumulate, product
from random import Random


def require(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


def antidiagonals(k, m, u):
    n = k * m
    return tuple(min(u[i] + u[s-i] for i in range(max(0, s-n+1), min(n, s+1)))
                 for s in range(m-1, 2*n-1, m))


def data(k, m, u):
    h = (m-1)//2
    def layer(r):
        return u[r::m]
    return layer(0), layer(m-1), layer(h), layer(m-1-h), antidiagonals(k, m, u)


def boxes(z, h, r):
    a, b, c, d, v = z
    k = len(a)
    l = tuple(max(a[i], c[i]-h+r) for i in range(k))
    g = tuple(max(d[i], b[i]-r) for i in range(k))
    u = tuple(min(c[i], a[i]+r) for i in range(k))
    w = tuple(min(b[i], d[i]+h-r) for i in range(k))
    return l, g, u, w, v


def matching(l, g, u, w, v):
    """Partial matching by the subset of columns that have already been used."""
    k = len(l)
    dp = {0: 0}
    for i in range(k):
        updated = dict(dp)
        for mask, weight in dp.items():
            for j in range(k):
                if not mask & (1 << j):
                    next_mask = mask | (1 << j)
                    candidate = weight + v[i+j] - l[i] - g[j]
                    updated[next_mask] = max(candidate, updated.get(next_mask, 0))
        dp = updated
    return sum(l) + sum(g) + max(dp.values())


def primal(l, g, u, w, v):
    """Enumerate X. Each fixed X determines the cheapest Y independently."""
    k = len(l)
    best = None
    winners = []
    for x in product(*(range(lo, hi+1) for lo, hi in zip(l, u))):
        y = tuple(max(g[j], max(v[i+j]-x[i] for i in range(k))) for j in range(k))
        if any(y[j] > w[j] for j in range(k)):
            continue
        cost = sum(x)+sum(y)
        if best is None or cost < best:
            best, winners = cost, []
        if cost == best:
            winners.append((x, y))
    require(winners, "empty layer", l, g, u, w)
    a = tuple(min(x[i] for x, _ in winners) for i in range(k))
    b = tuple(max(y[i] for _, y in winners) for i in range(k))
    require((a, b) in winners, "no least optimum")
    return best, a, b


def rebuild(m, z):
    a, b, c, d, v = z
    h, k = (m-1)//2, len(a)
    rows = [None]*m
    cost = 0
    for r in range(h+1):
        box = boxes(z, h, r)
        l, g, u, w, _ = box
        for i, j in product(range(k), repeat=2):
            require(min(u[i]+g[j], l[i]+w[j]) >= v[i+j], "clipping fails")
        y, xr, yr = primal(*box)
        require(y == matching(*box), "duality", z, h, r)
        if r == m-1-r:
            require(xr == yr, "odd center")
        rows[r], rows[m-1-r] = xr, yr
        cost += y if r == m-1-r else 2*y
    solution = tuple(row[i] for i in range(k) for row in rows)
    require(solution[0] == 0 and all(y-x in (0, 1) for x, y in zip(solution, solution[1:])),
            "layers do not form a path", solution)
    result = data(k, m, solution)
    require(result[:4] == z[:4], "changed endpoints")
    require(all(x >= y for x, y in zip(result[-1], v)), "diagonal failure")
    require(cost == 2*sum(solution), "center weight")
    # Duplicate a cheapest mirrored pair and preserve the old lower bounds.
    i = min(range(h+1), key=lambda j: sum(rows[j])+sum(rows[m-1-j]))
    copies = rows[:]
    copies.insert(m-i, rows[m-1-i])
    copies.insert(i, rows[i])
    longer = tuple(row[j] for j in range(k) for row in copies)
    require(all(y-x in (0, 1) for x, y in zip(longer, longer[1:])), "duplication")
    require(all(x >= y for x, y in zip(antidiagonals(k, m+2, longer), v)), "mirroring")
    require(m*2*sum(longer) <= (m+2)*cost, "average increased")
    return cost


def exact_small(k, m):
    opt = {}
    for increments in product((0, 1), repeat=k*m-1):
        u = tuple(accumulate(increments, initial=0))
        z = data(k, m, u)
        opt[z] = min(opt.get(z, 2*sum(u)), 2*sum(u))
    # A layer optimizer is allowed to increase v, so compute the lower envelope.
    by_end = {}
    for z, cost in opt.items():
        by_end.setdefault(z[:4], []).append((z[-1], cost))
    for z in opt:
        brute = min(cost for w, cost in by_end[z[:4]]
                    if all(i >= j for i, j in zip(w, z[-1])))
        require(rebuild(m, z) == brute, k, m, z, brute)
    return len(opt), 2**(k*m-1)


def tail_cost(m, z):
    h = (m-1)//2
    return sum(matching(*boxes(z, h, r)) * (1 if r == m-1-r else 2) for r in range(h+1))


def main():
    entries = stairs = 0
    for k in range(1, 7):
        for m in range(1, min(12//k, 8)+1):
            n, s = exact_small(k, m)
            entries += n
            stairs += s
    print(f"Layer optima matched for {entries} endpoint profiles from {stairs} staircases.")
    rng = Random(7812)
    for _ in range(120):
        k = rng.randrange(2, 6)
        m = rng.randrange(5, 13)
        u = tuple(accumulate((rng.randrange(2) for _ in range(k*m-1)), initial=0))
        z = data(k, m, u)
        z = z[:4] + (tuple(rng.randint(0, y) for y in z[-1]),)
        require(rebuild(m, z) <= 2*sum(u), "weaker bounds")
        # For a single endpoint vector its own coordinate maximum suffices.
        j = 2*k*max(map(max, z))
        m0 = 4*j + (1 if m % 2 else 2)
        v = z[-1]
        c = matching(z[0], z[3], z[2], z[1], v)
        base = tail_cost(m0, z)
        require(base >= m0*c and tail_cost(m0+6, z) == base + 6*c, "tail", m0, z)
    print("120 additional integer comparisons passed with relaxed bounds and affine tails.")


if __name__ == "__main__":
    main()
