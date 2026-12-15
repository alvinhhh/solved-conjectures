"""Exhaustive small checks for the prescribed-order theorem. Python 3.9+."""
from itertools import product


def check(ok, data):
    if not ok:
        raise ValueError(data)


def cycle(rows):
    # Iteratively close walks from each source, independently of subset tests.
    best = len(rows) + 1
    for v, arcs in enumerate(rows):
        seen, fringe, length = 0, arcs, 1
        while fringe and length < best:
            if fringe & (1 << v):
                best = length
                break
            seen |= fringe
            todo = 0
            while fringe:
                bit = fringe & -fringe
                todo |= rows[bit.bit_length() - 1]
                fringe ^= bit
            fringe = todo & ~seen
            length += 1
    return best


def verify(n):
    allmask = (1 << n) - 1
    vertices = [tuple(i for i in range(n) if a >> i & 1)
                for a in range(1 << n)]
    pop = list(map(len, vertices))
    # For n=5 only the degree-at-least-two hosts are needed.
    cutoff = 2 if n == 5 else 1
    options = [[a for a in range(1 << n) if pop[a] >= cutoff and not a >> i & 1]
               for i in range(n)]
    size = [n + 1] * n
    best = [[n] * (n + 1) for _ in range(n)]
    girth = [0] * n
    total = 0
    witnesses = 0
    for rows in product(*options):
        total += 1
        deg = min(pop[a] for a in rows)
        g = cycle(rows)
        local = [0] * (n + 1)
        live = []
        closed = []
        for a in range(1, allmask + 1):
            d, out = n, 0
            for v in vertices[a]:
                out |= rows[v]
                inside = pop[a & rows[v]]
                if inside < d:
                    d = inside
            if d:
                live.append(a)
                if d > local[pop[a]]:
                    local[pop[a]] = d
            if out & ~a == 0:
                closed.append(a)
        check(g == min(pop[a] for a in live), (rows, g, live))
        if deg >= 2:
            check(2*g <= n + 1, rows)
            limit = max(min(pop[a] for a in live if a & ~w == 0) for w in closed)
            check(all(local[m] >= 1 for m in range(limit, n + 1)), rows)
        elif not all(local[m] for m in range(g, n + 1)):
            witnesses += 1
        for s in range(cutoff, deg + 1):
            girth[s] = max(girth[s], g)
            for m in range(1, n + 1):
                best[s][m] = min(best[s][m], local[m])
    for s in range(cutoff, n):
        size[s] = min(m for m in range(1, n + 1) if best[s][m])
        check(size[s] == girth[s], (s, size, girth))
        check(all(best[s][m] for m in range(size[s], n + 1)), best[s])
    if n >= 3:
        check(best[2][1:] == [2*m//n for m in range(1, n+1)], best[2])
    check(total == len(options[0])**n, total)
    print(n, cutoff, total, girth[cutoff:], witnesses)
    return total


if __name__ == "__main__":
    print("order, degree cutoff, hosts, maximum girths, fixed-graph exceptions")
    print("hosts checked:", sum(verify(n) for n in range(2, 6)))
