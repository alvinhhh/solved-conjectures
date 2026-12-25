#!/usr/bin/env python3
"""Direct integer ranks and matching tests for the spread examples."""
from itertools import accumulate, product
from math import gcd


def check(condition, *detail):
    if not condition:
        raise ValueError(detail)


def graph(u):
    n = len(u)
    costs = []
    edges = []
    for s in range(2*n-1):
        pairs = [(i, s-i) for i in range(n) if 0 <= s-i < n]
        best = min(u[i]+u[j] for i, j in pairs)
        costs.append(best)
        edges.append([(i, j) for i, j in pairs if u[i]+u[j] == best])
    return costs, edges


def relation(n, positive, negative):
    row = [0]*n
    for i in positive:
        row[i] += 1
    for i in negative:
        row[i] -= 1
    return row


def ties(n, edges):
    return [relation(n, pair, level[0]) for level in edges
            for pair in level[1:] if pair[0] <= pair[1]]


def nullity(n, rows):
    # Fraction-free elimination, discarding the common divisor at each pivot.
    basis = {}
    for values in rows:
        row = values[:]
        for col in range(n):
            if row[col] == 0:
                continue
            if col not in basis:
                basis[col] = row
                break
            other = basis[col]
            row = [other[col]*a - row[col]*b for a, b in zip(row, other)]
            d = gcd(*row)
            if d > 1:
                row = [x//d for x in row]
    return n-len(basis)


def matching(adj, a, b):
    # Force a -> b by removing its row and column, then augment in the rest.
    owner = {b: a}

    def extend(i, seen):
        for j in adj[i]:
            if j in seen:
                continue
            seen.add(j)
            if j not in owner or extend(owner[j], seen):
                owner[j] = i
                return True
        return False

    for i in range(len(adj)):
        if i != a and not extend(i, {b}):
            return False
    check(len(owner) == len(adj) and len(set(owner.values())) == len(adj), a, b)
    check(owner[b] == a and all(j in adj[i] for j, i in owner.items()), a, b)
    return True


def full(n, edges):
    adj = [[] for _ in range(n)]
    for level in edges:
        for i, j in level:
            adj[i].append(j)
    return all(matching(adj, i, j) for i in range(n) for j in adj[i])


def components(vertices, groups):
    sets = [{i} for i in vertices]
    for group in groups:
        touched = [s for s in sets if not s.isdisjoint(group)]
        if touched:
            sets = [s for s in sets if s.isdisjoint(group)] + [set.union(*touched)]
    return sets


def prediction(u):
    n = len(u)
    costs, edges = graph(u)
    flats = [(a, b) for s, level in enumerate(edges) if s and costs[s] == costs[s-1]
             for a, b in level if a*b]
    equations = ties(n, edges) + [relation(n, [a], [a-1]) for a, _ in flats]
    theta = components(range(1, n), [{i for i, _ in level if i} for level in edges])
    active = {a for level in edges for a, b in level if a*b}
    free = sum(s.isdisjoint(active) for s in theta)
    parts = components(range(2*n), [{i, j+n} for level in edges for i, j in level])
    good = full(n, edges) and all(0 in s or any(a in s for a, _ in flats) for s in parts)
    return nullity(n, equations), len(theta)-free, free, good


def spread(u, m):
    return [u[(i+m-1)//m] for i in range((len(u)-1)*m+1)]


def example():
    u = [0, 2, 2, 4, 5, 6, 7, 7, 8, 9, 10]
    v, edges = graph(u)
    check(v == [s+int(s in (1, 3, 5, 6, 13)) for s in range(21)], v)
    sigma = (0, 2, 1, 10, 9, 8, 7, 6, 5, 4, 3)
    check(sorted(sigma) == list(range(11)), sigma)
    check(all((i, j) in edges[i+j] for i, j in enumerate(sigma)), sigma)
    extra = [int(i in (0, 2)) for i in range(11)]
    check(all(sum(a*b for a, b in zip(row, extra)) == 0 for row in ties(11, edges)), extra)
    check(nullity(11, [[1]*11, list(range(11)), u, extra]) == 7, extra)
    check(prediction(u) == (2, 1, 0, True), prediction(u))
    for m in range(1, 5):
        z = spread(u, m)
        _, levels = graph(z)
        d = nullity(len(z), ties(len(z), levels))
        check(d == (4 if m == 1 else 3) and full(len(z), levels), m, d)
        print(f"m={m}, sites={len(z)}, tight edges={sum(map(len, levels))}, "
              f"dim Z={d}, total support")


def small():
    count = free = unsupported = 0
    for k in range(3, 6):
        for steps in product(range(3), repeat=k-1):
            if min(steps) or not max(steps):
                continue
            u = list(accumulate(steps, initial=0))
            dim, active, inactive, supported = prediction(u)
            for m in (2, 3):
                z = spread(u, m)
                _, edges = graph(z)
                d = nullity(len(z), ties(len(z), edges))
                check(d == dim+active+(m-1)*inactive, steps, m, d)
                check(full(len(z), edges) == supported, steps, m, supported)
                count += 1
                free += int(inactive > 0)
                unsupported += int(not supported)
    print(f"{count} dimension and support tests, including {free} with inactive blocks "
          f"and {unsupported} without total support.")


if __name__ == "__main__":
    example()
    small()
