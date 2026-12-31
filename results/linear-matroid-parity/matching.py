"""Compute the full-support face bound in MATCHING.md by exact row reduction.

Python 3.10+, standard library. Each position in an edge list has its own label.
Singleton, empty and discarded matching systems are handled separately.
"""
from itertools import combinations
from math import gcd


def require(ok, message):
    if not ok:
        raise ValueError(message)


def bits(n):
    while n:
        i = n & -n
        yield i.bit_length() - 1
        n ^= i


def orbit_representatives(n):
    """Use adjacent transpositions to cover every labeled simple graph."""
    edges = list(combinations(range(n), 2))
    actions = []
    for i in range(n - 1):
        pi = list(range(n))
        pi[i], pi[i + 1] = pi[i + 1], pi[i]
        actions.append([1 << edges.index(tuple(sorted((pi[a], pi[b]))))
                        for a, b in edges])
    seen = set()
    for mask in range(1 << len(edges)):
        if mask in seen:
            continue
        seen.add(mask)
        todo = [mask]
        while todo:
            x = todo.pop()
            active = tuple(bits(x))
            for action in actions:
                y = sum(action[j] for j in active)
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        yield [edges[j] for j in bits(mask)]


def rank(rows, n):
    """Fraction-free Gaussian elimination over the rationals."""
    basis = {}
    for row in rows:
        v = [(row >> i) & 1 for i in range(n)]
        for i, a in enumerate(v):
            if not a:
                continue
            if i not in basis:
                basis[i] = v
                break
            w = basis[i]
            g = gcd(a, w[i])
            b, c = a // g, w[i] // g
            for j in range(i, n):
                v[j] = c * v[j] - b * w[j]
    return len(basis)


def system(n, edges, k):
    ends = [(1 << a) | (1 << b) for a, b in edges]
    require(all(0 <= a < b < n for a, b in edges), "bad edge")
    matchings = []
    for ids in combinations(range(len(edges)), k):
        used = 0
        for j in ids:
            if used & ends[j]:
                break
            used |= ends[j]
        else:
            matchings.append(sum(1 << j for j in ids))
    if not matchings:
        return None
    active = 0
    for m in matchings:
        active |= m
    # Delete cone vertices and renumber the remaining labels.
    keep = list(bits(active))
    ends = [ends[i] for i in keep]
    matchings = [sum(1 << i for i, j in enumerate(keep) if m & (1 << j))
                 for m in matchings]
    return ends, matchings


def full_faces(n, ends, matchings):
    """Intersect all degree and odd-set equality faces retaining every label."""
    all_m = (1 << len(matchings)) - 1
    all_e = (1 << len(ends)) - 1
    tight = {}
    for v in range(n):
        incident = sum(1 << i for i, e in enumerate(ends) if e & (1 << v))
        tight[incident, 1] = None
    for u in range(1 << n):
        t = u.bit_count()
        if t >= 3 and t % 2:
            inside = sum(1 << i for i, e in enumerate(ends) if e & u == e)
            tight[inside, t // 2] = None
    incidence = []
    for row, rhs in tight:
        mask = sum(1 << j for j, m in enumerate(matchings)
                   if (row & m).bit_count() == rhs)
        if mask:
            incidence.append((mask, row))
    seen = {all_m}
    todo = [all_m]
    while todo:
        f = todo.pop()
        # Differences of matching vectors span the direction space. Check
        # the complementary rank of the active equations independently.
        indices = list(bits(f))
        vertex_rank = rank((matchings[j] for j in indices), len(ends))
        eq_rank = rank([all_e] + [r for m, r in incidence if f & m == f],
                       len(ends))
        require(vertex_rank + eq_rank == len(ends) + 1, "rank mismatch")
        yield eq_rank - 1
        for mask, _ in incidence:
            g = f & mask
            if g in seen:
                continue
            seen.add(g)
            support = 0
            for j in bits(g):
                support |= matchings[j]
            if support == all_e:
                todo.append(g)


def check(n, edges, k):
    pair = system(n, edges, k)
    if pair is None:
        return 0, 0
    ends, matchings = pair
    bip = any(all((e & side).bit_count() == 1 for e in ends)
              for side in range(1 << (n - 1)))
    vals = list(full_faces(n, ends, matchings))
    upper = (2 if bip else 3) * (k - 1)
    require(max(vals) <= upper, (edges, k, vals, bip))
    return len(vals), max(vals)


def main():
    graphs = cases = good = faces = 0
    for n in range(4, 7):
        family = list(orbit_representatives(n))
        require(len(family) == {4: 11, 5: 34, 6: 156}[n], "graph count")
        graphs += len(family)
        for edges in family:
            for k in range(2, n // 2 + 1):
                count, _ = check(n, edges, k)
                cases += 1
                good += int(count > 0)
                faces += count
    print("Simple graphs of orders 4 through 6 up to isomorphism", graphs)
    print("Graph and threshold pairs", cases)
    print("Pairs with a matching of the requested size", good)
    print("Full-support faces after cone removal", faces)
    for k in (2, 3, 4):
        edges = list(combinations(range(2 * k), 2))
        for label, host, factor in (("complete", edges, 3),
                                    ("balanced", [(a, b) for a, b in edges
                                                  if a < k <= b], 2)):
            f, v = check(2 * k, host, k)
            require(v == factor * (k - 1), "sharp examples")
            print(f"k={k} {label}: {f} faces, bound {v}")
            for extra in ([host[0]], host[::2]):
                nf, nv = check(2 * k, host + extra, k)
                require((f, v) == (nf, nv), "parallel extension")
    print("Parallel extensions checked", 12)


if __name__ == "__main__":
    main()
