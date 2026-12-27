"""Count separating two-connected graphs through seven vertices.

Graphs are represented by tuples of neighbor sets. Polynomials with
nonnegative coefficients bounded by n! are evaluated at an integer base
larger than n!, with one digit per exponent triple. No hashing of
polynomial coefficients or approximate arithmetic is used.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import factorial


def check(ok, *context):
    if not ok:
        raise RuntimeError(context)


def canonical(graph):
    """Sort by isomorphism invariants and try all ties."""
    cells = defaultdict(list)
    for v, adj in enumerate(graph):
        cells[len(adj), tuple(sorted(len(graph[u]) for u in adj))].append(v)
    cells = [tuple(permutations(cells[key])) for key in sorted(cells)]
    n = len(graph)
    best = None
    for parts in product(*cells):
        order = sum(parts, ())
        code = 0
        for j, v in enumerate(order):
            for u in order[:j]:
                code = 2 * code + (v in graph[u])
        if best is None or code < best:
            best = code
    return best


def connected_next(reps):
    """Every connected graph with >=2 vertices has a noncut vertex."""
    bigger = {}
    for graph in reps:
        n = len(graph)
        for code in range(1, 1 << n):
            adj = frozenset(v for v in range(n) if code >> v & 1)
            new = tuple(s | {n} if i in adj else s for i, s in enumerate(graph))
            graph1 = new + (adj,)
            bigger.setdefault(canonical(graph1), graph1)
    return tuple(bigger.values())


def two_connected(g):
    for v in range(len(g)):
        rest = set(range(len(g))) - {v}
        todo = [rest.pop()]
        while todo:
            part = g[todo.pop()] & rest
            todo.extend(part)
            rest -= part
        if rest:
            return False
    return True


def long_cycles(g):
    """One traversal per simple cycle of length at least four."""
    def extend(path):
        last = path[-1]
        for j in g[last]:
            if j == path[0] and len(path) >= 4 and path[1] < last:
                yield path
            elif j > path[0] and j not in path:
                yield from extend(path + (j,))
    for v in range(len(g)):
        yield from extend((v,))


def complement_terms(g, cycle):
    rest = tuple(sorted(set(range(len(g))) - set(cycle)))
    check(len(rest) <= 3)
    for images in permutations(rest):
        if any(i != j and j not in g[i] for i, j in zip(rest, images)):
            continue
        p = dict(zip(rest, images))
        fixed = sum(i == j for i, j in p.items())
        asc = sum(i < j for i, j in p.items())
        # At most one nontrivial cycle fits on at most three vertices.
        yield (fixed + int(fixed < len(rest)), fixed, asc)


def separates(g):
    n = len(g)
    bits = factorial(n).bit_length()
    def monomial(u, f, a):
        return 1 << (bits * ((u * (n+1) + f) * (n+1) + a))
    data = []
    for c in long_cycles(g):
        m = len(c)
        weight = sum(monomial(u+1, f, a) for u,f,a in complement_terms(g, c))
        terms = [weight * ((1 << (bits*k)) + (1 << (bits*(m-k))))
                 for k in range(m//2 + 1)]
        data.append((tuple(zip(c, c[1:] + c[:1])), m, terms))
    seen = {}
    for suffix in permutations(range(1, n)):
        # The tuple contains the rank of each vertex. Fix rotation and reversal.
        if suffix[0] > suffix[1]:
            continue
        rank = (0,) + suffix
        polynomial = 0
        profile = []
        for edges, m, terms in data:
            asc = sum(rank[i] < rank[j] for i,j in edges)
            k = min(asc, m-asc)
            profile.append(k)
            polynomial += terms[k]
        if seen.setdefault(polynomial, profile) != profile:
            return False
    return True


def main():
    connected_counts = [0,1,1,2,6,21,112,853]
    blocks = [0,0,0,1,3,10,56,468]
    reps = [(frozenset(),)]
    for n in range(2, 8):
        reps = connected_next(reps)
        check(len(reps) == connected_counts[n], "connected", n, len(reps))
        if n < 3:
            continue
        candidates = [g for g in reps if two_connected(g)]
        check(len(candidates) == blocks[n], "two-connected", n, len(candidates))
        yes = [g for g in candidates if separates(g)]
        hist = Counter(sum(map(len, g))//2 for g in yes)
        print("vertices, connected, two-connected, separating, by edges:",
              n, len(reps), len(candidates), len(yes), sorted(hist.items()))
        if 4 <= n <= 6:
            check(hist == {n: 1, n+1: 1}, n, hist)


if __name__ == "__main__":
    main()
