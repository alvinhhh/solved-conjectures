#!/usr/bin/env python3
"""Exhaustive checks of the order-polynomial criteria on at most five vertices.

Run with Python 3.9 or later. Graphs are labeled, with bit positions assigned
to edges in lexicographic order. Each cyclic order starts at vertex zero.
Reversals are retained. Rotating an order preserves the ascent count of
each permutation: the outgoing and incoming comparisons at a moved first
vertex change in opposite directions. This also holds after restriction.

The literal calculation uses permutations of the full vertex set. The
coordinate calculation uses directed flows and a matching recurrence.
All polynomial keys retain exact coefficients, including multiplicities.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from operator import mul


def check(condition, *context):
    if not condition:
        raise RuntimeError(context)


def components(vertices, adj):
    unseen = set(vertices)
    while unseen:
        part = {unseen.pop()}
        todo = list(part)
        while todo:
            new = adj[todo.pop()] & unseen
            unseen.difference_update(new)
            part.update(new)
            todo.extend(new)
        yield part


def obstructed(parts, adj):
    """Test complete crossing support and internal paths on both sides."""
    def joined(side, boundary):
        return any(len(c & boundary) >= 2 for c in components(side, adj))

    for part in parts:
        # Pin one vertex to X to visit each unordered partition once.
        first = min(part)
        for size in range(2, len(part) - 1):
            for rest in combinations(part - {first}, size - 1):
                x = {first, *rest}
                y = part - x
                p = {v for v in x if adj[v] & y}
                q = {v for v in y if adj[v] & x}
                if (len(p) >= 2 and len(q) >= 2 and all(q <= adj[v] for v in p)
                        and joined(x, p) and joined(y, q)):
                    return True
    return False


def chords(vertices, edges):
    """Greedily build a spanning forest and return the rejected edges."""
    block = {i: {i} for i in vertices}
    for u, v in edges:
        if v in block[u]:
            yield u, v
        else:
            merged = block[u] | block[v]
            for i in merged:
                block[i] = merged


def literal_terms(vertices, bit, positions):
    """For each order list the support and monomial of every permutation."""
    terms = [[] for _ in positions]
    for perm in permutations(vertices):
        seen = set()
        cycles = 0
        for v in vertices:
            if v not in seen:
                cycles += 1
                while v not in seen:
                    seen.add(v)
                    v = perm[v]
        fixed = sum(i == j for i, j in enumerate(perm))
        support = 0
        for i, j in enumerate(perm):
            if i != j:
                support |= bit[i, j]
        for row, pos in zip(terms, positions):
            exc = sum(pos[i] < pos[j] for i, j in enumerate(perm))
            row.append((support, (cycles, fixed, exc)))
    return terms


def cycle_catalog(vertices, bit, positions):
    """One traversal per undirected simple cycle in the complete graph."""
    for length in range(3, len(vertices) + 1):
        for path in permutations(vertices, length):
            if path[0] != min(path) or path[1] > path[-1]:
                continue
            arcs = tuple(zip(path, path[1:] + path[:1]))
            mask = sum(bit[e] for e in arcs)
            flow = {(u, v): 1 for u, v in arcs}
            flow.update({(v, u): -1 for u, v in arcs})
            values = tuple(sum(1 if pos[u] < pos[v] else -1 for u, v in arcs)
                           for pos in positions)
            yield mask, frozenset(path), flow, values


def dot(a, b):
    return sum(map(mul, a, b))


def matching_counter(adj):
    """Count by size, leaving one vertex free or matching it to a neighbor."""
    @lru_cache(None)
    def count(vertices):
        if not vertices:
            return (1,)
        v = min(vertices)
        rest = vertices - {v}
        result = list(count(rest))
        if len(vertices) % 2 == 0:
            result.append(0)
        for w in adj[v] & rest:
            for j, number in enumerate(count(rest - {w})):
                result[j + 1] += number
        return tuple(result)
    return count


def flow_table(vertices, edges, basis, matchings):
    """Build the nonzero entries of D from signed fundamental cycles."""
    rows = [tuple(sign * flow.get(e, 0) for sign, flow, _ in basis)
            for e in edges]
    for b in product((-1, 0, 1), repeat=len(basis)):
        successor = {}
        for (u, v), row in zip(edges, rows):
            weight = dot(row, b)
            if not weight:
                continue
            if weight < 0:
                u, v = v, u
            if abs(weight) != 1 or u in successor:
                break
            successor[u] = v
        else:
            if set(successor.values()) != set(successor):
                continue
            free = vertices.difference(successor)
            cycles = 0
            while successor:
                cycles += 1
                v = next(iter(successor))
                while v in successor:
                    v = successor.pop(v)
            for j, number in enumerate(matchings(free)):
                if number:
                    f = len(free) - 2 * j
                    yield b, cycles + j + f, f, number


def reconstruct(z, table, n):
    # Grouping by h for a fixed (u,f) gives the columns compared in (2).
    # The change from h to e in (3) is injective for each such column.
    hist = Counter()
    for b, u, f, number in table:
        e, remainder = divmod(dot(b, z) + n - f, 2)
        check(remainder == 0 and 0 <= e <= n - f, "excedance", z, b, u, f)
        hist[u, f, e] += number
    return tuple(sorted(hist.items()))


def coordinates(vertices, edges, non_tree, cycles, matchings, literal, graph):
    rows = []
    fundamental = {}
    columns = {}
    for support, flow, values in cycles:
        row = tuple(flow.get(e, 0) for e in non_tree)
        rows.append((row, len(support) - 2, values))
        if sum(map(abs, row)) == 1:
            i = next(i for i, a in enumerate(row) if a)
            fundamental[i] = (row[i], flow, len(support) - 2)
            columns[i] = tuple(row[i] * v for v in values)
    r = len(non_tree)
    check(len(fundamental) == r, "basis", graph)
    basis = [fundamental[i] for i in range(r)]
    observed = [tuple(columns[i][k] for i in range(r)) for k in range(len(literal))]
    # Fundamental inequalities already bound every coordinate by n-2.
    ranges = [range(-limit, limit + 1, 2) for _, _, limit in basis]
    feasible = {z for z in product(*ranges)
                if all(abs(dot(a, z)) <= limit for a, limit, _ in rows)}
    check(feasible == set(observed), "(1)", graph, feasible ^ set(observed))
    table = list(flow_table(vertices, edges, basis, matchings))
    predicted = {z: reconstruct(z, table, len(vertices)) for z in feasible}
    profiles = []
    for k, z in enumerate(observed):
        direct = tuple(values[k] for _, _, values in rows)
        check(direct == tuple(dot(a, z) for a, _, _ in rows), "cycle", graph, k)
        check(predicted[z] == literal[k], "(3)", graph, k, z)
        profiles.append(tuple(map(abs, direct)))
    return profiles, len(feasible)


def restrictions(vertices, bit, orders, indices):
    """Precompute the edge renumbering and restricted order indices for S."""
    for size in range(len(vertices)):
        for subset in combinations(vertices, size):
            bits = [bit[e] for e in combinations(subset, 2)]
            indices_on_subset = []
            for order in orders:
                seq = tuple(subset.index(v) for v in order if v in subset)
                start = seq.index(0) if seq else 0
                indices_on_subset.append(indices[size][seq[start:] + seq[:start]])
            yield size, bits, indices_on_subset


def separates(keys, profiles):
    """Check every equality class for a pair of distinct absolute profiles."""
    seen = {}
    return all(seen.setdefault(key, p) == p for key, p in zip(keys, profiles))


def verify(n, indices, archive):
    vertices = tuple(range(n))
    full = frozenset(vertices)
    pairs = list(combinations(vertices, 2))
    bit = {e: 1 << i for i, e in enumerate(pairs)}
    bit.update({(v, u): bit[u, v] for u, v in pairs})
    orders = [vertices[:1] + tail for tail in permutations(vertices[1:])]
    indices[n] = {order: i for i, order in enumerate(orders)}
    positions = [tuple(order.index(v) for v in vertices) for order in orders]
    terms = literal_terms(vertices, bit, positions)
    catalog = list(cycle_catalog(vertices, bit, positions))
    projections = list(restrictions(vertices, bit, orders, indices))
    totals = Counter()
    for mask in range(1 << len(pairs)):
        graph = n, mask
        edges = [e for e in pairs if mask & bit[e]]
        adj = [set() for _ in vertices]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        parts = list(components(vertices, adj))
        non_tree = list(chords(vertices, edges))
        r = len(edges) - n + len(parts)
        check(len(non_tree) == r, "rank", graph)
        cycles = [(s, flow, values) for required, s, flow, values in catalog
                  if required & mask == required]
        matchings = matching_counter(adj)
        literal = [tuple(sorted(Counter(key for need, key in row
                                        if need & mask == need).items()))
                   for row in terms]
        archive[graph] = literal
        profiles, points = coordinates(full, edges, non_tree, cycles,
                                       matchings, literal, graph)
        check(separates(profiles, literal), "similarity", graph)
        separate = separates(literal, profiles)
        if r <= 2:
            labels = [(len(s), matchings(full - s)) for s, _, _ in cycles
                      if len(s) >= 4]
            check(separate == (len(labels) == len(set(labels))), "rank <= 2", graph)
            totals["rank<=2"] += 1
            totals["rank=2"] += r == 2

        # Keep the same subset labels across all orders. The full set is
        # already available; each proper subset uses an earlier literal row.
        keys = [[h] for h in literal]
        for size, bits, restricted in projections:
            submask = sum(1 << i for i, b in enumerate(bits) if b & mask)
            sub = archive[size, submask]
            for key, k in zip(keys, restricted):
                key.append(sub[k])
        split = obstructed(parts, adj)
        check(separates(map(tuple, keys), profiles) == (not split), "split", graph)
        totals["graphs"] += 1
        totals["orders"] += len(orders)
        totals["points"] += points
        totals["colliding"] += not separate
        totals["obstructed"] += split
    return totals


def main():
    indices, archive = {}, {}
    total = Counter()
    names = "graphs orders points rank<=2 rank=2 colliding obstructed".split()
    print("n", *names)
    for n in range(6):
        counts = verify(n, indices, archive)
        print(n, *(counts[name] for name in names))
        total.update(counts)
    print("all", *(total[name] for name in names))
    print("All checks passed.")


if __name__ == "__main__":
    main()
