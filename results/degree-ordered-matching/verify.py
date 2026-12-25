#!/usr/bin/env python3
"""Exact finite checks for a two-degree arrival construction (Python 3.9+).

Run: python3 -IB verify.py
Uses sparse edge sets and exact rational arithmetic. Exhausts all simple graphs
on 1..4 vertices, and all symmetric Boolean matrices including diagonal entries
on 1..3 vertices, at D=n+1; also checks D=n+2 for n<=2. These are finite checks, not a general proof or an
implementation of a competitive online matching algorithm.
"""
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import product

GRID = 16


def require(condition, message):
    """Checks remain active when Python runs with -O."""
    if not condition:
        raise ValueError(message)


def validate_graph(g, d):
    n = len(g)
    require(n > 0 and type(d) is int and d > n, "require 1 <= n < D")
    require(all(len(row) == n for row in g), "matrix must be square")
    require(all(type(x) is bool for row in g for x in row), "Boolean entries required")
    require(all(g[i][j] == g[j][i] for i in range(n) for j in range(n)),
            "symmetric adjacency required")


@dataclass
class Board:
    g: tuple
    d: int
    sites: tuple
    edges: frozenset
    order: tuple


def phase(site, n):
    return 0 if site[0] == 'e' else site[1] + 1 if site[0] == 'r' else n + 1


def build(g, d):
    validate_graph(g, d)
    n = len(g)
    early = [('e', k) for k in range(d - n)]
    real = [('r', i, a, b) for i in range(n) for a in range(d) for b in range(d)]
    late = [('l', i, j, a) for i in range(n) for j in range(n) for a in range(d)]
    sites = tuple(early + real + late)
    number = {site: k for k, site in enumerate(sites)}
    edges = set()

    def add(left, right):
        edges.add((number[left], number[right]))

    for e in early:
        for r in real:
            add(e, r)
            add(r, e)
    for i, j, a, b in product(range(n), range(n), range(d), range(d)):
        if g[i][j]:
            add(('r', i, a, b), ('r', j, a, b))
    for i, j in product(range(n), repeat=2):
        for a, b in product(range(d), repeat=2):
            if g[i][j]:
                add(('l', i, j, a), ('l', i, j, b))
            else:
                add(('l', i, j, a), ('r', i, a, b))
                add(('r', i, a, b), ('l', i, j, a))
    order = tuple(sorted(product(range(2), range(len(sites))),
                         key=lambda v: (phase(sites[v[1]], n), v[1], v[0])))
    return Board(g, d, sites, frozenset(edges), order)


def reference_edge(g, x, y):
    """Direct incidence predicate, separate from the edge-list constructor."""
    if x[0] == 'r' and y[0] == 'r':
        return x[2:] == y[2:] and g[x[1]][y[1]]
    if x[0] != 'r' and y[0] == 'r':
        return (x[0] == 'e' or
                (x[1] == y[1] and x[3] == y[2] and not g[x[1]][x[2]]))
    if x[0] == 'r' and y[0] != 'r':
        return reference_edge(g, y, x)
    return (x[0] == y[0] == 'l' and x[1:3] == y[1:3]
            and g[x[1]][x[2]])


def check_board(board):
    n, d, sites = len(board.g), board.d, board.sites
    size = len(sites)
    require(len(board.order) == 2 * size and
            set(board.order) == set(product(range(2), range(size))), "invalid order")
    degrees = [[0] * size for _ in range(2)]
    for left, right in board.edges:
        require(0 <= left < size and 0 <= right < size, "invalid endpoint")
        degrees[0][left] += 1
        degrees[1][right] += 1
    for left, right in product(range(size), repeat=2):
        require(((left, right) in board.edges) ==
                reference_edge(board.g, sites[left], sites[right]), "incidence mismatch")
    expected = [n * d * d if s[0] == 'e' else d for s in sites]
    require(degrees == [expected, expected], "degree profile mismatch")
    profile = [degrees[side][v] for side, v in board.order]
    phases = [phase(sites[v], n) for _, v in board.order]
    require(profile == sorted(profile, reverse=True), "degrees not decreasing")
    require(phases == sorted(phases), "phases not increasing")


def check_units(board, weights):
    loads = [[0] * len(board.sites) for _ in range(2)]
    for (left, right), value in weights.items():
        require(type(value) is int and value >= 0, "invalid grid weight")
        require((left, right) in board.edges or value == 0, "unsupported weight")
        require(0 <= left < len(board.sites) and 0 <= right < len(board.sites),
                "weight endpoint out of range")
        loads[0][left] += value
        loads[1][right] += value
    require(all(load <= GRID for row in loads for load in row), "capacity exceeded")


def causal_match(board):
    """On each revealed edge, spend half the smaller free capacity, rounded down.

    Earlier neighbours use increasing site indices on the left and decreasing
    indices on the right. This deliberate orientation preference is causal.
    """
    size = len(board.sites)
    neighbours = [[[] for _ in range(size)] for _ in range(2)]
    for left, right in sorted(board.edges):
        neighbours[0][left].append(right)
        neighbours[1][right].append(left)
    free = [[GRID] * size for _ in range(2)]
    seen = set()
    weights = {}
    for side, v in board.order:
        earlier = neighbours[side][v] if side == 0 else reversed(neighbours[side][v])
        for u in earlier:
            if (1 - side, u) not in seen:
                continue
            amount = min(free[side][v], free[1 - side][u]) // 2
            if amount:
                edge = (v, u) if side == 0 else (u, v)
                require(edge not in weights, "edge assigned twice")
                weights[edge] = amount
                free[side][v] -= amount
                free[1 - side][u] -= amount
        seen.add((side, v))
    check_units(board, weights)
    return weights


def legal(g, weights):
    n = len(g)
    for i, j in product(range(n), repeat=2):
        value = weights[i][j]
        require(value >= 0 and (g[i][j] or value == 0), "illegal projected support")
    require(all(sum(row) <= 1 for row in weights), "projected row capacity")
    require(all(sum(weights[i][j] for i in range(n)) <= 1 for j in range(n)),
            "projected column capacity")


def project(board, weights):
    n, d = len(board.g), board.d
    sums = [[0] * n for _ in range(n)]
    outside = 0
    for (left, right), value in weights.items():
        x, y = board.sites[left], board.sites[right]
        if x[0] == y[0] == 'r':
            sums[x[1]][y[1]] += value
        else:
            outside += value
    result = tuple(tuple(Fraction(sums[i][j] + sums[j][i], 2 * d * d * GRID)
                         for j in range(n)) for i in range(n))
    legal(board.g, result)
    require(all(result[i][j] == result[j][i] for i, j in product(range(n), repeat=2)),
            "projection not symmetric")
    require(Fraction(sum(map(sum, sums)), GRID) == d * d * sum(map(sum, result)),
            "core mass scaling")
    require(Fraction(outside, GRID) <= 2 * ((d - n) + n * n * d), "outside mass bound")
    return result


def binary_matchings(g, row=0, used=frozenset(), edges=()):
    if row == len(g):
        yield edges
        return
    yield from binary_matchings(g, row + 1, used, edges)
    for col in range(len(g)):
        if g[row][col] and col not in used:
            yield from binary_matchings(g, row + 1, used | {col}, edges + ((row, col),))


def check_lifts(board):
    index = {s: k for k, s in enumerate(board.sites)}
    count = 0
    for matching in binary_matchings(board.g):
        lifted = {(index[('r', i, a, b)], index[('r', j, a, b)]): GRID
                  for i, j in matching for a in range(board.d) for b in range(board.d)}
        check_units(board, lifted)
        require(sum(lifted.values()) == GRID * board.d ** 2 * len(matching),
                "binary matching lift mass")
        count += 1
    return count


def check_prefix(board, weights, projected, registry):
    n = len(board.g)
    for t in range(n):
        key = (t, tuple(board.g[i][j] for i in range(t + 1) for j in range(t + 1)))
        visible = {k for k, site in enumerate(board.sites) if phase(site, n) <= t + 1}
        edges = tuple(sorted(e for e in board.edges if e[0] in visible and e[1] in visible))
        signature = (edges, tuple(weights.get(e, 0) for e in edges),
                     tuple(projected[i][j] for i in range(t + 1) for j in range(t + 1)))
        require(registry.setdefault(key, signature) == signature, "causal prefix mismatch")


def malformed_tests():
    count = 0

    def rejects(call):
        nonlocal count
        try:
            call()
        except ValueError:
            count += 1
            return
        raise ValueError("malformed input was accepted")

    rejects(lambda: build(((False,),), 1))
    rejects(lambda: build(((False, True), (False, False)), 3))
    rejects(lambda: build(((False,), (False, False)), 3))
    rejects(lambda: build(((0,),), 2))
    board = build(((False,),), 2)
    edge = min(board.edges)
    rejects(lambda: check_board(replace(board, edges=board.edges - {edge})))
    rejects(lambda: check_board(replace(board, order=tuple(reversed(board.order)))))
    rejects(lambda: check_units(board, {edge: -1}))
    rejects(lambda: check_units(board, {edge: GRID + 1}))
    absent = next(e for e in product(range(len(board.sites)), repeat=2) if e not in board.edges)
    rejects(lambda: check_units(board, {absent: 1}))
    rejects(lambda: legal(((False,),), ((Fraction(1, 2),),)))
    rejects(lambda: legal(((True,),), ((Fraction(2),),)))
    registry = {}
    weights = causal_match(board)
    check_prefix(board, weights, project(board, weights), registry)
    rejects(lambda: check_prefix(board, weights, ((Fraction(1, 2),),), registry))
    return count


def main():
    totals = [0, 0, 0, 0]
    for n in range(1, 5):
        positions = tuple((i, j) for i in range(n)
                          for j in range(i if n <= 3 else i + 1, n))
        for d in range(n + 1, n + (3 if n <= 2 else 2)):
            registry = {}
            cases = 0
            for bits in product((False, True), repeat=len(positions)):
                matrix = [[False] * n for _ in range(n)]
                for (i, j), bit in zip(positions, bits):
                    matrix[i][j] = matrix[j][i] = bit
                board = build(tuple(map(tuple, matrix)), d)
                check_board(board)
                weights = causal_match(board)
                projected = project(board, weights)
                check_prefix(board, weights, projected, registry)
                totals[1] += check_lifts(board)
                totals[2] += n
                totals[3] += any(weights.get((j, i), 0) != w for (i, j), w in weights.items())
                cases += 1
            totals[0] += cases
            print("PASS n=%d D=%d cases=%d diagonals=%s" % (n, d, cases, n <= 3))
    require(totals[3] > 0, "test rule did not exhibit orientation asymmetry")
    print("PASS graphs=%d binary_lifts=%d prefix_checks=%d asymmetric_runs=%d" % tuple(totals))
    print("PASS malformed_rejections=%d" % malformed_tests())
    print("Finite supplementary checks only; no competitive-ratio claim.")


if __name__ == '__main__':
    main()
