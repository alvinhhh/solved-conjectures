#!/usr/bin/env python3
"""Verify fixed certificates for the two tight abelian Cayley tests.

No arguments, or --self-test: run bounded examples and independent checks.
A JSON file: verify the endpoint or strict certificate it contains.
Labels and their involution are supplied, never searched for by the verifier.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path
import sys


class InvalidCertificate(ValueError):
    def __init__(self, code, detail):
        self.code = code
        super().__init__(f"{code}: {detail}")


def require(condition, code, detail):
    # Validation remains active when Python is invoked with -O.
    if not condition:
        raise InvalidCertificate(code, detail)


def integer(value):
    return type(value) is int


def sequence(value):
    return isinstance(value, (list, tuple))


@dataclass(frozen=True)
class Graph:
    n: int
    edges: tuple
    neighbors: tuple
    k: int

    @classmethod
    def read(cls, n, edges):
        require(integer(n) and n >= 2, "graph.order", "n must be an integer >= 2")
        require(sequence(edges), "graph.edges", "edges must be a list")
        neighbors = [set() for _ in range(n)]
        canonical = set()
        ordered = []
        for edge in edges:
            require(sequence(edge) and len(edge) == 2,
                    "graph.edge", "each edge must have two endpoints")
            x, y = edge
            require(integer(x) and integer(y) and 0 <= x < n and 0 <= y < n,
                    "graph.vertex", "edge endpoints must belong to range(n)")
            require(x != y, "graph.loop", f"loop at {x}")
            pair = (min(x, y), max(x, y))
            require(pair not in canonical, "graph.duplicate", f"repeated edge {pair}")
            canonical.add(pair)
            ordered.append(pair)
            neighbors[x].add(y)
            neighbors[y].add(x)
        k = len(neighbors[0])
        require(k > 0 and all(len(row) == k for row in neighbors),
                "graph.regular", "the graph must have constant positive degree")
        seen = {0}
        pending = [0]
        for x in pending:
            for y in neighbors[x]:
                if y not in seen:
                    seen.add(y)
                    pending.append(y)
        require(len(seen) == n, "graph.connected", "the graph must be connected")
        return cls(n, tuple(ordered),
                   tuple(frozenset(row) for row in neighbors), k)


def admissible_degree(graph, d):
    n, k = graph.n, graph.k
    require(integer(d) and k < d <= min(n, 2 * k),
            "degree.range", "require k < d <= min(n, 2k)")
    require(n * k % d == 0, "degree.divisibility", "require d to divide n*k")
    return 2 * n - n * k // d


@dataclass(frozen=True)
class Endpoint:
    graph: Graph
    left: tuple
    matchings: tuple
    reference: int
    permutations: tuple
    order: int


def verify_endpoint(graph, left, matchings, reference=0):
    """Check one bipartition, factorization and distinguished matching."""
    n, k = graph.n, graph.k
    order = admissible_degree(graph, 2 * k)
    require(sequence(left) and all(integer(x) and 0 <= x < n for x in left),
            "matching.left", "left must list input vertices")
    require(len(set(left)) == len(left) and 2 * len(left) == n,
            "matching.partition", "the parts must have equal size and no repeats")
    left = tuple(left)
    left_set = set(left)
    right_set = set(range(n)) - left_set
    require(all((x in left_set) != (y in left_set) for x, y in graph.edges),
            "matching.bipartition", "an edge lies within one part")
    require(sequence(matchings) and len(matchings) == k,
            "matching.count", "supply exactly k matchings")
    require(integer(reference) and 0 <= reference < k,
            "matching.reference", "reference must index a matching")
    covered = set()
    checked = []
    for i, row in enumerate(matchings):
        require(sequence(row) and len(row) == len(left)
                and all(integer(y) and y in right_set for y in row),
                "matching.row", f"matching {i} must map every left vertex to the right")
        require(set(row) == right_set, "matching.bijection", f"matching {i} is not bijective")
        for x, y in zip(left, row):
            require(y in graph.neighbors[x], "matching.edge", f"{x},{y} is not an edge")
            pair = (min(x, y), max(x, y))
            require(pair not in covered, "matching.overlap", f"edge {pair} occurs twice")
            covered.add(pair)
        checked.append(tuple(row))
    require(covered == set(graph.edges), "matching.coverage", "some edges are uncovered")
    inverse_reference = {y: i for i, y in enumerate(checked[reference])}
    permutations = tuple(tuple(inverse_reference[y] for y in row) for row in checked)
    for i, p in enumerate(permutations):
        for j in range(i):
            q = permutations[j]
            for x in range(len(left)):
                require(p[q[x]] == q[p[x]], "matching.commutator",
                        f"normalized matchings {i},{j} do not commute at left index {x}")
    return Endpoint(graph, left, tuple(checked), reference, permutations, order)


def read_involution(opposite):
    require(sequence(opposite) and len(opposite) > 0,
            "labels.involution", "opposite must be a nonempty list")
    d = len(opposite)
    require(all(integer(s) and 0 <= s < d for s in opposite),
            "labels.involution", "opposite must take labels to labels")
    require(all(opposite[opposite[s]] == s for s in range(d)),
            "labels.involution", "opposite[opposite[s]] must equal s")
    return tuple(opposite)


def read_arcs(graph, opposite, arcs):
    require(sequence(arcs), "labels.arcs", "arcs must be a list of [tail, head, label]")
    d = len(opposite)
    f = [[-1] * d for _ in range(graph.n)]
    seen = set()
    for arc in arcs:
        require(sequence(arc) and len(arc) == 3,
                "labels.arc", "an arc must have a tail, head and label")
        x, y, s = arc
        require(integer(x) and integer(y) and integer(s)
                and 0 <= x < graph.n and 0 <= y < graph.n and 0 <= s < d,
                "labels.arc", "arc entries are outside their ranges")
        require(y in graph.neighbors[x], "labels.edge", f"arc {x},{y} is not an edge")
        require((x, y) not in seen, "labels.duplicate", f"arc {x},{y} occurs twice")
        require(f[x][s] == -1, "labels.tail", f"label {s} is repeated at tail {x}")
        seen.add((x, y))
        f[x][s] = y
    require(len(seen) == 2 * len(graph.edges), "labels.coverage", "every arc needs a label")
    for x in range(graph.n):
        for s, y in enumerate(f[x]):
            if y != -1:
                require(f[y][opposite[s]] == x, "labels.reverse",
                        f"the reverse of arc {x},{y} has the wrong label")
    return f


@dataclass(frozen=True)
class Strict:
    graph: Graph
    opposite: tuple
    components: tuple
    translations: tuple
    order: int


def verify_strict(graph, opposite, arcs):
    """Reconstruct stubs and test commutation only at the input vertices."""
    opposite = read_involution(opposite)
    d = len(opposite)
    order = admissible_degree(graph, d)
    require(d < 2 * graph.k, "degree.strict", "the strict test requires d < 2k")
    f = read_arcs(graph, opposite, arcs)
    stubs = []
    stub_index = [[-1] * d for _ in range(graph.n)]
    for x in range(graph.n):
        for s in range(d):
            if f[x][s] == -1:
                stub_index[x][s] = len(stubs)
                stubs.append((x, s))
    adjacent = [[] for _ in stubs]
    for z in range(graph.n):
        visible = [s for s in range(d) if f[z][s] != -1]
        for i, s in enumerate(visible):
            for t in visible[:i]:
                # Rule (2): f_t(z)=x and f_s(z)=y.
                x, y = f[z][t], f[z][s]
                a, b = stub_index[x][s], stub_index[y][t]
                if a >= 0 and b >= 0 and a != b:
                    adjacent[a].append(b)
                    adjacent[b].append(a)
    component_of = [-1] * len(stubs)
    components = []
    for a in range(len(stubs)):
        if component_of[a] != -1:
            continue
        index = len(components)
        component_of[a] = index
        pending = [a]
        for b in pending:
            for c in adjacent[b]:
                if component_of[c] == -1:
                    component_of[c] = index
                    pending.append(c)
        members = tuple(stubs[b] for b in pending)
        require(len(members) == d and len({s for x, s in members}) == d
                and len({x for x, s in members}) == d,
                "stubs.component",
                f"component {index} needs one stub per label and distinct tails")
        components.append(members)
    total = graph.n + len(components)
    require(total == order, "completion.order", "stub count gives the wrong host order")
    translations = [[-1] * total for _ in range(d)]
    for x in range(graph.n):
        for s in range(d):
            translations[s][x] = (f[x][s] if f[x][s] != -1 else
                                   graph.n + component_of[stub_index[x][s]])
    for index, members in enumerate(components):
        for x, s in members:
            translations[opposite[s]][graph.n + index] = x
    for s in range(d):
        for x in range(total):
            require(translations[opposite[s]][translations[s][x]] == x,
                    "completion.inverse", f"inverse rule fails for label {s} at {x}")
        for t in range(s):
            for x in range(graph.n):
                require(translations[s][translations[t][x]]
                        == translations[t][translations[s][x]],
                        "completion.commutator",
                        f"labels {s},{t} do not commute at input vertex {x}")
    return Strict(graph, opposite, tuple(components),
                  tuple(tuple(row) for row in translations), total)


def verify_document(document):
    require(isinstance(document, dict), "input.object", "the certificate must be an object")
    graph = Graph.read(document.get("n"), document.get("edges"))
    kind = document.get("kind")
    if kind == "endpoint":
        return verify_endpoint(graph, document.get("left"), document.get("matchings"),
                               document.get("reference", 0))
    if kind == "strict":
        return verify_strict(graph, document.get("opposite"), document.get("arcs"))
    raise InvalidCertificate("input.kind", "kind must be endpoint or strict")


# The remaining functions are bounded test oracles, not part of certificate
# verification or its O(n*d*d) bound.

def product_group(moduli):
    elements = tuple(product(*(range(m) for m in moduli)))
    indices = {x: i for i, x in enumerate(elements)}
    return tuple(tuple(indices[tuple((a + b) % m for a, b, m in zip(x, y, moduli))]
                       for y in elements) for x in elements)


def dihedral_eight():
    # (a,b)(c,e) = (a + (-1)^b c mod 4, b+e mod 2).
    elements = tuple(product(range(4), range(2)))
    indices = {x: i for i, x in enumerate(elements)}
    return tuple(tuple(indices[((a + (-1 if b else 1) * c) % 4, (b + e) % 2)]
                       for c, e in elements) for a, b in elements)


def inverses(table):
    return tuple(next(y for y in range(len(table)) if table[x][y] == table[y][x] == 0)
                 for x in range(len(table)))


def group_certificate(table, directions, omitted):
    """Extract labels directly from a supplied multiplication table (identity 0)."""
    visible = tuple(x for x in range(len(table)) if x not in omitted)
    position = {x: i for i, x in enumerate(visible)}
    inv = inverses(table)
    opposite = tuple(directions.index(inv[s]) for s in directions)
    arcs = []
    for x in visible:
        for label, s in enumerate(directions):
            y = table[x][s]
            if y in position:
                arcs.append((position[x], position[y], label))
    edges = [(x, y) for x, y, s in arcs if x < y]
    graph = Graph.read(len(visible), edges)
    return graph, opposite, arcs, visible


def endpoint_from_group(graph, opposite, arcs):
    f = read_arcs(graph, opposite, arcs)
    color = {0: 0}
    pending = [0]
    for x in pending:
        for y in graph.neighbors[x]:
            if y not in color:
                color[y] = 1 - color[x]
                pending.append(y)
            require(color[y] != color[x], "test.bipartition", "endpoint fixture is not bipartite")
    left = tuple(x for x in range(graph.n) if color[x] == 0)
    labels = [s for s, y in enumerate(f[left[0]]) if y != -1]
    matchings = [tuple(f[x][s] for x in left) for s in labels]
    return verify_endpoint(graph, left, matchings)


def independently_check_completion(result):
    """Check every recovered vertex and enumerate its small regular action."""
    maps, opposite = result.translations, result.opposite
    n, total, d = result.graph.n, result.order, len(maps)
    universe = set(range(total))
    for s, row in enumerate(maps):
        require(set(row) == universe, "test.permutation", "a completed map is not a permutation")
        for x in range(total):
            require(maps[opposite[s]][row[x]] == x,
                    "test.inverse", "completed inverses fail")
            require(row[x] != x, "test.loop", "completed graph has a loop")
            for t in range(s):
                require(row[maps[t][x]] == maps[t][row[x]],
                        "test.full_commutation", "commutation fails on the completed set")
        for x in range(n, total):
            require(row[x] < n, "test.independence", "omitted vertices have an edge")
    for x in range(total):
        require(len({row[x] for row in maps}) == d,
                "test.distinct", "directions coincide at a vertex")
        if x < n:
            require({row[x] for row in maps if row[x] < n} == result.graph.neighbors[x],
                    "test.induced", "visible induced graph changed")
    identity = tuple(range(total))
    generated = {identity}
    pending = [identity]
    for p in pending:
        for row in maps:
            q = tuple(row[p[x]] for x in range(total))
            if q not in generated:
                generated.add(q)
                pending.append(q)
                require(len(generated) <= total, "test.regular", "action is not regular")
    require(len(generated) == total and {p[0] for p in generated} == universe,
            "test.transitive", "generated group is not regular and transitive")
    require((total - n) * d == n * (d - result.graph.k),
            "test.tight", "tightness equation fails")


def compare_with_group(result, table, directions, visible, omitted):
    n = result.graph.n
    correspondence = list(visible)
    for members in result.components:
        targets = {table[visible[x]][directions[s]] for x, s in members}
        require(len(targets) == 1 and targets <= omitted,
                "test.fiber", "a stub component differs from an actual omitted vertex")
        correspondence.append(next(iter(targets)))
    require(set(correspondence[n:]) == omitted and len(set(correspondence)) == len(table),
            "test.reconstruction", "omitted vertices were merged, lost or duplicated")
    for s, row in enumerate(result.translations):
        for x, y in enumerate(row):
            require(correspondence[y] == table[correspondence[x]][directions[s]],
                    "test.translation", "recovered translation differs from the actual group")
    independently_check_completion(result)


def check_endpoint_coset(table, directions, visible, omitted, result):
    """Directly check the three classes rotate and the omitted class is a coset."""
    left = {visible[x] for x in result.left}
    right = set(visible) - left
    classes = (left, right, set(omitted))
    for s in directions:
        image_left = {table[x][s] for x in left}
        step = 1 if image_left == right else -1
        for i, part in enumerate(classes):
            require({table[x][s] for x in part} == classes[(i + step) % 3],
                    "test.rotation", "an endpoint direction does not rotate all three classes")
    inv = inverses(table)
    base = min(omitted)
    subgroup = {table[inv[base]][w] for w in omitted}
    require(0 in subgroup and 3 * len(subgroup) == len(table)
            and all(table[x][y] in subgroup for x in subgroup for y in subgroup),
            "test.coset", "omitted vertices are not a coset of an index-three subgroup")


def expect_rejection(code, function, *args):
    try:
        function(*args)
    except InvalidCertificate as error:
        require(error.code == code, "test.wrong_rejection",
                f"wanted {code}, received {error.code}")
    else:
        raise InvalidCertificate("test.false_acceptance", f"expected rejection {code}")


def one_missing_vertex_oracle(graph, opposite, arcs):
    """Independent brute completion when n=d=3: there is just one new vertex.

    It does not construct a stub graph or use the visible-only commutation rule.
    """
    d, total = len(opposite), graph.n + 1
    maps = [[None] * total for _ in range(d)]
    seen = set()
    for x, y, s in arcs:
        if (x, y) in seen or maps[s][x] is not None:
            return False
        seen.add((x, y))
        maps[s][x] = y
    for x, y, s in arcs:
        if maps[opposite[s]][y] != x:
            return False
    for s in range(d):
        missing = [x for x in range(graph.n) if maps[s][x] is None]
        if len(missing) != 1:
            return False
        maps[s][missing[0]] = graph.n
        maps[opposite[s]][graph.n] = missing[0]
    universe = set(range(total))
    for s, row in enumerate(maps):
        if None in row or set(row) != universe:
            return False
        for x in range(total):
            if row[x] == x or maps[opposite[s]][row[x]] != x:
                return False
            if len({maps[t][x] for t in range(d)}) != d:
                return False
            for t in range(d):
                if row[maps[t][x]] != maps[t][row[x]]:
                    return False
    return True


def exhaustive_triangle_labels():
    graph = Graph.read(3, [(0, 1), (0, 2), (1, 2)])
    involutions = [(0, 1, 2), (1, 0, 2), (2, 1, 0), (0, 2, 1)]
    tested = accepted = 0
    for opposite in involutions:
        for labels in product(range(3), repeat=3):
            arcs = []
            for (x, y), s in zip(graph.edges, labels):
                arcs.extend(((x, y, s), (y, x, opposite[s])))
            expected = one_missing_vertex_oracle(graph, opposite, arcs)
            try:
                result = verify_strict(graph, opposite, arcs)
            except InvalidCertificate:
                actual = False
            else:
                actual = True
                independently_check_completion(result)
            require(actual == expected, "test.triangle",
                    f"disagreement for involution {opposite}, labels {labels}")
            tested += 1
            accepted += actual
    return tested, accepted


def exhaustive_small_groups():
    # All abelian isomorphism types of orders 2 through 9. Translation lets
    # every nonempty omitted set have a representative containing identity 0.
    types = [(2,), (3,), (4,), (2, 2), (5,), (6,), (7,), (8,),
             (4, 2), (2, 2, 2), (9,), (3, 3)]
    checked_endpoint = checked_strict = 0
    for moduli in types:
        table = product_group(moduli)
        total = len(table)
        inv = inverses(table)
        orbits, used = [], {0}
        for s in range(1, total):
            if s not in used:
                orbit = {s, inv[s]}
                orbits.append(orbit)
                used.update(orbit)
        for direction_mask in range(1, 1 << len(orbits)):
            directions = sorted(set().union(*(orbit for i, orbit in enumerate(orbits)
                                             if direction_mask & (1 << i))))
            d = len(directions)
            adjacency = [set(table[x][s] for s in directions) for x in range(total)]
            for omitted_mask in range(1, 1 << total, 2):
                omitted = {x for x in range(total) if omitted_mask & (1 << x)}
                visible_set = set(range(total)) - omitted
                n = len(visible_set)
                if n < 2 or d > n or any(adjacency[w] & omitted for w in omitted):
                    continue
                degrees = {len(adjacency[x] & visible_set) for x in visible_set}
                if len(degrees) != 1:
                    continue
                k = next(iter(degrees))
                if not (0 < k < d <= 2 * k):
                    continue
                seen = {min(visible_set)}
                pending = list(seen)
                for x in pending:
                    for y in adjacency[x] & visible_set:
                        if y not in seen:
                            seen.add(y)
                            pending.append(y)
                if seen != visible_set:
                    continue
                require((total - n) * d == n * (d - k),
                        "test.direct_count", "direct group fixture is not tight")
                graph, opposite, arcs, visible = group_certificate(table, directions, omitted)
                if d == 2 * k:
                    result = endpoint_from_group(graph, opposite, arcs)
                    require(result.order == total, "test.endpoint_order", "wrong endpoint order")
                    check_endpoint_coset(table, directions, visible, omitted, result)
                    checked_endpoint += 1
                else:
                    result = verify_strict(graph, opposite, arcs)
                    compare_with_group(result, table, directions, visible, omitted)
                    checked_strict += 1
    return checked_endpoint, checked_strict


def self_test():

    # H=Z/2, host H x Z/3, directions (0,1),(1,1) and their negatives.
    table = product_group((2, 3))
    directions, omitted = [1, 2, 4, 5], {2, 5}
    graph, opposite, arcs, visible = group_certificate(table, directions, omitted)
    endpoint = endpoint_from_group(graph, opposite, arcs)
    require((graph.n, graph.k, endpoint.order) == (4, 2, 6),
            "test.even_endpoint", "wrong even-order endpoint fixture")
    check_endpoint_coset(table, directions, visible, omitted, endpoint)
    endpoint_document = {"kind": "endpoint", "n": graph.n, "edges": graph.edges,
                         "left": endpoint.left, "matchings": endpoint.matchings,
                         "reference": endpoint.reference}
    require(verify_document(json.loads(json.dumps(endpoint_document))).order == 6,
            "test.endpoint_json", "endpoint certificate failed a JSON round trip")
    print("PASS endpoint: C4, n=4 k=2 d=4, even host order 6, index-three coset")

    graph = Graph.read(2, [(0, 1)])
    require(verify_endpoint(graph, [0], [[1]]).order == 3,
            "test.k1", "the k=1 endpoint must have order 3")
    print("PASS endpoint: k=1, host order 3")

    # Z/4 x Z/2, omit {0,(2,0)} and use all directions except 0,(2,0).
    table = product_group((4, 2))
    directions, omitted = [1, 2, 3, 5, 6, 7], {0, 4}
    graph, opposite, arcs, visible = group_certificate(table, directions, omitted)
    strict = verify_strict(graph, opposite, arcs)
    require((graph.n, graph.k, len(opposite), strict.order) == (6, 4, 6, 8)
            and any(opposite[s] == s for s in range(6))
            and any(opposite[s] != s for s in range(6)),
            "test.mixed_involution", "strict fixture must have fixed and paired labels")
    compare_with_group(strict, table, directions, visible, omitted)
    print("PASS strict: octahedron, n=6 k=4 d=6, host Z/4 x Z/2, mixed involution")

    table = product_group((2, 2))
    graph, opposite, arcs, visible = group_certificate(table, [1, 2, 3], {0})
    strict = verify_strict(graph, opposite, arcs)
    compare_with_group(strict, table, [1, 2, 3], visible, {0})
    require(opposite == (0, 1, 2), "test.fixed_labels", "triangle labels must all be fixed")
    strict_document = {"kind": "strict", "n": graph.n, "edges": graph.edges,
                       "opposite": opposite, "arcs": arcs}
    require(verify_document(json.loads(json.dumps(strict_document))).order == 4,
            "test.strict_json", "strict certificate failed a JSON round trip")
    print("PASS strict: K3, n=3 k=2 d=3, host Z/2 x Z/2, all labels fixed")

    bad_matchings = [[5 + i for i in range(5)],
                     [5 + (i + 1) % 5 for i in range(5)], [7, 9, 6, 5, 8]]
    bad_graph = Graph.read(10, [(x, row[x]) for row in bad_matchings for x in range(5)])
    expect_rejection("matching.commutator", verify_endpoint,
                     bad_graph, list(range(5)), bad_matchings)
    print("PASS negative: normalized matchings do not commute despite a valid decomposition")

    # In D8 minus its identity, all seven stubs form one component: the central
    # element (2,0) joins every other stub. Its completed translations do not
    # commute. Requiring this exact error guards against skipping step 3.
    table = dihedral_eight()
    nonabelian_graph, nonabelian_opposite, nonabelian_arcs, unused = group_certificate(
        table, list(range(1, 8)), {0})
    expect_rejection("completion.commutator", verify_strict,
                     nonabelian_graph, nonabelian_opposite, nonabelian_arcs)
    print("PASS negative: D8 false completion passes stub conditions, fails commutation")

    # A valid three-coloring of K4, plus a fourth unused fixed label. Every
    # vertex has a stub of label 3; no square can connect any of these stubs.
    incomplete_graph = Graph.read(4, [(x, y) for x in range(4) for y in range(x + 1, 4)])
    incomplete_arcs = [(x, y, (x ^ y) - 1) for x in range(4) for y in range(4) if x != y]
    expect_rejection("stubs.component", verify_strict,
                     incomplete_graph, [0, 1, 2, 3], incomplete_arcs)
    print("PASS negative: well-formed arc labels with invalid stub components")

    expect_rejection("labels.involution", verify_strict, graph, [1, 2, 0], arcs)
    expect_rejection("labels.involution", verify_strict, graph, [0, 1, 3], arcs)
    expect_rejection("labels.involution", verify_strict, graph, [False, 1, 2], arcs)
    expect_rejection("labels.coverage", verify_strict, graph, opposite, arcs[:-1])
    reversed_wrong = list(arcs)
    x, y, s = reversed_wrong[0]
    reversed_wrong[0] = (x, y, (s + 1) % 3)
    try:
        verify_strict(graph, opposite, reversed_wrong)
    except InvalidCertificate as error:
        require(error.code in {"labels.tail", "labels.reverse"},
                "test.reverse_control", "wrong error for damaged reverse labels")
    else:
        raise InvalidCertificate("test.false_acceptance", "damaged arc labels were accepted")
    print("PASS negatives: noninvolutive/out-of-range/bool labels, missing and damaged arcs")

    tested, accepted = exhaustive_triangle_labels()
    print(f"PASS independent one-vertex completions: {tested} triangle labelings, {accepted} accepted")
    endpoints, stricts = exhaustive_small_groups()
    require(endpoints > 0 and stricts > 0, "test.coverage", "small-group sweep covered both tests")
    print(f"PASS direct realizations: all abelian types of orders 2..9, "
          f"{endpoints} endpoint and {stricts} strict labeled cases")
    print("PASS all checks")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", nargs="?", type=Path, help="fixed JSON certificate")
    parser.add_argument("--self-test", action="store_true", help="run the bounded test suite")
    arguments = parser.parse_args(argv)
    if arguments.certificate is not None and arguments.self_test:
        parser.error("choose a certificate file or --self-test")
    try:
        if arguments.certificate is None:
            self_test()
        else:
            document = json.loads(arguments.certificate.read_text(encoding="utf-8"))
            result = verify_document(document)
            kind = "endpoint" if isinstance(result, Endpoint) else "strict"
            d = 2 * result.graph.k if kind == "endpoint" else len(result.opposite)
            print(f"PASS {kind} certificate: n={result.graph.n} k={result.graph.k} "
                  f"d={d} N={result.order}")
        return 0
    except (InvalidCertificate, OSError, UnicodeError, json.JSONDecodeError) as error:
        print(f"FAIL {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    raise SystemExit(main())
