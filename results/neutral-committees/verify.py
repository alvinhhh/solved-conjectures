#!/usr/bin/env python3
"""Finite certificate for a 54-voter, 2958-candidate, nine-seat profile.

Construct all strict rankings by six-cycles. Check the prescribed prefixes,
the profile symmetry, and a rank-PJR+ committee. Exhaust all 15-bit signatures
(three rows, three columns, nine occupied cells) in a necessary-condition
relaxation of rank-JR. A cell bit overestimates any of its three local winners;
each of the remaining committee slots may cover three arbitrary units.

This does not enumerate full committees or voter subsets. The obstruction is
certified in an overapproximation: every actual committee and actual swap has
a projected state and a projected edge, possibly a stationary edge.
Requires Python 3.10 or later; no dependencies and no file input or output.
"""

from collections import Counter
from itertools import combinations
import json
import sys
from time import perf_counter

N, K, Q, R = 54, 9, 6, 328
M, LOCAL, BITS = 2958, 33, 15


class VerificationError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def rejected(operation, message):
    try:
        operation()
    except VerificationError:
        return
    raise VerificationError("negative control was accepted: " + message)


def move_unit(u):
    layer, cell = divmod(u, 9)
    i, j = divmod(cell, 3)
    return 9 * layer + 3 * j + (i + 1) % 3


def first_three(v):
    u, e = divmod(v, 2)
    layer, cell = divmod(u, 9)
    i, j = divmod(cell, 3)
    h = 6 + 3 * cell
    if layer:
        return (h, h + 1, h + 2)
    return (i, 3 + j, h) if e == 0 else (3 + j, i, h)


def partition(u):
    layer, cell = divmod(u, 9)
    i, j = divmod(cell, 3)
    return tuple(9 * layer + 3 * a + (a + j - i) % 3 for a in range(3))


def construct():
    triples = list(combinations(range(27), 3))
    ids = {a: LOCAL + t for t, a in enumerate(triples)}
    require(len(ids) + LOCAL == M and N == K * Q == 2 * 27, "parameters")
    vp = [2 * move_unit(v // 2) + 1 - v % 2 for v in range(N)]
    cp = ([3 + (i + 1) % 3 for i in range(3)] + list(range(3))
          + [6 + 3 * (3 * j + (i + 1) % 3) + kind
             for i in range(3) for j in range(3) for kind in range(3)]
          + [ids[tuple(sorted(move_unit(u) for u in a))] for a in triples])
    require(sorted(vp) == list(range(N)), "voter permutation")
    require(sorted(cp) == list(range(M)), "candidate permutation")
    for c in range(M):
        d = c
        for _ in range(6):
            d = cp[d]
        require(d == c, "candidate permutation order divides six")
    incident = [tuple(ids[a] for a in triples if u in a) for u in range(27)]
    require(all(len(block) == R - 3 == 325 for block in incident), "incident block sizes")
    rankings, orbit_sizes = [None] * N, []
    for start in range(N):
        if rankings[start] is not None:
            continue
        u = start // 2
        block = list(incident[u])
        if u >= 9:
            z = ids[partition(u)]
            block.remove(z)
            block.insert(0, z)
        prefix = first_three(start) + tuple(block)
        used = set(prefix)
        order = prefix + tuple(c for c in range(M) if c not in used)
        v, size = start, 0
        while rankings[v] is None:
            rankings[v] = order
            order = tuple(cp[c] for c in order)
            v, size = vp[v], size + 1
        require(v == start and order == rankings[start], "closed ranking orbit")
        orbit_sizes.append(size)
    require(orbit_sizes == [6] * 9, "nine voter orbits of size six")
    return rankings, vp, cp, triples, ids, incident, orbit_sizes


def check_strict(rankings):
    require(len(rankings) == N, "number of voters")
    universe = set(range(M))
    for order in rankings:
        require(len(order) == M and set(order) == universe, "full strict ranking")


def check_cutoffs(rankings, ids, incident):
    for v, order in enumerate(rankings):
        u = v // 2
        require(order[:3] == first_three(v), "ranks one through three")
        require(set(order[3:R]) == set(incident[u]), "incident triples through R")
        require(all(c >= LOCAL for c in order[3:R]), "triple-only block")
        if u >= 9:
            require(order[3] == ids[partition(u)], "private partition triple at four")


def check_covariance(rankings, vp, cp):
    for v, order in enumerate(rankings):
        require(tuple(cp[c] for c in order) == rankings[vp[v]],
                "covariance of every rank")


def unit_supports(rankings, rank):
    supports = [0] * M
    for u in range(27):
        a, b = (set(rankings[2 * u + e][:rank]) for e in range(2))
        require(a == b, "unit voters have equal prefix sets")
        for c in a:
            supports[c] |= 1 << u
    return supports


def check_supports(rankings, triples):
    tables = {rank: unit_supports(rankings, rank) for rank in (2, 3, R)}
    for rank, table in tables.items():
        for cell in range(9):
            h = 6 + 3 * cell
            require(all(table[c] & ~table[h] == 0 for c in (h + 1, h + 2)),
                    "cell projection overestimates every local type")
        require(all(s.bit_count() == (3 if rank == R else 0) for s in table[LOCAL:]),
                "triple candidates cover no early units and three at R")
    for c, support in enumerate(tables[R]):
        if c < 3:
            expected = sum(1 << (3 * c + j) for j in range(3))
        elif c < 6:
            expected = sum(1 << (3 * i + c - 3) for i in range(3))
        elif c < LOCAL:
            cell, kind = divmod(c - 6, 3)
            expected = sum(1 << (9 * layer + cell)
                           for layer in (range(3) if kind == 0 else (1, 2)))
        else:
            expected = sum(1 << u for u in triples[c - LOCAL])
        require(support == expected, "exact rank-R support")
    return tables


def check_small_ranks(rankings, committee):
    result = {}
    for rank in (1, 2, 3):
        supporters, unrepresented = [0] * M, [0] * M
        for order in rankings:
            prefix = order[:rank]
            missing = committee.isdisjoint(prefix)
            for c in prefix:
                supporters[c] += 1
                unrepresented[c] += missing
        # No l >= 2 group can have a common prefix candidate. For l = 1,
        # fewer than Q unrepresented supporters for each candidate suffices.
        require(max(supporters) < 2 * Q, "small-rank higher-quota bound")
        require(max(unrepresented) < Q, "small-rank rank-PJR+ condition")
        result[str(rank)] = {"max_support": max(supporters),
                             "quota_candidates": sum(s >= Q for s in supporters)}
    return result


def check_assignment(rankings, committee, assignment):
    require(len(committee) == K and len(assignment) == N, "committee and assignment sizes")
    for v, c in enumerate(assignment):
        require(c in committee and c in rankings[v][:4], "assigned winner in prefix four")
    require(Counter(assignment) == Counter({c: Q for c in committee}), "perfect quotas")
    # For every later prefix and every S, its assigned winners lie in its
    # prefix union. Each winner receives Q voters, so the union has at least
    # ceil(|S| / Q) winners. This implies rank-PJR+ for every l and every S.


def signature_rotation(mask):
    permutation = ([3 + (i + 1) % 3 for i in range(3)] + list(range(3))
                   + [6 + 3 * j + (i + 1) % 3 for i in range(3) for j in range(3)])
    return sum(1 << permutation[b] for b in range(BITS) if mask >> b & 1)


def states_from_profile(tables, omitted=None):
    candidates = list(range(6)) + [6 + 3 * cell for cell in range(9)]
    local = {rank: [table[c] for c in candidates] for rank, table in tables.items()}
    groups = {rank: [s for s in tables[rank] if s.bit_count() >= Q // 2]
              for rank in (2, 3)}
    require(all(s.bit_count() == 3 for g in groups.values() for s in g),
            "small-rank quota groups have exactly three units")
    states = set()
    for mask in range(1, 1 << BITS):
        size = mask.bit_count()
        if size > K:
            continue
        unions = {rank: 0 for rank in tables}
        for bit in range(BITS):
            if mask >> bit & 1:
                for rank in tables:
                    unions[rank] |= local[rank][bit]
        if any(omitted != "rank" + str(rank) and
               any(s & unions[rank] == 0 for s in groups[rank]) for rank in (2, 3)):
            continue
        if omitted != "coverage" and unions[R].bit_count() + 3 * (K - size) < 25:
            continue
        states.add(mask)
    return states


def direct_condition(mask):
    a, b = mask & 7, mask >> 3 & 7
    if not mask or mask.bit_count() > K or (not a and b != 7) or (not b and a != 7):
        return False
    covered = set()
    for i in range(3):
        for j in range(3):
            cell = bool(mask >> (6 + 3 * i + j) & 1)
            line = bool(a >> i & 1 or b >> j & 1)
            if not (line or cell):
                return False
            if line or cell:
                covered.add((0, i, j))
            if cell:
                covered.update(((1, i, j), (2, i, j)))
    return len(covered) + 3 * (K - mask.bit_count()) >= 25


def graph(states):
    adjacency = {}
    for mask in states:
        removals = [0] + [1 << b for b in range(BITS) if mask >> b & 1]
        additions = [0] + [1 << b for b in range(BITS) if not mask >> b & 1]
        adjacency[mask] = {mask ^ remove | add for remove in removals for add in additions}
        adjacency[mask].intersection_update(states)
        adjacency[mask].discard(mask)
    labels, components = {}, []
    for start in sorted(states):
        if start in labels:
            continue
        index, component, pending = len(components), [], [start]
        labels[start] = index
        while pending:
            mask = pending.pop()
            component.append(mask)
            for neighbor in adjacency[mask]:
                if neighbor not in labels:
                    labels[neighbor] = index
                    pending.append(neighbor)
        components.append(component)
    return adjacency, labels, components


def check_separation(states, labels, transform):
    for mask in states:
        image = transform(mask)
        require(image in states and labels[mask] != labels[image], "no path to symmetry image")


def verify():
    rankings, vp, cp, triples, ids, incident, orbits = construct()
    check_strict(rankings)
    check_cutoffs(rankings, ids, incident)
    check_covariance(rankings, vp, cp)
    tables = check_supports(rankings, triples)
    assignment = [v // 2 // 3 if v // 2 < 9 else ids[partition(v // 2)] for v in range(N)]
    committee = set(assignment)
    small_ranks = check_small_ranks(rankings, committee)
    check_assignment(rankings, committee, assignment)
    states = states_from_profile(tables)
    require(states == {m for m in range(1 << BITS) if direct_condition(m)},
            "independent signature conditions agree")
    adjacency, labels, components = graph(states)
    check_separation(states, labels, signature_rotation)
    for a in states:
        exact = {b for b in states if b != a and (a & ~b).bit_count() <= 1
                 and (b & ~a).bit_count() <= 1}
        require(adjacency[a] == exact, "all projected swaps, including insertions and deletions")
        image = signature_rotation(a)
        require({signature_rotation(b) for b in adjacency[a]} == adjacency[image],
                "rotation preserves all projected edges")
        require(signature_rotation(a) == sum(1 << (cp[c] if c < 6 else
                6 + (cp[c] - 6) // 3) for bit, c in
                enumerate(list(range(6)) + [6 + 3 * s for s in range(9)]) if a >> bit & 1),
                "signature rotation agrees with full candidate permutation")
        cursor = a
        for _ in range(6):
            cursor = signature_rotation(cursor)
        require(cursor == a, "sixfold signature rotation")
    component_images = []
    for component in components:
        images = {labels[signature_rotation(m)] for m in component}
        require(len(images) == 1, "component has one image component")
        component_images.append(images.pop())
    require(sorted(component_images) == list(range(len(components))), "component permutation")
    require(7 in states and 56 in states, "row and column projections retained")
    negative = {}
    for omitted in ("rank2", "rank3", "coverage"):
        relaxed = states_from_profile(tables, omitted)
        _, relaxed_labels, relaxed_components = graph(relaxed)
        failures = sum(relaxed_labels[m] == relaxed_labels[signature_rotation(m)] for m in relaxed)
        require(failures > 0, "dropped-condition control detects paths")
        negative[omitted] = {"states": len(relaxed), "components": len(relaxed_components),
                             "states_reaching_image": failures}
    rejected(lambda: check_separation(states, labels, lambda m: m), "identity symmetry")
    bad = list(rankings)
    bad[0] = rankings[0][:-1] + (rankings[0][0],)
    rejected(lambda: check_strict(bad), "duplicate candidate")
    bad[0] = rankings[0][:-2] + rankings[0][-2:][::-1]
    rejected(lambda: check_covariance(bad, vp, cp), "covariance-breaking tail swap")
    bad = list(rankings)
    bad[18] = rankings[18][:3] + (rankings[18][4], rankings[18][3]) + rankings[18][5:]
    rejected(lambda: check_cutoffs(bad, ids, incident), "partition cutoff")
    bad_committee = committee - {0} | {next(c for c in range(LOCAL, M) if c not in committee)}
    rejected(lambda: check_small_ranks(rankings, bad_committee), "missing elected row")
    bad_assignment = assignment.copy()
    bad_assignment[0] = 1
    rejected(lambda: check_assignment(rankings, committee, bad_assignment), "invalid quota assignment")
    histogram = Counter((m & 7).bit_count() * 10 + (m >> 3 & 7).bit_count() for m in states)
    return {"voters": N, "candidates": M, "seats": K, "quota": Q, "cutoff": R,
            "voter_orbits": orbits, "small_rank_checks": small_ranks,
            "perfect_assignment_rank": 4, "signatures_examined": 1 << BITS,
            "admissible_signatures": len(states), "edges": sum(map(len, adjacency.values())) // 2,
            "component_sizes": [len(c) for c in components], "component_images": component_images,
            "row_column_counts": {str(divmod(t, 10)): n for t, n in sorted(histogram.items())},
            "states_reaching_rotated_image": 0, "negative_graph_controls": negative,
            "negative_profile_controls": 5, "identity_control_reachable_states": len(states)}


def main():
    require(sys.version_info >= (3, 10), "Python 3.10 or later required")
    started = perf_counter()
    result = verify()
    result["elapsed_seconds"] = round(perf_counter() - started, 3)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
