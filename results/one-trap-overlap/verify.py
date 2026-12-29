#!/usr/bin/env python3
"""Exact finite-graph construction in Python 3.10+ using the standard library.

Vertices are 0,...,n-1.  Graph(weights, edges) accepts nonnegative ints,
Fractions, or rational strings.  solve(graph) returns an actual finite attack,
a rational trap distribution, and checked rational bounds in the input units.
With no arguments, run --self-test. Otherwise pass a JSON file ("-" = stdin)
with keys "weights" and "edges". Every attack uses at most four connected,
nonempty regions, with vertex load at most two. Its guaranteed payoff is at
least 125/134 of the unrestricted value. All arithmetic is exact, all checks
remain active under -O, and the output contains no timings.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
import json
import sys


F = Fraction
THREE = F(3)
TARGET = F(134, 125)
NEAR = F(3, 500)


class VerificationError(ValueError):
    """Invalid input or a failed construction/certificate condition."""


def need(condition, message):
    if not condition:
        raise VerificationError(message)


def rational(value):
    need(type(value) in (int, str, Fraction), "weights must be exact rationals")
    try:
        result = F(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise VerificationError("invalid rational weight") from exc
    need(result >= 0, "negative weight")
    return result


class Graph:
    def __init__(self, weights, edges):
        self.weights = tuple(rational(w) for w in weights)
        self.n = len(self.weights)
        need(self.n > 0, "a graph must have at least one vertex")
        self.vertices = frozenset(range(self.n))
        adjacency = [set() for _ in self.weights]
        for edge in edges:
            need(len(edge) == 2, "an edge needs two endpoints")
            a, b = edge
            need(type(a) is int and type(b) is int, "integer vertex IDs required")
            need(a in self.vertices and b in self.vertices, "edge endpoint out of range")
            if a != b:  # Loops and parallel edges do not change connected regions.
                adjacency[a].add(b)
                adjacency[b].add(a)
        self.adj = tuple(frozenset(a) for a in adjacency)
        self.edges = tuple((a, b) for a in range(self.n) for b in sorted(self.adj[a]) if a < b)
        self.total = sum(self.weights, F(0))
        need(self.connected(self.vertices), "the graph must be connected")

    def mass(self, vertices):
        return sum((self.weights[v] for v in vertices), F(0))

    def components(self, vertices):
        unseen = set(vertices)
        result = []
        for first in range(self.n):
            if first not in unseen:
                continue
            unseen.remove(first)
            component = {first}
            stack = [first]
            while stack:
                v = stack.pop()
                new = self.adj[v] & unseen
                unseen.difference_update(new)
                component.update(new)
                stack.extend(new)
            result.append(frozenset(component))
        return result

    def connected(self, vertices):
        return bool(vertices) and len(self.components(vertices)) == 1


@dataclass(frozen=True)
class Play:
    region: frozenset[int]
    probability: Fraction


@dataclass(frozen=True)
class Solution:
    branch: str
    attack: tuple[Play, ...]
    defense: tuple[Fraction, ...]
    lower_bound: Fraction
    upper_bound: Fraction
    details: dict


def quadratic_cap(a, b, lo=F(0), hi=None):
    """Exact maximum of s(a-bs) on [lo, hi], or [lo, infinity)."""
    need(b >= 0 and (hi is None or hi >= lo), "invalid quadratic interval")
    points = [lo]
    if hi is not None:
        points.append(hi)
    if b:
        vertex = a / (2 * b)
        if vertex >= lo and (hi is None or vertex <= hi):
            points.append(vertex)
    else:
        need(hi is not None or a <= 0, "unbounded linear certificate")
    return max(s * (a - b * s) for s in points)


def inverse_attack(g, regions):
    regions = tuple(frozenset(s) for s in regions)
    masses = [g.mass(s) for s in regions]
    need(all(m > 0 for m in masses), "inverse attack has a zero-mass region")
    denominator = sum((1 / m for m in masses), F(0))
    return tuple(Play(s, 1 / (denominator * m)) for s, m in zip(regions, masses))


def attack_value(g, attack):
    need(1 <= len(attack) <= 4, "attack needs one to four regions")
    need(sum((p.probability for p in attack), F(0)) == 1, "attack probabilities do not sum to one")
    for p in attack:
        need(type(p.probability) in (int, Fraction) and p.probability >= 0 and
             p.region <= g.vertices and g.connected(p.region), "invalid attack region")
    need(all(sum(v in p.region for p in attack) <= 2 for v in range(g.n)), "attack exceeds load two")
    return min(sum((p.probability * g.mass(p.region) for p in attack if trap not in p.region), F(0))
               for trap in range(g.n))


def partition_attack(g, parts):
    parts = tuple(frozenset(p) for p in parts)
    need(frozenset().union(*parts) == g.vertices, "partition does not cover graph")
    need(sum(map(len, parts)) == g.n, "partition parts overlap")
    return inverse_attack(g, parts)


def distribution(g, densities, atoms):
    result = [densities[v] * g.weights[v] for v in range(g.n)]
    for v, probability in atoms:
        result[v] += probability
    need(all(p >= 0 for p in result) and sum(result, F(0)) == 1, "invalid trap distribution")
    return tuple(result)


def centroid_solution(g, root, components):
    """Centroid rule in units of total reward one. The graph has mass three."""
    positive = sorted((c for c in components if g.mass(c)), key=lambda c: (-g.mass(c), min(c)))
    if not positive:
        defense = tuple(F(v == root) for v in range(g.n))
        return "centroid-atomic", (Play(g.vertices, F(1)),), defense, F(0), {"centroid": root}
    largest = positive[0]
    a = g.mass(largest) / 3
    need(0 < a <= F(1, 2), "invalid largest centroid component")
    b = g.mass(positive[1]) / 3 if len(positive) > 1 else F(0)
    info = {"centroid": root, "components": components, "A": largest, "a": a, "b": b}
    if a >= F(6, 25) or b >= F(10, 11) * a:
        p = 4 * a / (1 + 4 * a * a)
        defense = distribution(g, [p / 3] * g.n, [(root, 1 - p)])
        upper = 3 * a / (1 + 4 * a * a)
        caps = {"missing_root": quadratic_cap(F(1), p, hi=a),
                "containing_root": quadratic_cap(p, p, hi=F(1))}
        if a >= F(6, 25):
            branch = "centroid-large"
            parts = (largest, g.vertices - largest)
        else:
            branch = "centroid-balanced"
            second = positive[1]
            parts = (largest, second, g.vertices - largest - second)
        info.update(defense_kind="single-density", p=p)
    else:
        branch = "centroid-skew"
        parts = (largest, g.vertices - largest)
        densities = [(4 * a if v in largest else 2 * a) / 3 for v in range(g.n)]
        defense = distribution(g, densities, [(root, 1 - 2 * a - 2 * a * a)])
        caps = {"inside_A": quadratic_cap(F(1), 4 * a, hi=a),
                "other_component": quadratic_cap(F(1), 2 * a, hi=F(10, 11) * a),
                "containing_root": quadratic_cap(2 * a * (1 + a), 2 * a, hi=F(1))}
        upper = 3 * max(caps.values())
        info.update(defense_kind="two-densities")
    need(3 * max(caps.values()) <= upper, "centroid payoff certificate failed")
    attack = partition_attack(g, parts)
    need(upper <= TARGET * attack_value(g, attack), "centroid approximation failed")
    info.update(payoff_caps_unit_total=caps)
    return branch, attack, defense, upper, info


def check_attachment(g, bundle, root):
    need(root in bundle, "bundle lacks its root")
    need(g.connected(bundle), "disconnected bundle")
    need(all(not (g.adj[v] - bundle) for v in bundle - {root}), "bundle bypasses root")


def local_expansion(g, deletions):
    """Two lexicographic arm choices and a local expansion.

    For fixed frontier vertex a, the maximal eligible B is the component of
    R-a containing t. Maximizing its cardinality over all eligible a gives
    the required global B choice, using only component searches.
    """
    half = F(3, 2)
    heavy, arms = {}, {}
    for v, components in enumerate(deletions):
        large = [c for c in components if g.mass(c) > half]
        need(len(large) == 1, "noncentroid deletion lacks a unique heavy component")
        heavy[v] = large[0]
        arms[v] = g.vertices - large[0]
        check_attachment(g, arms[v], v)
    key = lambda v: (g.mass(arms[v]), len(arms[v]), -v)
    s = max(range(g.n), key=key)
    t = max(sorted(heavy[s]), key=key)
    need(all(not (arms[s] & arms[v]) for v in heavy[s]), "maximal arm disjointness failed")
    left = arms[s]
    steps = []
    info = {"s": s, "t": t, "s_arm": arms[s], "t_arm": arms[t], "expansions": steps,
            "s_mass_ties": tuple(v for v in range(g.n) if g.mass(arms[v]) == g.mass(arms[s])),
            "t_mass_ties": tuple(v for v in sorted(heavy[s]) if g.mass(arms[v]) == g.mass(arms[t]))}
    while True:
        right = g.vertices - left
        need(g.connected(left) and g.connected(right) and arms[t] <= right, "invalid local split")
        if g.mass(left) == half:
            info.update(d=half, L=left, R=right)
            return (left, right), None, None, info
        need(g.mass(left) < half, "local L is too heavy")
        frontier = sorted(v for v in right - arms[t] if g.adj[v] & left)
        candidates = []
        for a in frontier:
            bset = next(c for c in g.components(right - {a}) if t in c)
            need(arms[t] <= bset, "candidate B splits the second arm")
            candidates.append((len(bset), -a, bset))
        need(bool(candidates), "local expansion has no eligible frontier")
        _, minus_a, bset = max(candidates, key=lambda item: item[:2])
        a = -minus_a
        kset = right - bset
        need(kset == arms[a] and g.connected(kset), "local remainder is not A(a)")
        need(g.connected(left | kset) and g.connected(bset), "local expansion disconnects a side")
        need(all(not (g.adj[v] & (left | bset)) for v in kset - {a}), "local K bypasses a")
        step = {"L": left, "B": bset, "K": kset, "a": a,
                "candidate_sizes": tuple((-neg, size) for size, neg, _ in candidates),
                "expanded_mass": g.mass(left | kset)}
        steps.append(step)
        if step["expanded_mass"] <= half:
            left |= kset
            continue
        d = max(g.mass(left), g.mass(bset))
        selected = left if g.mass(left) >= g.mass(bset) else bset
        roots = (s, t, a)
        bundles = (arms[s], arms[t], kset)
        need(len(set(roots)) == 3 and F(1) <= d < half, "three-bundle root or d failure")
        need(sum(map(len, bundles)) == len(frozenset().union(*bundles)), "selected arms overlap")
        need(all(3 - 2 * d <= g.mass(c) <= d for c in bundles), "three-bundle mass failure")
        need(all(len(g.adj[root] - bundle) >= 2 for root, bundle in zip(roots, bundles)),
             "a selected root has fewer than two external neighbors")
        interiors = (arms[s] - {s}) | (arms[t] - {t})
        connectors = {frozenset((s, a)): (left | {a}) - interiors,
                      frozenset((t, a)): (bset | {a}) - interiors,
                      frozenset((s, t)): (left | bset) - interiors}
        need(not set.intersection(*(set(c) for c in connectors.values())), "connectors have triple intersection")
        for pair, connector in connectors.items():
            need(pair <= connector and g.connected(connector), "disconnected pair connector")
            for root, bundle in zip(roots, bundles):
                need(connector & bundle == ({root} if root in pair else set()), "connector enters a bundle interior")
        info.update(d=d, z=d - 1, roots=roots, bundles=bundles, connectors=connectors,
                    L=left, B=bset, K=kset, selected_side="L" if selected == left else "B")
        return (selected, g.vertices - selected), roots, bundles, info


def gate_check(g, bundle, root, gate):
    components = g.components(bundle - {gate})
    need(all(g.mass(c) <= F(97, 100) for c in components), "gate leaves a heavy component")
    root_side = next((c for c in components if root in c), frozenset())
    missed = g.mass(bundle) - g.mass(root_side)
    if gate != root:
        need(missed >= F(13, 20), "gate misses less than .65 from root side")
    return {"kind": "gate", "root": root, "gate": gate,
            "component_masses": tuple(g.mass(c) for c in components),
            "root_side_mass": g.mass(root_side), "root_is_gate": root == gate,
            "missed_mass_if_root_reachable": missed if gate != root else None}


def rooted_alternative(g, bundle, root):
    """The minimal-heavy-component and minimal-E_a construction in Section 3."""
    need(F(247, 250) <= g.mass(bundle) <= F(503, 500), "bundle outside near-third range")
    if all(g.mass(c) <= F(97, 100) for c in g.components(bundle - {root})):
        return gate_check(g, bundle, root, root)
    choices = [(len(c), y, tuple(sorted(c)), c)
               for y in sorted(bundle) for c in g.components(bundle - {y})
               if root not in c and g.mass(c) > F(97, 100)]
    need(bool(choices), "no heavy component after failed root gate")
    _, y, _, heavy = min(choices)
    link = bundle - heavy
    need(g.connected(link) and root in link and y in link, "invalid rooted remainder")
    detached = {}
    for a in sorted(heavy):
        other = [c for c in g.components(bundle - {a}) if y not in c]
        need(all(c <= heavy - {a} and root not in c and g.mass(c) <= F(97, 100) for c in other),
             "minimal heavy component invariant failed")
        detached[a] = frozenset({a}).union(*other)
        if g.mass(detached[a]) >= F(13, 20):
            result = gate_check(g, bundle, root, a)
            result.update(heavy_component=heavy, y=y, remainder=link, detached=detached[a])
            return result
    moved = frozenset()
    remaining = heavy
    transfers = []
    while g.mass(moved) < F(4, 25):
        candidates = []
        for a in sorted(remaining):
            if g.adj[a] & (moved | {y}):
                cut = [c for c in g.components((remaining | {y}) - {a}) if y not in c]
                piece = frozenset({a}).union(*cut)
                candidates.append((len(piece), a, piece))
        need(bool(candidates), "split transfer has no frontier")
        _, a, piece = min(candidates)
        need(piece <= detached[a], "E_a is not a subset of D_a")
        need(all(not (g.adj[b] & (moved | {y})) for b in piece - {a}), "minimal E_a has another frontier")
        moved |= piece
        remaining -= piece
        need(g.connected(moved | {y}) and g.connected(remaining | {y}), "split connectivity failed")
        transfers.append({"a": a, "piece": piece, "mass": g.mass(piece)})
    need(g.mass(moved) < F(81, 100) and g.mass(remaining) >= F(4, 25), "split mass failure")
    return {"kind": "split", "root": root, "y": y, "C": heavy,
            "R": moved, "T": remaining, "remainder": link, "transfers": transfers,
            "detached_masses": {a: g.mass(piece) for a, piece in detached.items()}}


def mixed_defense(g, roots, bundles, d):
    z = d - 1
    tau = 1 - 2 * z
    upper = TARGET * d * (3 - d) / 3
    b = (1 - F(134, 375) * (2 - z)) / d
    w = F(1, 3) - b
    e = max(F(0), (F(1, 10) - z) / 200)
    theta = e / (2 * z * w)
    need(0 < b < F(1, 3) and 0 <= theta <= 1, "mixed parameters outside range")
    densities = [F(1, 3) - theta * w] * g.n
    atoms = []
    for root, bundle in zip(roots, bundles):
        for v in bundle:
            densities[v] = b
        atoms.append((root, w * ((1 - theta) * g.mass(bundle) + theta)))
    defense = distribution(g, densities, atoms)
    caps = {"small": quadratic_cap(F(1), b, hi=d),
            "one_root_large": quadratic_cap(1 + 2 * e, F(1, 3), hi=1 + 4 * z),
            "two_roots_large": quadratic_cap(1 - 2 * w * tau - 2 * e, b)}
    need(6 * z < d and max(caps.values()) <= upper, "mixed payoff certificate failed")
    return defense, upper, {"b": b, "w": w, "e": e, "theta": theta, "payoff_caps": caps}


def gate_defense(g, roots, outcomes):
    gates = tuple(result["gate"] for result in outcomes)
    defense = distribution(g, [F(11, 40)] * g.n,
                           [(r, F(17, 375)) for r in roots] + [(v, F(13, 1000)) for v in gates])
    b = F(11, 40)
    rows = [
        ("contained_missing_gate", F(97, 100), F(1), b),
        ("contained_hitting_gate", F(503, 500), 1 - F(13, 1000), b),
        ("no_root_outside_bundle", F(9, 250), F(1), F(0)),
        ("one_root_outside_bundle", F(128, 125), 1 - F(17, 375), b),
        ("two_roots_two_missed", F(357, 500), F(1), F(0)),
        ("two_roots_one_missed", F(1363, 1000), 1 - F(34, 375) - F(13, 1000), b),
        ("two_roots_none_missed", None, 1 - F(34, 375) - F(26, 1000), b),
        ("three_roots", None, 1 - F(51, 375), b),
    ]
    upper = F(268, 375)
    caps = {name: quadratic_cap(a, density, hi=cap) for name, cap, a, density in rows}
    need(max(caps.values()) <= upper, "gate table certificate failed")
    return defense, upper, {"gates": gates, "rooted_outcomes": outcomes,
                            "payoff_caps": caps, "table": rows}


def overlap_solution(g, roots, bundles, info, outcomes):
    index = next(i for i, result in enumerate(outcomes) if result["kind"] == "split")
    split = outcomes[index]
    others = [i for i in range(3) if i != index]
    one, two, three = roots[index], roots[others[0]], roots[others[1]]
    connectors = info["connectors"]

    def pair(a, b):
        return connectors[frozenset((a, b))]

    link = split["remainder"]
    regions = (split["C"], split["R"] | link | pair(one, two) | bundles[others[0]],
               split["T"] | link | pair(one, three) | bundles[others[1]],
               bundles[others[0]] | pair(two, three) | bundles[others[1]])
    load = tuple(sum(v in region for region in regions) for v in range(g.n))
    need(max(load) <= 2, "overlap construction exceeds load two")
    attack = inverse_attack(g, regions)
    value = attack_value(g, attack)
    reciprocal_sum = sum((1 / g.mass(s) for s in regions), F(0))
    need(value >= 2 / reciprocal_sum >= F(84, 125), "four-region guarantee failed")
    density = F(2, 7)
    atom = F(1, 21)
    defense = distribution(g, [density] * g.n, [(root, atom) for root in roots])
    caps = {"small": quadratic_cap(F(1), density, hi=F(503, 500)),
            "one_root_large": quadratic_cap(1 - atom, density, hi=F(128, 125)),
            "two_roots_large": quadratic_cap(1 - 2 * atom, density)}
    upper = max(caps.values())
    need(upper <= TARGET * F(84, 125), "fixed overlap defense certificate failed")
    info.update(rooted_outcomes=outcomes, split_index=index,
                region_masses=tuple(g.mass(s) for s in regions), load=load,
                reciprocal_sum=reciprocal_sum, density=density, root_atom=atom, payoff_caps=caps)
    return "overlap", attack, defense, upper, info


def solve(graph):
    """Polynomial construction.  No subset enumeration is performed here."""
    if graph.total == 0:
        answer = Solution("zero", (Play(graph.vertices, F(1)),),
                          tuple(F(v == 0) for v in range(graph.n)), F(0), F(0), {})
        check_solution(graph, answer)
        return answer
    multiplier = 3 / graph.total
    g = Graph([w * multiplier for w in graph.weights], graph.edges)
    deletions = [g.components(g.vertices - {v}) for v in range(g.n)]
    centroids = [v for v, cs in enumerate(deletions) if all(g.mass(c) <= F(3, 2) for c in cs)]
    if centroids:
        branch, attack, defense, upper, info = centroid_solution(g, centroids[0], deletions[centroids[0]])
    else:
        parts, roots, bundles, info = local_expansion(g, deletions)
        attack = partition_attack(g, parts)
        if roots is None:
            branch, defense, upper = "half", tuple(w / 3 for w in g.weights), F(3, 4)
        elif info["z"] >= F(1, 8):
            branch, defense, upper = "uniform", tuple(w / 3 for w in g.weights), F(3, 4)
        elif info["z"] >= NEAR:
            branch = "mixed"
            defense, upper, certificate = mixed_defense(g, roots, bundles, info["d"])
            info.update(certificate)
        else:
            outcomes = []
            for root, bundle in zip(roots, bundles):
                outcomes.append(rooted_alternative(g, bundle, root))
                if outcomes[-1]["kind"] == "split":
                    break
            if outcomes[-1]["kind"] == "split":
                branch, attack, defense, upper, info = overlap_solution(g, roots, bundles, info, outcomes)
            else:
                branch = "gates"
                defense, upper, certificate = gate_defense(g, roots, outcomes)
                info.update(certificate)
    lower = attack_value(g, attack)
    need(upper <= TARGET * lower, "claimed approximation ratio failed")
    info.update(normalized_total=THREE, input_total=graph.total, normalization_multiplier=multiplier)
    answer = Solution(branch, attack, defense, lower / multiplier, upper / multiplier, info)
    check_solution(graph, answer)
    return answer


def gate_case(g, solution, region):
    """Independent table-row classification, used only by exhaustive tests."""
    info = solution.details
    roots, bundles, gates = info["roots"], info["bundles"], info["gates"]
    for bundle, gate in zip(bundles, gates):
        if region <= bundle:
            return "contained_hitting_gate" if gate in region else "contained_missing_gate"
    visited = [i for i, root in enumerate(roots) if root in region]
    if len(visited) == 0:
        return "no_root_outside_bundle"
    if len(visited) == 1:
        return "one_root_outside_bundle"
    if len(visited) == 3:
        return "three_roots"
    missed = sum(gates[i] not in region for i in visited)
    return {2: "two_roots_two_missed", 1: "two_roots_one_missed", 0: "two_roots_none_missed"}[missed]


def check_solution(g, solution, exhaustive=False):
    """Check the attack, its load and its probabilities. Optionally enumerate small regions.

    Exhaustive enumeration is deliberately separate from solve and capped at 12
    vertices. The construction also checks its analytic bounds on the input.
    """
    actual = attack_value(g, solution.attack)
    need(actual == solution.lower_bound, "reported attack value mismatch")
    need(len(solution.defense) == g.n and all(type(p) in (int, Fraction) and p >= 0 for p in solution.defense),
         "invalid defense")
    need(type(solution.lower_bound) in (int, Fraction) and type(solution.upper_bound) in (int, Fraction),
         "bounds must be exact rationals")
    need(sum(solution.defense, F(0)) == 1, "defense does not sum to one")
    need(0 <= actual <= solution.upper_bound, "payoff bounds are out of order")
    need(solution.upper_bound <= TARGET * actual, "ratio check failed")
    stats = {"trap_checks": g.n, "connected_regions": 0, "gate_rows": Counter(),
             "centroid_rows": Counter(), "overlap_rows": Counter()}
    if not exhaustive:
        return stats
    need(g.n <= 12, "exhaustive checks are limited to at most 12 vertices")
    maximum = F(0)
    normalized = None
    centroid = solution.branch in ("centroid-large", "centroid-balanced", "centroid-skew")
    if solution.branch in ("gates", "overlap") or centroid:
        normalized = Graph([w * solution.details["normalization_multiplier"] for w in g.weights], g.edges)
    for mask in range(1, 1 << g.n):
        region = frozenset(v for v in range(g.n) if mask & (1 << v))
        if not g.connected(region):
            continue
        stats["connected_regions"] += 1
        payoff = g.mass(region) * (1 - sum((solution.defense[v] for v in region), F(0)))
        maximum = max(maximum, payoff)
        need(payoff <= solution.upper_bound, "defense fails on connected region " + str(sorted(region)))
        if solution.branch == "gates":
            row = gate_case(normalized, solution, region)
            stats["gate_rows"][row] += 1
            cap, a, density = next((cap, a, b) for name, cap, a, b in solution.details["table"] if name == row)
            mass = normalized.mass(region)
            need(cap is None or mass <= cap, "gate table mass cap failed")
            normalized_payoff = payoff * solution.details["normalization_multiplier"]
            need(normalized_payoff <= mass * (a - density * mass), "gate table pointwise bound failed")
        elif solution.branch == "overlap":
            mass = normalized.mass(region)
            roots_hit = sum(root in region for root in solution.details["roots"])
            if mass <= solution.details["d"]:
                row, cap, a = "small", F(503, 500), F(1)
            elif roots_hit == 1:
                row, cap, a = "one_root_large", F(128, 125), F(20, 21)
            else:
                need(roots_hit >= 2, "large overlap region misses every root")
                row, cap, a = "two_roots_large", None, F(19, 21)
            stats["overlap_rows"][row] += 1
            need(cap is None or mass <= cap, "overlap defense mass cap failed")
            need(payoff * solution.details["normalization_multiplier"] <= mass * (a - F(2, 7) * mass),
                 "overlap defense pointwise bound failed")
        elif centroid:
            info = solution.details
            mass = normalized.mass(region) / 3
            if info["defense_kind"] == "single-density":
                row = "missing_root" if info["centroid"] not in region else "containing_root"
                cap, a, density = ((info["a"], F(1), info["p"]) if row == "missing_root"
                                   else (F(1), info["p"], info["p"]))
            elif info["centroid"] in region:
                row, cap, a, density = "containing_root", F(1), 2 * info["a"] * (1 + info["a"]), 2 * info["a"]
            elif region <= info["A"]:
                row, cap, a, density = "inside_A", info["a"], F(1), 4 * info["a"]
            else:
                row, cap, a, density = "other_component", F(10, 11) * info["a"], F(1), 2 * info["a"]
            stats["centroid_rows"][info["defense_kind"] + ":" + row] += 1
            need(mass <= cap, "centroid defense mass cap failed")
            need(payoff / g.total <= mass * (a - density * mass), "centroid defense pointwise bound failed")
    stats["defense_maximum"] = maximum
    return stats


def fixtures():
    triangle = [(0, 1), (1, 2), (2, 0)]
    yield "zero", Graph([0, 0], [(0, 1)]), "zero"
    yield "zero_singleton", Graph([0], []), "zero"
    yield "atomic", Graph([3, 0, 0], [(0, 1), (1, 2)]), "centroid-atomic"
    yield "atomic_singleton", Graph([1], []), "centroid-atomic"
    yield "centroid_half", Graph([1, 1], [(0, 1)]), "centroid-large"
    yield "centroid_large", Graph([40, 30, 20, 10], [(0, i) for i in range(1, 4)]), "centroid-large"
    yield "centroid_large_boundary", Graph([52, 24, 12, 12], [(0, i) for i in range(1, 4)]), "centroid-large"
    yield "centroid_balanced", Graph([60, 20, 20], [(0, 1), (0, 2)]), "centroid-balanced"
    yield "centroid_balance_boundary", Graph([58, 22, 20], [(0, 1), (0, 2)]), "centroid-balanced"
    yield "centroid_many_components", Graph([0] + [1] * 8, [(0, i) for i in range(1, 9)]), "centroid-balanced"
    yield "centroid_skew", Graph([70, 20, 10, 0], [(0, i) for i in range(1, 4)]), "centroid-skew"
    yield "centroid_skew_near_boundary", Graph([661, 239, 100], [(0, 1), (0, 2)]), "centroid-skew"
    yield "centroid_skew_small", Graph([999, 1, 0], [(0, 1), (0, 2)]), "centroid-skew"
    yield "half", Graph([1] * 4, [(0, 1), (1, 2), (2, 3), (3, 0)]), "half"
    yield "local_expansion", Graph([1] * 5, [(i, (i + 1) % 5) for i in range(5)]), "uniform"
    yield "local_expansion_half", Graph([1] * 6, [(i, (i + 1) % 6) for i in range(6)]), "half"
    yield "select_B", Graph([9, 8, 7, 6], [(a, b) for a in range(4) for b in range(a + 1, 4)]), "uniform"
    yield "cardinality_ties", Graph([1, 1, 1, 0, 0, 0],
                                    triangle + [(1, 3), (2, 4), (2, 5)]), "gates"
    yield "uniform", Graph(["1.3", 1, ".7"], triangle), "uniform"
    yield "mixed", Graph(["1.05", 1, ".95"], triangle), "mixed"
    yield "mixed_zero_theta", Graph(["1.11", 1, ".89"], triangle), "mixed"
    yield "mixed_lower_boundary", Graph(["1.006", 1, ".994"], triangle), "mixed"
    yield "uniform_boundary", Graph(["1.125", 1, ".875"], triangle), "uniform"
    yield "root_gates", Graph([1, 1, 1], triangle), "gates"
    yield "gate_threshold", Graph([0, 1, 1, ".65", ".35"],
                                  triangle + [(0, 3), (0, 4), (3, 4)]), "gates"
    yield "gate_deep", Graph([0, 1, 1, 0, 1], triangle + [(0, 3), (3, 4)]), "gates"
    block4 = triangle + [(0, 3), (1, 3), (2, 3)]
    yield "all_gate_rows", Graph([0, 0, 0, ".003", ".999", ".999", ".999"],
                                 block4 + [(0, 4), (1, 5), (2, 6)]), "gates"
    yield "zero_expansion", Graph([0, 0, 0, 0, 1, 1, 1],
                                 block4 + [(0, 4), (1, 5), (2, 6)]), "gates"
    overlap = Graph([0, 0, 0, F(1, 3), F(1, 3), F(1, 3), 1, 1],
                    triangle + [(0, 3), (0, 4), (0, 5), (3, 4), (4, 5), (5, 3), (1, 6), (2, 7)])
    yield "overlap", overlap, "overlap"
    yield "overlap_one_root_large", Graph([0, 0, 0, F(1, 3), F(1, 3), F(1, 3), ".999", ".998", ".003", 0, 0],
                                         overlap.edges + ((0, 8), (1, 8), (8, 9), (8, 10))), "overlap"
    yield "overlap_imbalanced", Graph([0, 0, 0, F(1005999, 3000000), F(1005999, 3000000),
                                       F(1005999, 3000000), F(997001, 1000000), F(997, 1000)],
                                      overlap.edges), "overlap"
    for target, split_mass, second, third in ((1, F(1), F(1003, 1000), F(997, 1000)),
                                              (2, F(997, 1000), F(1002, 1000), F(1001, 1000))):
        yield "overlap_index_" + str(target), Graph([0, 0, 0] + [split_mass / 3] * 3 + [second, third],
                                                   overlap.edges), "overlap"
    yield "overlap_transfers", Graph([0, 0, 0, 0, ".2", ".05", ".05", ".25", ".2", ".25", 1, 1],
                                     triangle + [(0, 3), (3, 4), (3, 5), (3, 6), (3, 7),
                                                 (4, 5), (5, 6), (6, 7), (4, 8), (7, 9), (1, 10), (2, 11)]), "overlap"
    yield "nonadjacent_roots", Graph([".9", ".8", ".6", ".4", ".3"],
                                    [(a, b) for a in (0, 1) for b in (2, 3, 4)]), "half"


def self_test(suite="all"):
    branches, gate_rows, centroid_rows, overlap_rows = Counter(), Counter(), Counter(), Counter()
    fixture_report = []
    totals = Counter()
    for name, graph, expected in (fixtures() if suite in ("all", "fixtures") else ()):
        answer = solve(graph)
        need(answer.branch == expected, "fixture branch mismatch: " + name)
        stats = check_solution(graph, answer, exhaustive=True)
        branches[answer.branch] += 1
        gate_rows.update(stats["gate_rows"])
        centroid_rows.update(stats["centroid_rows"])
        overlap_rows.update(stats["overlap_rows"])
        totals["fixture_graphs"] += 1
        totals["fixture_connected_regions"] += stats["connected_regions"]
        details = answer.details
        if answer.branch.startswith("centroid-") and answer.branch != "centroid-atomic":
            need(len(answer.attack) <= 3, "centroid uses more than three regions")
            need(len(answer.attack) == (3 if answer.branch == "centroid-balanced" else 2), "centroid support mismatch")
        if name == "centroid_large_boundary":
            need(details["a"] == F(6, 25), "centroid large boundary absent")
        if name == "centroid_balance_boundary":
            need(details["b"] == F(10, 11) * details["a"], "centroid balance boundary absent")
        if name == "cardinality_ties":
            need(details["s"] == 2 and details["t"] == 1, "one of the two cardinality tie breaks failed")
            need(set(details["s_mass_ties"]) == {0, 1, 2} and set(details["t_mass_ties"]) == {0, 1},
                 "cardinality fixture lacks mass ties")
        if name == "local_expansion":
            need(len(details["expansions"]) == 2 and details["d"] == F(6, 5), "local expansion absent")
        if name == "local_expansion_half":
            need(len(details["expansions"]) == 2 and details["d"] == F(3, 2), "iterated exact half absent")
        if name == "select_B":
            need(details["selected_side"] == "B" and details["d"] == F(7, 5), "larger B side absent")
        if name == "zero_expansion":
            first = details["expansions"][0]
            need(graph.mass(first["K"]) == 0 and first["a"] == 3, "zero-mass expansion absent")
            sizes = [size for _, size in first["candidate_sizes"]]
            need(max(sizes) > min(sizes), "maximal B choice not exercised")
        if name == "mixed":
            need(0 < details["theta"] < 1 and details["e"] > 0, "nonzero mixture not exercised")
        if name == "mixed_zero_theta":
            need(details["theta"] == 0, "zero-mixture branch not exercised")
        if name.startswith("overlap"):
            need(len(answer.attack) == 4 and max(details["load"]) == 2, "four-region overlap not exercised")
            need(any(details["load"][v] == 2 and graph.weights[v] > 0 for v in range(graph.n)), "overlap has no reward")
            need(details["density"] == F(2, 7) and details["root_atom"] == F(1, 21), "fixed defense absent")
            need(details["payoff_caps"] == {"small": F(627241, 875000),
                                          "one_root_large": F(221696, 328125),
                                          "two_roots_large": F(361, 504)}, "fixed defense caps changed")
        if name.startswith("overlap_index_"):
            need(details["split_index"] == int(name[-1]), "later split branch absent")
        if name == "overlap_one_root_large":
            need(stats["overlap_rows"]["one_root_large"] > 0, "large single-root defense case absent")
        if name == "gate_threshold":
            need(any(result["missed_mass_if_root_reachable"] == F(13, 20)
                     for result in details["rooted_outcomes"]), "inclusive .65 gate threshold absent")
        if name == "overlap_transfers":
            split = details["rooted_outcomes"][details["split_index"]]
            need(len(split["remainder"]) > 1 and len(split["transfers"]) >= 3, "nontrivial remainder or iterated transfer branch absent")
            need(any(len(t["piece"]) > 1 for t in split["transfers"]), "composite E_a transfer absent")
        if name == "nonadjacent_roots":
            need(details["t"] not in graph.adj[details["s"]] and details["d"] == F(3, 2),
                 "nonadjacent local-expansion roots absent")
        fixture_report.append({"name": name, "n": graph.n, "branch": answer.branch,
                               "lower": answer.lower_bound, "upper": answer.upper_bound,
                               "defense_maximum": stats["defense_maximum"],
                               "connected_regions": stats["connected_regions"],
                               **({"theta": details["theta"]} if "theta" in details else {})})
    if suite in ("all", "fixtures"):
        need(len(gate_rows) == 8, "not every gate-table row was exercised")
        need(len(centroid_rows) == 5, "not every centroid defense row was exercised")
        need(set(overlap_rows) == {"small", "one_root_large", "two_roots_large"}, "missing overlap defense row")
        need(set(branches) == {"zero", "centroid-atomic", "centroid-large", "centroid-balanced", "centroid-skew",
                               "half", "uniform", "mixed", "gates", "overlap"},
             "missing main branch")
    # All labeled simple connected graphs on at most four vertices, with every
    # binary weight vector, including the zero vector.  Nothing larger is exhaustive.
    graph_counts = Counter()
    for n in (range(1, 5) if suite in ("all", "exhaustive") else ()):
        possible = [(a, b) for a in range(n) for b in range(a + 1, n)]
        for mask in range(1 << len(possible)):
            edges = [edge for i, edge in enumerate(possible) if mask & (1 << i)]
            try:
                unweighted = Graph([1] * n, edges)
            except VerificationError:
                continue
            graph_counts[n] += 1
            for weights in product((0, 1), repeat=n):
                graph = Graph(weights, unweighted.edges)
                answer = solve(graph)
                stats = check_solution(graph, answer, exhaustive=True)
                totals["exhaustive_weighted_graphs"] += 1
                totals["exhaustive_connected_regions"] += stats["connected_regions"]
    if suite in ("all", "exhaustive"):
        need(dict(graph_counts) == {1: 1, 2: 1, 3: 4, 4: 38}, "connected graph enumeration incomplete")
        need(totals["exhaustive_weighted_graphs"] == 646, "binary weighted enumeration incomplete")
    # Scaling preserves probabilities and rescales both payoff bounds.
    for name, graph, _ in (fixtures() if suite in ("all", "api") else ()):
        first = solve(graph)
        for factor in (F(17, 19), F(1, 10**30), F(10**30)):
            scaled = Graph([w * factor for w in graph.weights], graph.edges)
            second = solve(scaled)
            need(first.attack == second.attack and first.defense == second.defense, "scale invariance failed")
            need(second.lower_bound == first.lower_bound * factor and
                 second.upper_bound == first.upper_bound * factor, "bound scaling failed")
            totals["scaling_pairs"] += 1
    rejected = 0
    invalid = [([], []), ([-1], []), ([.5], []), ([1, 1], []), ([1], [(0, 1)]), (["1/0"], [])]
    for weights, edges in (invalid if suite in ("all", "api") else ()):
        try:
            Graph(weights, edges)
        except VerificationError:
            rejected += 1
    if suite in ("all", "api"):
        need(rejected == 6, "invalid input was accepted")
        duplicate = Graph([1, 1], [(0, 1), (1, 0), (0, 0)])
        need(solve(duplicate).lower_bound == F(1, 2), "loop/parallel normalization failed")
    if suite in ("all", "api"):
        graph = Graph([1] * 3, [(0, 1), (1, 2)])
        bad_attacks = [(), (Play(frozenset(), F(1)),), (Play(frozenset((0, 2)), F(1)),),
                       tuple(Play(graph.vertices, F(1, 5)) for _ in range(5)),
                       tuple(Play(graph.vertices, F(1, 3)) for _ in range(3)),
                       (Play(frozenset((0,)), F(1, 2)),), (Play(frozenset((0,)), 1.0),)]
        for attack in bad_attacks:
            try:
                attack_value(graph, attack)
            except VerificationError:
                totals["invalid_attacks_rejected"] += 1
        need(totals["invalid_attacks_rejected"] == len(bad_attacks), "invalid attack was accepted")
    return {"status": "passed", "suite": suite, "totals": dict(totals), "simple_connected_graphs_by_n": dict(graph_counts),
            "fixture_branches": dict(branches), "gate_row_counts": dict(gate_rows),
            "centroid_row_counts": dict(centroid_rows), "overlap_row_counts": dict(overlap_rows),
            "invalid_inputs_rejected": rejected, "fixtures": fixture_report}


def jsonable(value):
    if isinstance(value, Fraction):
        return str(value)
    if isinstance(value, (set, frozenset)):
        return sorted(value)
    if isinstance(value, (tuple, list)):
        return [jsonable(v) for v in value]
    if isinstance(value, dict):
        return {str(k) if not isinstance(k, frozenset) else ",".join(map(str, sorted(k))): jsonable(v)
                for k, v in value.items()}
    return value


def solution_json(answer):
    return {"branch": answer.branch, "attack": [{"region": sorted(p.region), "probability": str(p.probability)}
                                                for p in answer.attack],
            "defense": jsonable(answer.defense), "lower_bound": str(answer.lower_bound),
            "upper_bound": str(answer.upper_bound), "details": jsonable(answer.details)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", help="JSON graph file, or - for standard input")
    parser.add_argument("--self-test", action="store_true", help="bounded small-graph checks (default with no input)")
    parser.add_argument("--suite", choices=("all", "fixtures", "exhaustive", "api"), default="all",
                        help="split self-tests into smaller independent checks")
    parser.add_argument("--exhaustive", action="store_true", help="also check every connected region (n <= 12)")
    args = parser.parse_args()
    try:
        if args.self_test or args.input is None:
            need(args.input is None and not args.exhaustive, "self-test takes no input or exhaustive flag")
            result = jsonable(self_test(args.suite))
        else:
            need(args.suite == "all", "--suite requires --self-test")
            if args.input == "-":
                data = json.load(sys.stdin)
            else:
                with open(args.input, encoding="utf-8") as stream:
                    data = json.load(stream)
            need(isinstance(data, dict), "input must be a JSON object")
            graph = Graph(data["weights"], data["edges"])
            answer = solve(graph)
            result = solution_json(answer)
            if args.exhaustive:
                result["exhaustive_check"] = jsonable(check_solution(graph, answer, exhaustive=True))
        print(json.dumps(result, indent=2, sort_keys=True))
    except (ValueError, KeyError, TypeError, OSError) as exc:
        print("verification failed: " + str(exc), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
