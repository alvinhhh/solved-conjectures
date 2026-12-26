#!/usr/bin/env python3
"""Finite exact checks for a degree-three project-submission construction.

Python 3.10+, standard library only. Run ``python3 -B unit.py`` (also under
``-O``). The script builds priority-ordered, unit-cost ballot graphs, runs
sequential Phragmen and cost-utility MES without completion using Fractions,
and checks small local gadgets and deterministic game profiles.

Scope: finite regression checks, not a proof of the general reduction and not
an exhaustive search over all submission profiles or all Nash deviations.
No input files, network access, or third-party packages are used.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from heapq import heapify, heappop, heappush
from itertools import product
from random import Random


class VerificationError(RuntimeError):
    """A check failed; these checks remain enabled with python -O."""


CHECKS = 0
ELECTIONS = 0
ZERO, HALF, ONE = Q(0), Q(1, 2), Q(1)


def check(condition: bool, message: str) -> None:
    global CHECKS
    CHECKS += 1
    if not condition:
        raise VerificationError(message)


@dataclass(frozen=True)
class Edge:
    u: int
    v: int
    owner: str
    kind: str


@dataclass(frozen=True)
class Graph:
    voters: int
    edges: tuple[Edge, ...]  # The tuple order is the fixed priority order.

    def validate(self, degree_bound: int = 3) -> None:
        degrees = [0] * self.voters
        pairs: set[tuple[int, int]] = set()
        for e in self.edges:
            check(0 <= e.u < self.voters and 0 <= e.v < self.voters,
                  "supporter outside voter set")
            check(e.u != e.v, "project must have two distinct supporters")
            check(e.owner in ("E", "A"), "unknown project owner")
            pair = tuple(sorted((e.u, e.v)))
            check(pair not in pairs, "duplicate supporter pair")
            pairs.add(pair)
            degrees[e.u] += 1
            degrees[e.v] += 1
        check(max(degrees, default=0) <= degree_bound,
              f"maximum voter degree exceeds {degree_bound}")


class Builder:
    def __init__(self) -> None:
        self.voters = 0
        self.edges: list[Edge] = []

    def vertex(self) -> int:
        result = self.voters
        self.voters += 1
        return result

    def edge(self, u: int, v: int, owner: str, kind: str) -> int:
        result = len(self.edges)
        self.edges.append(Edge(u, v, owner, kind))
        return result

    def graph(self, even: bool = False) -> Graph:
        n = self.voters + int(even and self.voters % 2 == 1)
        return Graph(n, tuple(self.edges))


@dataclass(frozen=True)
class Outcome:
    winners: tuple[int, ...]
    prices: tuple[Q, ...]  # Times for Phragmen, price parameters for MES.


def scan(g: Graph, submitted: set[int]) -> tuple[tuple[int, ...], set[int]]:
    used = bytearray(g.voters)
    winners: list[int] = []
    for i in sorted(submitted):
        e = g.edges[i]
        if not used[e.u] and not used[e.v]:
            winners.append(i)
            used[e.u] = used[e.v] = 1
    return tuple(winners), {v for v, occupied in enumerate(used) if not occupied}


def phragmen(g: Graph, submitted: set[int], budget: int) -> Outcome:
    """Exact continuous account accumulation, including later purchases.

    A project's next purchase time is (1 + reset[u] + reset[v]) / 2.
    The heap contains possibly stale entries; recomputing the time rejects
    them. Updates affect only projects incident to a reset voter.
    """
    global ELECTIONS
    ELECTIONS += 1
    used = bytearray(g.voters)
    winners: list[int] = []
    # Every project initially has price 1/2. Process this entire tied round
    # directly, then use the event heap for any genuinely later purchases.
    for i in sorted(submitted):
        if len(winners) == budget:
            return Outcome(tuple(winners), (HALF,) * len(winners))
        e = g.edges[i]
        if not used[e.u] and not used[e.v]:
            winners.append(i)
            used[e.u] = used[e.v] = 1
    times = [HALF] * len(winners)
    if len(winners) == budget:
        return Outcome(tuple(winners), tuple(times))
    reset = [HALF if occupied else ZERO for occupied in used]
    incident: list[list[int]] = [[] for _ in range(g.voters)]
    pending = submitted - set(winners)
    for i in pending:
        e = g.edges[i]
        incident[e.u].append(i)
        incident[e.v].append(i)
    next_times = {i: (1 + reset[g.edges[i].u] + reset[g.edges[i].v]) / 2 for i in pending}
    queue = [(time, i) for i, time in next_times.items()]
    heapify(queue)
    while queue and len(winners) < budget:
        time, i = heappop(queue)
        if i not in pending:
            continue
        e = g.edges[i]
        if time != next_times[i]:
            continue
        pending.remove(i)
        winners.append(i)
        times.append(time)
        reset[e.u] = reset[e.v] = time
        for j in set(incident[e.u] + incident[e.v]):
            if j in pending:
                f = g.edges[j]
                next_times[j] = (1 + reset[f.u] + reset[f.v]) / 2
                heappush(queue, (next_times[j], j))
    return Outcome(tuple(winners), tuple(times))


def mes(g: Graph, submitted: set[int], budget: int) -> Outcome:
    """Exact cost-utility MES, unit cost and unit approval utility.

    Choose the affordable project with least price q, breaking ties by
    priority. Each supporter pays min(balance, q). Stop on unaffordability;
    there is no completion phase. The two-supporter formula below is the
    exact water-filling solution, including saturation of a poor supporter.
    """
    global ELECTIONS
    ELECTIONS += 1
    if 2 * budget == g.voters:
        # Exact half-unit balances: a voter has either one half-unit or zero.
        # An affordable project needs both half-units and has q = 1/2.
        # No unaffordable project can become affordable as balances decrease.
        credits = bytearray([1]) * g.voters
        winners = []
        for i in sorted(submitted):
            e = g.edges[i]
            if credits[e.u] + credits[e.v] == 2:
                credits[e.u] = credits[e.v] = 0
                winners.append(i)
        return Outcome(tuple(winners), (HALF,) * len(winners))
    balances = [Q(budget, g.voters)] * g.voters
    pending = set(submitted)
    incident: list[list[int]] = [[] for _ in range(g.voters)]
    queue: list[tuple[Q, int]] = []

    def offer(i: int) -> Q | None:
        e = g.edges[i]
        low, high = sorted((balances[e.u], balances[e.v]))
        if low >= HALF:
            return HALF
        if low == ZERO:
            return ONE if high >= ONE else None
        price = 1 - low
        return price if high >= price else None

    for i in sorted(submitted):
        e = g.edges[i]
        incident[e.u].append(i)
        incident[e.v].append(i)
        price = offer(i)
        if price is not None:
            heappush(queue, (price, i))
    winners: list[int] = []
    prices: list[Q] = []
    while queue and len(winners) < budget:
        price, i = heappop(queue)
        if i not in pending or price != offer(i):
            continue
        e = g.edges[i]
        pay_u, pay_v = min(balances[e.u], price), min(balances[e.v], price)
        check(pay_u + pay_v == 1, "MES payment does not equal unit cost")
        balances[e.u] = ZERO if balances[e.u] == pay_u else balances[e.u] - pay_u
        balances[e.v] = ZERO if balances[e.v] == pay_v else balances[e.v] - pay_v
        pending.remove(i)
        winners.append(i)
        prices.append(price)
        for j in set(incident[e.u] + incident[e.v]):
            if j in pending:
                price = offer(j)
                if price is not None:
                    heappush(queue, (price, j))
    return Outcome(tuple(winners), tuple(prices))


def phragmen_reference(g: Graph, submitted: set[int], budget: int) -> Outcome:
    """Small, direct implementation for checking the heap implementation."""
    reset = [Q(0)] * g.voters
    pending = set(submitted)
    winners: list[int] = []
    times: list[Q] = []
    while pending and len(winners) < budget:
        time, i = min(((1 + reset[g.edges[j].u] + reset[g.edges[j].v]) / 2, j)
                      for j in pending)
        e = g.edges[i]
        reset[e.u] = reset[e.v] = time
        winners.append(i)
        times.append(time)
        pending.remove(i)
    return Outcome(tuple(winners), tuple(times))


def mes_reference(g: Graph, submitted: set[int], budget: int) -> Outcome:
    """Direct water filling, independent of the optimized MES implementation."""
    balances = [Q(budget, g.voters)] * g.voters
    pending = set(submitted)
    winners: list[int] = []
    prices: list[Q] = []
    while pending:
        offers = []
        for i in pending:
            e = g.edges[i]
            payers = sorted((balances[e.u], balances[e.v]))
            if sum(payers) < 1:
                continue
            residual, remaining = ONE, 2
            for balance in payers:
                price = residual / remaining
                if price <= balance:
                    offers.append((price, i))
                    break
                residual -= balance
                remaining -= 1
        if not offers:
            break
        price, i = min(offers)
        e = g.edges[i]
        for voter in (e.u, e.v):
            balances[voter] -= min(price, balances[voter])
        pending.remove(i)
        winners.append(i)
        prices.append(price)
    return Outcome(tuple(winners), tuple(prices))


Literal = tuple[str, bool]


@dataclass(frozen=True)
class Formula:
    label: str
    outer: tuple[str, ...]
    inner: tuple[str, ...]
    clauses: tuple[tuple[Literal, ...], ...]

    def satisfies(self, assignment: dict[str, int]) -> bool:
        return all(any(bool(assignment[u]) == sign for u, sign in clause)
                   for clause in self.clauses)


@dataclass(frozen=True)
class Variable:
    name: str
    owner: str
    domain: int


@dataclass(frozen=True)
class Relay:
    source: int
    output: int
    first: int
    second: int
    stage: str


@dataclass(frozen=True)
class Test:
    edge: int
    selector: str
    value: int
    ordinary: str
    ordinary_value: int


@dataclass
class Construction:
    formula: Formula
    rule: str
    graph: Graph
    variables: tuple[Variable, ...]
    clauses: tuple[tuple[Literal, ...], ...]
    copies: dict[str, str]
    choices: dict[str, tuple[int, ...]]
    defaults: tuple[int, ...]
    tests: tuple[Test, ...]
    relays: tuple[Relay, ...]
    merges: tuple[tuple[int, int, int], ...]
    pool: tuple[int, ...]
    first_pool: tuple[int, ...]
    selectors: tuple[str, ...]
    leaves: tuple[int, ...]
    roots: tuple[int, ...]
    listed: tuple[int, ...]
    links: tuple[int, ...]
    baseline: tuple[int, ...]
    shifted: tuple[int, ...]
    reserve: int | None
    budget: int

    @property
    def a(self) -> int:
        return sum(v.owner == "E" for v in self.variables)

    @property
    def b(self) -> int:
        return len(self.variables) - self.a

    @property
    def h(self) -> int:
        return len(self.relays)

    @property
    def r(self) -> int:
        return len(self.merges)

    @property
    def s(self) -> int:
        return len(self.selectors)

    @property
    def k(self) -> int:
        return len(self.baseline)

    def owned(self, owner: str) -> set[int]:
        return {i for i, e in enumerate(self.graph.edges) if e.owner == owner}

    def choice_set(self, values: dict[str, int], owner: str) -> set[int]:
        return {self.choices[v.name][values[v.name]]
                for v in self.variables if v.owner == owner}

    def represented(self, submitted: set[int], owner: str) -> dict[str, int]:
        result = {}
        for v in self.variables:
            if v.owner == owner:
                present = [d for d, edge in enumerate(self.choices[v.name])
                           if edge in submitted]
                if present:
                    result[v.name] = min(present)
        return result

    def outcome(self, outer: set[int], inner: set[int]) -> Outcome:
        check(bool(outer) and outer <= self.owned("E"), "invalid outer strategy")
        check(bool(inner) and inner <= self.owned("A"), "invalid inner strategy")
        rule = phragmen if self.rule == "phragmen" else mes
        return rule(self.graph, outer | inner, self.budget)

    def payoff(self, outer: set[int], inner: set[int]) -> tuple[int, int]:
        result = self.outcome(outer, inner)
        e = sum(self.graph.edges[i].owner == "E" for i in result.winners)
        return e, len(result.winners) - e

    def valid_completion(self, outer: dict[str, int]) -> dict[str, int] | None:
        for bits in product((0, 1), repeat=len(self.formula.inner)):
            original = {u: outer["original:" + u] for u in self.formula.outer}
            original.update(zip(self.formula.inner, bits))
            if not self.formula.satisfies(original):
                continue
            values = {v.name: 0 for v in self.variables}
            values.update(outer)
            values.update({"original:" + u: d for u, d in original.items()})
            for copy, source in self.copies.items():
                values[copy] = values[source]
            values["guard-t"] = outer["guard-z"]
            for j, clause in enumerate(self.clauses):
                values[f"selector:{j}"] = next(
                    i for i, (u, sign) in enumerate(clause)
                    if bool(values[u]) == sign)
            check(all(not (values[t.selector] == t.value and
                           values[t.ordinary] == t.ordinary_value)
                      for t in self.tests), "completion violates a forbidden pair")
            return values
        return None


def build(formula: Formula, rule: str, parity_variable: bool = False) -> Construction:
    check(rule in ("phragmen", "mes"), "unknown election rule")
    original_clauses = tuple(tuple(("original:" + u, sign) for u, sign in clause)
                             for clause in formula.clauses)
    variables = [Variable("original:" + u, "E", 2) for u in formula.outer]
    variables += [Variable("original:" + u, "A", 2) for u in formula.inner]
    if not original_clauses:
        variables.append(Variable("padding", "A", 2))
        original_clauses = ((("padding", True), ("padding", False),
                             ("padding", True)),)
    occurrence: dict[str, list[str]] = {}
    copies: dict[str, str] = {}
    clauses: list[tuple[Literal, ...]] = []
    for clause in original_clauses:
        check(len(clause) == 3, "source clause must have three literal positions")
        new_clause = []
        for source, sign in clause:
            name = f"copy:{len(copies)}"
            copies[name] = source
            occurrence.setdefault(source, []).append(name)
            variables.append(Variable(name, "A", 2))
            new_clause.append((name, sign))
        clauses.append(tuple(new_clause))
    for source, occurrences in occurrence.items():
        cycle = [source, *occurrences, source]
        clauses.extend(((u, False), (v, True)) for u, v in zip(cycle, cycle[1:]))
    variables.append(Variable("guard-z", "E", 2))
    selectors = ["guard-t"] + [f"selector:{i}" for i in range(len(clauses))]
    variables.append(Variable("guard-t", "A", 2))
    variables += [Variable(f"selector:{i}", "A", len(clause))
                  for i, clause in enumerate(clauses)]
    if parity_variable:
        variables.append(Variable("parity", "A", 2))
    b = Builder()
    triples: dict[str, tuple[int, ...]] = {}
    choices: dict[str, tuple[int, ...]] = {}
    for v in variables:
        triple = tuple(b.vertex() for _ in range(3))
        triples[v.name] = triple
        choices[v.name] = tuple(b.edge(*[triple[j] for j in range(3) if j != d],
                                     v.owner, "choice") for d in range(v.domain))
    defaults = tuple(b.edge(triples[v.name][0], triples[v.name][1], "A", "default")
                     for v in variables if v.owner == "E")
    relays: list[Relay] = []

    def relay(source: int, stage: str) -> int:
        output, center = b.vertex(), b.vertex()
        owner = "E" if rule == "phragmen" else "A"
        first = b.edge(source, center, owner, "relay")
        second = b.edge(output, center, owner, "relay")
        relays.append(Relay(source, output, first, second, stage))
        return output

    forbidden = [("guard-t", d, "guard-z", 1 - d) for d in range(2)]
    forbidden += [(f"selector:{j}", i, u, int(not sign))
                  for j, clause in enumerate(clauses)
                  for i, (u, sign) in enumerate(clause)]
    endpoints = {}
    for selector, value, _, _ in forbidden:
        source = triples[selector][value]
        endpoints[selector, value] = source if selector == "guard-t" else relay(source, "pretest")
    tests = tuple(Test(b.edge(endpoints[v, i], triples[u][d], "E", "test"),
                       v, i, u, d) for v, i, u, d in forbidden)
    leaves_by_selector: dict[str, list[int]] = {s: [] for s in selectors}
    for selector, value, _, _ in forbidden:
        leaves_by_selector[selector].append(relay(endpoints[selector, value], "output"))
    leaves = tuple(v for selector in selectors for v in leaves_by_selector[selector])
    merges: list[tuple[int, int, int]] = []
    nonroots: list[int] = []
    roots = []

    def merge(u: int, v: int) -> int:
        center, output = b.vertex(), b.vertex()
        merges.append((b.edge(u, center, "E", "merge"),
                       b.edge(v, center, "E", "merge"),
                       b.edge(output, center, "E", "merge")))
        return output

    for selector in selectors:
        values = leaves_by_selector[selector]
        root = merge(values[0], values[1])
        if len(values) == 3:
            nonroots.append(root)
            root = merge(root, values[2])
        roots.append(root)
    pool_voters = [b.vertex() for _ in range(len(selectors) - 1)]
    pool, first_pool, terminals = [], [], []
    for j, root in enumerate(roots):
        if j > 0:
            edge = b.edge(root, pool_voters[j - 1], "E", "pool")
            pool.append(edge)
            first_pool.append(edge)
        terminal = relay(root, "pool") if 0 < j < len(roots) - 1 else root
        terminals.append(terminal)
        if j < len(roots) - 1:
            pool.append(b.edge(terminal, pool_voters[j], "E", "pool"))
    listed = tuple([*leaves, *nonroots, *terminals])
    links, baseline, shifted = [], [], []
    reserve = None
    if rule == "phragmen":
        reserve = b.edge(b.vertex(), b.vertex(), "A", "reserve")
    else:
        q = [b.vertex() for _ in listed]
        c = [b.vertex() for _ in range(len(listed) - 1)]
        links = [b.edge(v, q[i], "A", "bonus") for i, v in enumerate(listed)]
        for i, voter in enumerate(c):
            baseline.append(b.edge(voter, q[i], "A", "bonus"))
            shifted.append(b.edge(voter, q[i + 1], "A", "bonus"))
    graph = b.graph()
    if rule == "mes" and graph.voters % 2:
        check(not parity_variable, "parity adjustment failed")
        return build(formula, rule, True)
    budget = (len(variables) + len(relays) + len(merges) + len(selectors)
              if rule == "phragmen" else graph.voters // 2)
    return Construction(formula, rule, graph, tuple(variables), tuple(clauses), copies,
                        choices, defaults, tests, tuple(relays), tuple(merges),
                        tuple(pool), tuple(first_pool), tuple(selectors), leaves,
                        tuple(roots), listed, tuple(links), tuple(baseline),
                        tuple(shifted), reserve, budget)


def bonus_strategy(c: Construction, outer: set[int], inner_prefix: set[int]) -> set[int]:
    _, free = scan(c.graph, outer | inner_prefix)
    indices = [i for i, v in enumerate(c.listed) if v in free]
    check(bool(indices), "extra bonus witness missing")
    j = indices[0]
    return {c.links[j], *c.baseline[:j], *c.shifted[j:]}


def engine_checks() -> None:
    invalid_graphs = (
        Graph(2, (Edge(0, 0, "E", "invalid"),)),
        Graph(2, (Edge(0, 1, "E", "invalid"), Edge(1, 0, "A", "invalid"))),
        Graph(2, (Edge(0, 2, "E", "invalid"),)),
        Graph(2, (Edge(0, 1, "unknown", "invalid"),)),
        Graph(5, tuple(Edge(0, i, "E", "invalid") for i in range(1, 5))),
    )
    for graph in invalid_graphs:
        try:
            graph.validate()
        except VerificationError:
            pass
        else:
            raise VerificationError("invalid ballot graph was accepted")
    b = Builder()
    vertices = [b.vertex() for _ in range(4)]
    b.edge(vertices[0], vertices[1], "E", "example")
    b.edge(vertices[0], vertices[2], "A", "example")
    g = b.graph()
    check(phragmen(g, {0, 1}, 2) == Outcome((0, 1), (Q(1, 2), Q(3, 4))),
          "Phragmen must include a later purchase")
    check(mes(g, {0, 1}, 2).winners == (0,), "MES must stop without completion")
    check(mes(g, {0, 1}, 3) == Outcome((0, 1), (Q(1, 2), Q(3, 4))),
          "MES must saturate the smaller balance")
    check(phragmen(g, set(), 0).winners == (), "empty Phragmen election")
    check(mes(g, set(), 0).winners == (), "empty MES election")
    rng = Random(4927)
    for _ in range(36):
        builder = Builder()
        nodes = [builder.vertex() for _ in range(6)]
        pairs = [(u, v) for u in nodes for v in nodes if u < v]
        rng.shuffle(pairs)
        degrees = [0] * 6
        for u, v in pairs:
            if degrees[u] < 3 and degrees[v] < 3:
                builder.edge(u, v, "E" if rng.randrange(2) else "A", "example")
                degrees[u] += 1
                degrees[v] += 1
        graph = builder.graph()
        graph.validate()
        submitted = {i for i in range(len(graph.edges)) if rng.randrange(2)}
        budget = rng.randrange(8)
        check(phragmen(graph, submitted, budget) ==
              phragmen_reference(graph, submitted, budget), "Phragmen reference mismatch")
        check(mes(graph, submitted, budget) == mes_reference(graph, submitted, budget),
              "MES general reference mismatch")
        matching, _ = scan(graph, submitted)
        check(mes(graph, submitted, 3).winners == matching, "MES/scan mismatch")
        check(mes(graph, submitted, 3) == mes_reference(graph, submitted, 3),
              "MES half-unit optimization/reference mismatch")
        early = phragmen(graph, submitted, len(submitted))
        check(tuple(i for i, t in zip(early.winners, early.prices) if t == Q(1, 2))
              == matching, "early Phragmen/scan mismatch")


def local_checks() -> dict[str, int]:
    counts = {"relay": 0, "merge": 0, "pool": 0, "bonus": 0}
    for available, mask in product((False, True), range(4)):
        b = Builder()
        source, output, center = [b.vertex() for _ in range(3)]
        blockers = set() if available else {b.edge(source, b.vertex(), "A", "blocker")}
        first = b.edge(source, center, "E", "relay")
        second = b.edge(output, center, "E", "relay")
        g = b.graph(even=True)
        g.validate()
        sub = blockers | {edge for j, edge in enumerate((first, second)) if mask >> j & 1}
        winners, free = scan(g, sub)
        buys = sum(i in winners for i in (first, second))
        check(buys <= 1, "relay bought twice")
        if mask == 3:
            check(buys == 1 and (output in free) == available, "faithful relay")
        if buys == 1:
            check(output not in free or available, "relay created availability")
        check(mes(g, sub, g.voters // 2).winners == winners, "relay MES")
        check(phragmen(g, sub, len(winners)).winners == winners, "relay Phragmen")
        counts["relay"] += 1
    for availability in product((False, True), repeat=2):
        for mask in range(8):
            b = Builder()
            u, v, center, output = [b.vertex() for _ in range(4)]
            blockers = {b.edge(node, b.vertex(), "A", "blocker")
                        for node, free in zip((u, v), availability) if not free}
            edges = [b.edge(node, center, "E", "merge") for node in (u, v, output)]
            g = b.graph(even=True)
            g.validate()
            sub = blockers | {edge for j, edge in enumerate(edges) if mask >> j & 1}
            winners, free = scan(g, sub)
            check(sum(i in winners for i in edges) <= 1, "merge bought twice")
            if mask == 7:
                check(sum(i in winners for i in edges) == 1 and
                      (output in free) == any(availability), "faithful merge")
                if sum(availability) <= 1:
                    check(u not in free and v not in free, "merge left an input free")
            check(mes(g, sub, g.voters // 2).winners == winners, "merge MES")
            check(phragmen(g, sub, len(winners)).winners == winners, "merge Phragmen")
            counts["merge"] += 1
    for size in range(2, 6):
        for availability in product((False, True), repeat=size):
            b = Builder()
            roots = [b.vertex() for _ in range(size)]
            blockers = {b.edge(v, b.vertex(), "A", "blocker")
                        for v, free in zip(roots, availability) if not free}
            pool = [b.vertex() for _ in range(size - 1)]
            pool_edges, relays, terminals = [], [], []
            for j, root in enumerate(roots):
                if j:
                    pool_edges.append(b.edge(root, pool[j - 1], "E", "pool"))
                terminal = root
                if 0 < j < size - 1:
                    terminal, center = b.vertex(), b.vertex()
                    relays.append((b.edge(root, center, "A", "relay"),
                                   b.edge(terminal, center, "A", "relay")))
                terminals.append(terminal)
                if j < size - 1:
                    pool_edges.append(b.edge(terminal, pool[j], "E", "pool"))
            g = b.graph(even=True)
            g.validate()
            for masks in product((1, 2, 3), repeat=len(relays)):
                sub = blockers | set(pool_edges)
                for edges, mask in zip(relays, masks):
                    sub.update(edge for j, edge in enumerate(edges) if mask >> j & 1)
                winners, free = scan(g, sub)
                bought = set(winners)
                faithful = all(mask == 3 for mask in masks)
                if faithful:
                    check(len(bought.intersection(pool_edges)) == min(sum(availability), size - 1),
                          "path pool matching count")
                    check(mes(g, sub, g.voters // 2).winners == winners, "pool MES/scan")
                    check(phragmen(g, sub, len(winners)).winners == winners, "pool Phragmen/scan")
                if all(len(bought.intersection(edges)) == 1 for edges in relays):
                    if sum(availability) < size:
                        check(not free.intersection(terminals), "one-sided pool terminal survived")
                counts["pool"] += 1
    for size in range(1, 4):
        for availability in product((False, True), repeat=size):
            b = Builder()
            listed = [b.vertex() for _ in range(size)]
            blockers = {b.edge(v, b.vertex(), "E", "blocker")
                        for v, free in zip(listed, availability) if not free}
            q = [b.vertex() for _ in listed]
            c = [b.vertex() for _ in range(size - 1)]
            links = [b.edge(v, q[i], "A", "bonus") for i, v in enumerate(listed)]
            baseline, shifted = [], []
            for i, v in enumerate(c):
                baseline.append(b.edge(v, q[i], "A", "bonus"))
                shifted.append(b.edge(v, q[i + 1], "A", "bonus"))
            g = b.graph(even=True)
            g.validate()
            bonus = links + baseline + shifted
            maximum = 0
            for mask in range(1 << len(bonus)):
                sub = blockers | {edge for j, edge in enumerate(bonus) if mask >> j & 1}
                winners, _ = scan(g, sub)
                maximum = max(maximum, len(set(winners).intersection(bonus)))
                counts["bonus"] += 1
            check(maximum == size - 1 + int(any(availability)), "bonus optimum")
            check(len(scan(g, blockers | set(baseline))[0]) - len(blockers) == size - 1,
                  "baseline bonus guarantee")
            if any(availability):
                j = availability.index(True)
                witness = {links[j], *baseline[:j], *shifted[j:]}
                check(len(scan(g, blockers | witness)[0]) - len(blockers) == size,
                      "bonus routing witness")
                check(mes(g, blockers | witness, g.voters // 2).winners ==
                      scan(g, blockers | witness)[0], "bonus MES witness")
    return counts


def strategies(c: Construction, owner: str, base: set[int], rng: Random) -> list[set[int]]:
    """Selected deviations, deliberately including omissions and excess choices."""
    owned = c.owned(owner)
    variants = [set(base), owned, {min(owned)}, {max(owned)}]
    choices = {edge for v in c.variables if v.owner == owner for edge in c.choices[v.name]}
    variants.append(choices)
    variants.append(owned - choices)
    for kind in ("test", "merge", "pool", "default"):
        variants.append(base - {i for i in owned if c.graph.edges[i].kind == kind})
    for v in c.variables:
        if v.owner == owner:
            variants.append(base - set(c.choices[v.name]))
            variants.append(base | set(c.choices[v.name]))
    for stage in ("pretest", "output", "pool"):
        candidates = [r for r in c.relays if r.stage == stage and r.first in owned]
        if candidates:
            relay = candidates[0]
            for mask in range(4):
                variant = base - {relay.first, relay.second}
                variant.update(edge for j, edge in enumerate((relay.first, relay.second))
                               if mask >> j & 1)
                variants.append(variant)
    for _ in range(8):
        variants.append({edge for edge in sorted(owned) if rng.randrange(3) != 0})
    for _ in range(3):
        values = {v.name: rng.randrange(v.domain) for v in c.variables if v.owner == owner}
        variants.append((base - choices) | c.choice_set(values, owner))
    return [set(s) for s in dict.fromkeys(frozenset(s) for s in variants if s)]


def yes_checks(c: Construction, outer_values: dict[str, int], rng: Random) -> int:
    all_values = {v.name: 0 for v in c.variables}
    all_values.update(outer_values)
    outer = c.choice_set(all_values, "E") | {
        i for i in c.owned("E") if c.graph.edges[i].kind != "choice"}
    inner = c.choice_set(all_values, "A")
    if c.rule == "phragmen":
        check(c.reserve is not None, "reserve missing")
        inner.add(c.reserve)
        expected = c.a + c.h + c.r + c.s, c.b
    else:
        inner.update(edge for r in c.relays for edge in (r.first, r.second))
        inner.update(c.baseline)
        expected = c.a + c.r + c.s, c.b + c.h + c.k
    check(c.payoff(outer, inner) == expected, f"{c.formula.label}/{c.rule}: yes payoff")
    count = 1
    for deviation in strategies(c, "E", outer, rng):
        check(c.payoff(deviation, inner)[0] <= expected[0],
              f"{c.formula.label}/{c.rule}: sampled outer improvement at yes profile")
        count += 1
    for deviation in strategies(c, "A", inner, rng):
        check(c.payoff(outer, deviation)[1] <= expected[1],
              f"{c.formula.label}/{c.rule}: sampled inner improvement at yes profile")
        count += 1
    return count


def phragmen_no_checks(c: Construction, rng: Random) -> int:
    values = {v.name: 0 for v in c.variables}
    base_outer = c.choice_set(values, "E") | {
        i for i in c.owned("E") if c.graph.edges[i].kind != "choice"}
    base_inner = c.choice_set(values, "A") | set(c.defaults)
    check(c.reserve is not None, "reserve missing")
    base_inner.add(c.reserve)
    count = 0
    for inner in strategies(c, "A", base_inner, rng):
        represented = c.represented(inner, "A")
        values["guard-z"] = 1 - represented.get("guard-t", 1)
        outer = c.choice_set(values, "E") | {
            i for i in c.owned("E") if c.graph.edges[i].kind != "choice"}
        check(c.payoff(outer, inner)[0] >= c.a + c.h + c.r + c.s,
              "Phragmen outer guarantee against omissions")
        count += 1
    for outer in strategies(c, "E", base_outer, rng):
        represented = c.represented(outer, "E")
        full = {v.name: represented.get(v.name, 0) for v in c.variables if v.owner == "E"}
        completion = c.valid_completion(full)
        check(completion is not None, "no instance lacks a valid completion")
        inner = c.choice_set(completion, "A") | set(c.defaults) | {c.reserve}
        result = c.outcome(outer, inner)
        check(sum(c.graph.edges[i].owner == "A" and time == Q(1, 2)
                  for i, time in zip(result.winners, result.prices)) >= c.b + 1,
              "Phragmen inner escape did not win its extra early seat")
        count += 1
    return count


def mes_no_checks(c: Construction, rng: Random) -> tuple[int, dict[str, int]]:
    values = {v.name: 0 for v in c.variables}
    base_outer = c.choice_set(values, "E") | {
        i for i in c.owned("E") if c.graph.edges[i].kind != "choice"}
    count = 0
    coverage = {"winning nonguard tests": 0, "discarding relays": 0,
                "outer omissions": 0, "trimmed relay submissions": 0}
    for outer in strategies(c, "E", base_outer, rng):
        represented = c.represented(outer, "E")
        full = {v.name: represented.get(v.name, 0) for v in c.variables if v.owner == "E"}
        completion = c.valid_completion(full)
        check(completion is not None, "MES no instance lacks completion")
        missing = c.a - len(represented)
        maximum = c.b + missing + c.h + c.k + 1
        assignments = [completion]
        # Deliberately introduce a violated binary-clause selector, and then
        # an inconsistent occurrence copy. With withheld pool/merge edges,
        # some such strategies still attain the inner absolute upper bound.
        for name in (next(v.name for v in c.variables
                          if v.name.startswith("selector:") and v.domain == 2),
                     next(iter(c.copies))):
            changed = dict(completion)
            changed[name] = 1 - changed[name]
            assignments.append(changed)
        prefixes: list[tuple[set[int], bool]] = []
        for assignment in assignments:
            prefix = c.choice_set(assignment, "A") | set(c.defaults)
            prefix.update(edge for relay in c.relays for edge in (relay.first, relay.second))
            won, free = scan(c.graph, outer | prefix)
            if not free.intersection(c.listed):
                check(assignment is not completion, "valid completion has no bonus witness")
                continue
            prefixes.append((prefix, False))
            if assignment is completion:
                # A single output-only relay can discard a genuinely free
                # input while still buying one edge. Test these strategies
                # whenever an extra bonus remains possible afterwards.
                for stage in ("pretest", "output", "pool"):
                    candidates = [relay for relay in c.relays
                                  if relay.stage == stage and relay.first in won]
                    for relay in candidates[:2]:
                        discarded = prefix - {relay.first}
                        _, trial_free = scan(c.graph, outer | discarded)
                        if trial_free.intersection(c.listed):
                            prefixes.append((discarded, True))
                            break
        for prefix, discarding in prefixes:
            inner = prefix | bonus_strategy(c, outer, prefix)
            won, _ = scan(c.graph, outer | inner)
            # Withholding all nonwinning relay edges preserves these outcomes.
            trimmed = inner - {edge for relay in c.relays for edge in (relay.first, relay.second)
                               if edge not in won}
            for fixed_inner in (inner, trimmed):
                count += check_mes_guard_deviation(c, outer, fixed_inner, full, maximum, coverage)
                coverage["discarding relays"] += int(discarding)
                coverage["outer omissions"] += int(missing > 0)
                coverage["trimmed relay submissions"] += int(fixed_inner is trimmed)
    for label, cases in coverage.items():
        check(cases > 0, f"MES coverage missing: {label}")
    return count, coverage


def check_mes_guard_deviation(c: Construction, outer: set[int], fixed_inner: set[int],
                             full: dict[str, int], maximum: int,
                             coverage: dict[str, int]) -> int:
    outcome = c.outcome(outer, fixed_inner)
    check(sum(c.graph.edges[i].owner == "A" for i in outcome.winners) == maximum,
          "MES relay omissions changed the attained upper bound")
    old_winners, _ = scan(c.graph, outer | fixed_inner)
    old_winners = set(old_winners)
    check(all(len(old_winners.intersection((relay.first, relay.second))) == 1
              for relay in c.relays), "maximal inner strategy missed a relay")
    represented = c.represented(outer, "E")
    expected_defaults = {edge for v, edge in zip(
        (v for v in c.variables if v.owner == "E"), c.defaults) if v.name not in represented}
    check(old_winners.intersection(c.defaults) == expected_defaults, "default/omission mismatch")
    post_end = max(relay.second for relay in c.relays if relay.stage == "output") + 1
    _, free = scan(c.graph, {i for i in outer | fixed_inner if i < post_end})
    ell = len(free.intersection(c.leaves))
    r = sum(t.edge in old_winners for t in c.tests)
    coverage["winning nonguard tests"] += int(any(
        t.edge in old_winners and t.selector != "guard-t" for t in c.tests))
    old_payoff = sum(c.graph.edges[i].owner == "E" for i in outcome.winners)
    check(r + ell <= c.s, "MES test/leaf accounting")
    check(old_payoff <= c.a + r + ell + c.r - 1, "MES outer accounting bound")
    new_values = dict(full)
    guard_t = c.represented(fixed_inner, "A")["guard-t"]
    new_values["guard-z"] = 1 - guard_t
    new_outer = c.choice_set(new_values, "E")
    retained = {t.edge for t in c.tests if t.selector != "guard-t" and t.edge in old_winners}
    new_outer.update(retained)
    new_outer.update(t.edge for t in c.tests if t.selector == "guard-t"
                     and t.value == guard_t and t.ordinary_value == new_values["guard-z"])
    new_outer.update(edge for edges in c.merges for edge in edges)
    new_outer.update(c.first_pool)
    new_outcome = c.outcome(new_outer, fixed_inner)
    check(retained <= set(new_outcome.winners), "previously winning test was displaced")
    new_payoff = sum(c.graph.edges[i].owner == "E" for i in new_outcome.winners)
    check(new_payoff >= c.a + r + ell + c.r and new_payoff > old_payoff,
          "MES retained-tests guard deviation is not a strict improvement")
    return 1


def preprocessing_checks(c: Construction) -> None:
    """Exhaust only the small ordinary-variable spaces of these fixtures."""
    ordinary = [v for v in c.variables if v.name not in c.selectors and v.name != "guard-z"]
    for variable in ordinary:
        counts = [sum(u == variable.name and sign == value
                      for clause in c.clauses for u, sign in clause) for value in (False, True)]
        check(max(counts) <= (1 if variable.owner == "E" else 2), "occurrence bound")
    inner = [v.name for v in ordinary if v.owner == "A"]
    check(len(inner) <= 8, "fixture exceeds the finite enumeration limit")
    for bits in product((0, 1), repeat=len(c.formula.outer)):
        source_outer = dict(zip(c.formula.outer, bits))
        source_sat = any(c.formula.satisfies(source_outer | dict(zip(c.formula.inner, values)))
                         for values in product((0, 1), repeat=len(c.formula.inner)))
        target_outer = {"original:" + u: d for u, d in source_outer.items()}
        transformed_sat = False
        for values in product((0, 1), repeat=len(inner)):
            assignment = target_outer | dict(zip(inner, values))
            if all(any(bool(assignment[u]) == sign for u, sign in clause) for clause in c.clauses):
                transformed_sat = True
                break
        check(source_sat == transformed_sat, "occurrence splitting changed satisfiability")


def game_checks() -> tuple[int, list[tuple[str, str, int, int, int]], dict[str, int]]:
    formulas = (
        Formula("outer obstruction", ("x",), (), ((("x", True),) * 3,)),
        Formula("inner contradiction", (), ("y",),
                ((("y", True),) * 3, (("y", False),) * 3)),
        Formula("inner response", ("x",), ("y",),
                ((("x", True), ("y", True), ("y", True)),
                 (("x", False), ("y", False), ("y", False)))),
        Formula("empty conjunction", ("x",), (), ()),
    )
    rng = Random(18181)
    profiles = 0
    dimensions = []
    coverage: dict[str, int] = {}
    for formula in formulas:
        for rule in ("phragmen", "mes"):
            c = build(formula, rule)
            c.graph.validate()
            check(c.s >= 2, "construction needs at least two selectors")
            check(len(set(c.listed)) == len(c.listed), "bonus list contains duplicates")
            check(rule != "mes" or c.graph.voters % 2 == 0, "MES voter parity")
            preprocessing_checks(c)
            yes_assignment = None
            for bits in product((0, 1), repeat=c.a):
                outer_values = dict(zip((v.name for v in c.variables if v.owner == "E"), bits))
                completion = c.valid_completion(outer_values)
                if completion is None:
                    if yes_assignment is None:
                        yes_assignment = outer_values
            expected_yes = formula.label in ("outer obstruction", "inner contradiction")
            check((yes_assignment is not None) == expected_yes, "quantified source classification")
            if yes_assignment is not None:
                profiles += yes_checks(c, yes_assignment, rng)
            elif rule == "phragmen":
                profiles += phragmen_no_checks(c, rng)
            else:
                cases, covered = mes_no_checks(c, rng)
                profiles += cases
                for label, value in covered.items():
                    coverage[label] = coverage.get(label, 0) + value
            dimensions.append((formula.label, rule, c.graph.voters, len(c.graph.edges), c.budget))
    return profiles, dimensions, coverage


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--details", action="store_true", help="print construction sizes")
    args = parser.parse_args()
    try:
        engine_checks()
        counts = local_checks()
        profiles, dimensions, coverage = game_checks()
    except VerificationError as error:
        print(f"FAIL: {error}")
        return 1
    print(f"PASS: {CHECKS} explicit checks; {ELECTIONS} exact elections; "
          f"{profiles} game profiles/deviations.")
    print("Local cases: " + ", ".join(f"{key}={value}" for key, value in counts.items()) + ".")
    print("Finite scope: four quantified formulas, both rules, selected deviations; "
          "not exhaustive equilibrium verification or a proof of the reduction.")
    if args.details:
        for label, rule, voters, projects, budget in dimensions:
            print(f"  {label}; {rule}: voters={voters}, projects={projects}, budget={budget}")
        for label, value in coverage.items():
            print(f"  MES no-instance coverage: {label}={value}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
