#!/usr/bin/env python3
"""Bounded exact checks for binary-utility, singleton-party MES games.

Python 3.10+, standard library only. Run with python3 balancing.py (also -O).
All owners submit exactly one of two projects and value funded own cost.
MES has no completion stage. Tests factor edge choices and local controllers;
they do not enumerate the 2**28 profiles of even a one-clause reduction.
"""

from collections import Counter, defaultdict
from itertools import permutations, product


COUNTS = Counter()


def require(condition, message):
    """Keep every check active under python -O."""
    if not condition:
        raise RuntimeError(message)


class Game:
    """Two (voter, cost) options per owner; project IDs also give priority."""

    def __init__(self, options, capacities):
        self.options = tuple(tuple(pair) for pair in options)
        self.capacities = tuple(capacities)
        require(all(len(pair) == 2 for pair in self.options), "two options")
        require(all(c > 0 for pair in self.options for _, c in pair), "costs")
        self.projects = tuple(p for pair in self.options for p in pair)

    def outcome(self, profile):
        # Direct singleton-party MES: inspect all submitted projects in price
        # order, paying only if the sole supporter can afford the project.
        selected = [2 * i + bit for i, bit in enumerate(profile)]
        balance = list(self.capacities)
        winners = set()
        for pid in sorted(selected, key=lambda p: (self.projects[p][1], p)):
            voter, cost = self.projects[pid]
            if cost <= balance[voter]:
                balance[voter] -= cost
                winners.add(pid)
        payoff = tuple(self.projects[p][1] if p in winners else 0
                       for p in selected)
        return winners, payoff

    def improvements(self, profile):
        _, old = self.outcome(profile)
        improving = []
        for owner in range(len(profile)):
            moved = list(profile)
            moved[owner] ^= 1
            _, new = self.outcome(moved)
            COUNTS["direct unilateral deviations"] += 1
            if new[owner] > old[owner]:
                improving.append(owner)
        return improving


def controller(edge_costs, incoming, core, capacity, priority):
    """Exhaust four core profiles, hence every core replacement, at one voter.

    Edge IDs come first, then X-low, X-high, Y-low, Y-high. Only incoming
    edges are submitted here. The full priority includes absent alternatives.
    """
    k = len(edge_costs)
    costs = tuple(edge_costs) + tuple(core)
    rank = {pid: index for index, pid in enumerate(priority)}
    payoffs = {}
    funded_sets = {}
    for x, y in product((0, 1), repeat=2):
        selected = list(incoming) + [k + x, k + 2 + y]
        paid, funded = 0, set()
        for pid in sorted(selected, key=lambda p: (costs[p], rank[p])):
            if paid + costs[pid] > capacity:
                break
            paid += costs[pid]
            funded.add(pid)
        require(set(incoming) <= funded, "an edge project was rejected")
        payoffs[x, y] = tuple(costs[p] if p in funded else 0
                             for p in (k + x, k + 2 + y))
        funded_sets[x, y] = frozenset(funded)
        COUNTS["local controller profiles"] += 1
    stable = []
    for x, y in payoffs:
        old = payoffs[x, y]
        moves = (payoffs[1 - x, y][0] > old[0],
                 payoffs[x, 1 - y][1] > old[1])
        COUNTS["local unilateral deviations"] += 2
        if not any(moves):
            stable.append((x, y))
    return tuple(stable), funded_sets


def tie_orders(costs):
    groups = defaultdict(list)
    for pid, cost in enumerate(costs):
        groups[cost].append(pid)
    for blocks in product(*(permutations(groups[c]) for c in sorted(groups))):
        yield tuple(pid for block in blocks for pid in block)


def check_controllers():
    # These are all vertex types of the occurrence graph, including D clauses.
    types = ((2, (2, 1, 1)), (1, (1, 1, 1)), (2, (1, 1, 1)))
    for credit, high in ((6, (4, 3, 4)), (8, (5, 4, 6))):
        for target, edges in types:
            core = (3 - target,) + high
            k = len(edges)
            orders = list(tie_orders(edges + core))
            if credit == 6:
                orders = [o for o in orders if o.index(k + 1) < o.index(k + 3)]
            for mask in range(1 << k):
                incoming = tuple(i for i in range(k) if mask >> i & 1)
                load = sum(edges[i] for i in incoming)
                reference = None
                for order in orders:
                    stable, funded = controller(edges, incoming, core, credit, order)
                    if load < target:
                        require(not stable, "underloaded controller is stable")
                    if load == target:
                        require(stable == ((0, 0),), "target controller not unique")
                    if reference is None:
                        reference = (stable, funded)
                    else:
                        require(reference == (stable, funded), "allowed tie changes outcome")
                    COUNTS[f"{credit}-credit local cases with tie order"] += 1
    # Negative control: reversing the prescribed high tie really breaks six.
    edges, core = (1, 1, 1), (2, 4, 3, 4)
    reversed_high = (0, 1, 2, 3, 5, 6, 4)
    stable, _ = controller(edges, (), core, 6, reversed_high)
    require((0, 1) in stable, "six-credit priority negative control missing")
    COUNTS["reversed-priority negative controls"] += 1


def occurrence_graph(formula):
    """Literal +/-j means x_j / not x_j. Return targets and weighted edges."""
    require(all(len(clause) == 3 for clause in formula), "ternary clauses")
    targets, occurrences, by_variable = [], [], defaultdict(list)
    for clause_id, clause in enumerate(formula):
        for literal in clause:
            require(literal != 0, "zero literal")
            p, m = len(targets), len(targets) + 1
            targets.extend((2, 2))
            i = len(occurrences)
            occurrences.append((literal, clause_id, p, m))
            by_variable[abs(literal)].append(i)
    clauses = []
    for _ in formula:
        clauses.append((len(targets), len(targets) + 1))
        targets.extend((1, 2))
    edges, tags = [], []
    for i, (_, _, p, m) in enumerate(occurrences):
        edges.append((p, m, 2))
        tags.append(("heavy", i))
    for indices in by_variable.values():
        for i, following in zip(indices, indices[1:] + indices[:1]):
            edges.append((occurrences[i][3], occurrences[following][2], 1))
            tags.append(("cycle", i))
    for i, (literal, clause_id, p, m) in enumerate(occurrences):
        a, d = clauses[clause_id]
        edges.extend(((p, a if literal > 0 else d, 1),
                      (m, d if literal > 0 else a, 1)))
        tags.extend((("P-clause", i), ("M-clause", i)))
    require(all(u != v for u, v, _ in edges), "edge endpoints coincide")
    require(sum(targets) == sum(w for _, _, w in edges), "load conservation")
    return tuple(targets), tuple(edges), tuple(tags), tuple(occurrences)


def exact_orientations(targets, edges):
    """Exhaust edge orientations, pruning only impossible remaining demands."""
    need, available = list(targets), [0] * len(targets)
    for u, v, weight in edges:
        available[u] += weight
        available[v] += weight
    answer, bits = set(), []

    def visit(index):
        COUNTS["orientation search nodes"] += 1
        if index == len(edges):
            require(not any(need), "unfinished target")
            answer.add(tuple(bits))
            return
        u, v, weight = edges[index]
        available[u] -= weight
        available[v] -= weight
        for bit, endpoint in enumerate((u, v)):
            need[endpoint] -= weight
            if all(0 <= need[z] <= available[z] for z in (u, v)):
                bits.append(bit)
                visit(index + 1)
                bits.pop()
            need[endpoint] += weight
        available[u] += weight
        available[v] += weight

    visit(0)
    return answer


def assignment_orientations(formula, tags, occurrences):
    variables = sorted({abs(literal) for clause in formula for literal in clause})
    answer = set()
    satisfying = 0
    for values in product((False, True), repeat=len(variables)):
        assignment = dict(zip(variables, values))
        COUNTS["truth assignments"] += 1
        if not all(sum(assignment[abs(lit)] == (lit > 0) for lit in clause) == 1
                   for clause in formula):
            continue
        satisfying += 1
        oriented = []
        for kind, i in tags:
            value = assignment[abs(occurrences[i][0])]
            if kind in ("heavy", "cycle"):
                oriented.append(0 if value else 1)
            elif kind == "P-clause":
                oriented.append(1 if value else 0)
            else:
                oriented.append(0 if value else 1)
        answer.add(tuple(oriented))
    require(len(answer) == satisfying, "assignment/orientation map not injective")
    return answer


def reduced_game(targets, edges, credit):
    incident = defaultdict(list)
    for u, v, weight in edges:
        incident[u].append(weight)
        incident[v].append(weight)
    covered_types = {(2, (1, 1, 2)), (1, (1, 1, 1)), (2, (1, 1, 1))}
    require(all((t, tuple(sorted(incident[v]))) in covered_types
                for v, t in enumerate(targets)), "uncovered controller vertex type")
    options = [((u, w), (v, w)) for u, v, w in edges]
    for voter, target in enumerate(targets):
        a = 3 - target
        h, b, d = (4, 3, 4) if credit == 6 else (5, 4, 6)
        # X precedes Y, giving the required six-credit high tie priority.
        options.extend((((voter, a), (voter, h)), ((voter, b), (voter, d))))
    game = Game(options, [credit] * len(targets))
    approvals = Counter(v for pair in options for v, _ in pair)
    require(all(approvals[v] == 7 for v in range(len(targets))), "seven approvals")
    require(all(pair[0] != pair[1] for pair in options), "distinct owner options")
    return game


def check_formulas():
    formulas = set((clause,) for clause in product((1, -1, 2, -2), repeat=3))
    one_variable = tuple(product((1, -1), repeat=3))
    formulas.update((a, b) for a, b in product(one_variable, repeat=2))
    formulas.update((
        ((1, 2, 3),), ((-1, -2, -3),),
        ((1, 2, 2), (1, 1, 2)),                 # positive, unsatisfiable
        ((1, 2, 2), (-1, 2, 2)),                # signed, unsatisfiable
        ((1, 2, 3), (-1, -2, 3)),
        ((1, 1, -2), (-1, 2, 3)),
    ))
    for formula in sorted(formulas):
        targets, edges, tags, occurrences = occurrence_graph(formula)
        expected = assignment_orientations(formula, tags, occurrences)
        actual = exact_orientations(targets, edges)
        require(actual == expected, f"orientation/assignment mismatch: {formula}")
        COUNTS["signed triple formulas"] += 1
        COUNTS["satisfiable formulas" if actual else "unsatisfiable formulas"] += 1
        m = len(formula)
        require((len(targets), len(edges)) == (8 * m, 12 * m), "graph counts")
        for credit in (6, 8):
            game = reduced_game(targets, edges, credit)
            require(len(game.options) == 28 * m, "owner count")
            for orientation in actual:
                profile = orientation + (0,) * (2 * len(targets))
                winners, _ = game.outcome(profile)
                require(len(winners) == len(profile), "accepted profile not all funded")
                require(not game.improvements(profile), "accepted profile has deviation")
                COUNTS[f"{credit}-credit directly checked equilibria"] += 1


def check_partition():
    # Exhaust ordered positive tuples of lengths 1..4 with entries 1..4.
    # For each item orientation, all 16 controller combinations are covered
    # by the product of two independently exhausted four-profile local games.
    for size in range(1, 5):
        for weights in product(range(1, 5), repeat=size):
            h = sum(weights)
            capacity, core = 3 * h + 4, (1, 2 * h + 3, 2 * h + 2, 2 * h + 4)
            edges = tuple(2 * w for w in weights)
            options = [((0, w), (1, w)) for w in edges]
            for voter in (0, 1):
                options.extend((((voter, core[0]), (voter, core[1])),
                                ((voter, core[2]), (voter, core[3]))))
            game = Game(options, (capacity, capacity))
            expected, accepted = set(), set()
            for orientation in product((0, 1), repeat=size):
                if 2 * sum(w for w, bit in zip(weights, orientation) if bit == 0) == h:
                    expected.add(orientation)
                stable = []
                for voter in (0, 1):
                    incoming = tuple(i for i, bit in enumerate(orientation) if bit == voter)
                    load = sum(edges[i] for i in incoming)
                    equilibria, _ = controller(edges, incoming, core, capacity,
                                                tuple(range(size + 4)))
                    if load < h:
                        require(not equilibria, "PARTITION underload stable")
                    if load == h:
                        require(equilibria == ((0, 0),), "PARTITION target not unique")
                    stable.append(equilibria)
                COUNTS["PARTITION item orientations"] += 1
                COUNTS["factored PARTITION controller combinations"] += 16
                for left, right in product(*stable):
                    accepted.add(orientation)
                    profile = orientation + left + right
                    winners, _ = game.outcome(profile)
                    require(len(winners) == len(profile), "PARTITION profile not all funded")
                    require(not game.improvements(profile), "PARTITION profitable deviation")
                    COUNTS["PARTITION directly checked equilibria"] += 1
            require(accepted == expected, f"PARTITION mismatch: {weights}")
            COUNTS["PARTITION instances"] += 1
            COUNTS["PARTITION yes instances" if accepted else "PARTITION no instances"] += 1


def main():
    check_controllers()
    check_formulas()
    check_partition()
    print("PASS: bounded exact MES reduction checks")
    for key, count in sorted(COUNTS.items()):
        print(f"{key}: {count}")
    print("Scope: local factoring and bounded inputs; no full 2**28 profile search.")


if __name__ == "__main__":
    main()
