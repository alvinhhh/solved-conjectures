#!/usr/bin/env python3
"""Exact reconstruction of the specified eight-clause profile; stdlib only.

Run python3 -IB profile.py
All projects have cost one. The check compares two specified submissions.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product


@dataclass(frozen=True)
class Project:
    name: str
    owner: str
    supporters: frozenset
    cost: F = F(1)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def instance(mes=False):
    supporters, owners, voters = {}, {}, []

    def project(name, owner):
        supporters[name] = set()
        owners[name] = owner

    def group(size, approvals):
        ids = list(range(len(voters), len(voters) + size))
        voters.extend(ids)
        for name in approvals:
            supporters[name].update(ids)
        return ids

    for name, owner in [("p1", "P1"), ("p2", "P1"), ("p3", "P1"),
                        ("q1", "P2"), ("q2", "P2"), ("q3", "P2"),
                        ("r1", "P3"), ("r2", "P3")]:
        project(name, owner)
    # Seven voter groups from the literal TikZ figure, lines 887-942.
    group(6, ["p1"])
    group(9, ["p1", "q1", "q2"])
    group(9, ["p1", "q1", "q3"])
    p2 = group(6, ["p1", "q1", "p2"])
    p3 = group(6, ["p1", "q1", "p3"])
    group(6, ["r1"])
    group(6, ["r2"])
    require(len(voters) == 48, 'len(voters) == 48')
    require([len(supporters[n]) for n in
            ["p1", "q1", "q2", "q3", "p2", "p3", "r1", "r2"]] == [36, 30, 9, 9, 6, 6, 6, 6], '[len(supporters[n]) for n in ["p1", "q1", "q2", "q3", "p2", "p3", "r1", "r2"]] == [36, 30, 9, 9, 6, 6, 6, 6]')

    literals, literal_voter = [], {}
    for i in range(1, 7):
        pos, neg = f"x{i}+", f"x{i}-"
        literals.extend([pos, neg])
        project(pos, "L")
        project(neg, "L")
        group(5, [pos, neg])
        literal_voter[i, 1] = group(1, [pos])[0]
        literal_voter[i, -1] = group(1, [neg])[0]
    project("star", "L")
    extra = group(6, ["star"])
    clauses = []
    for signs in product((1, -1), repeat=3):
        name = "clause" + "".join("+" if s == 1 else "-" for s in signs)
        clauses.append(name)
        project(name, "K")
        supporters[name].update([p2[0], p3[0], extra[0]])
        supporters[name].update(literal_voter[i, s] for i, s in enumerate(signs, 1))
    # Each assignment to x1,x2,x3 falsifies exactly one of these clauses.
    for assignment in product((1, -1), repeat=3):
        require(sum(not any(a == s for a, s in zip(assignment, signs))
                   for signs in product((1, -1), repeat=3)) == 1, 'sum(not any(a == s for a, s in zip(assignment, signs)) for signs in product((1, -1), repeat=3)) == 1')
    artificial = []
    if not mes:
        for i in range(1, 12):
            name = f"art{i}"
            artificial.append(name)
            project(name, "R")
            group(6, [name])
    # Fixed within-group orders; all specified comparisons between groups hold.
    order = literals + clauses + ["star", "p1", "p2", "p3", "q1", "q2", "q3", "r1", "r2"] + artificial
    projects = {name: Project(name, owners[name], frozenset(supporters[name])) for name in order}
    require(len(projects) == (29 if mes else 40), 'len(projects) == (29 if mes else 40)')
    require(len(voters) == (96 if mes else 162), 'len(voters) == (96 if mes else 162)')
    require(all(len(projects[n].supporters) == 6 for n in literals + clauses + ["star"] + artificial), 'all(len(projects[n].supporters) == 6 for n in literals + clauses + ["star"] + artificial)')
    require(set([p2[0], p3[0]]) <= supporters["p1"], 'set([p2[0], p3[0]]) <= supporters["p1"]')
    baseline = set(projects) - {"q1", "star"} - {f"x{i}-" for i in range(1, 7)}
    deviation = baseline | {"star"}
    require(len(baseline) == (21 if mes else 32), 'len(baseline) == (21 if mes else 32)')
    budget = 16 if mes else 11
    if mes:
        require(F(budget, len(voters)) == F(1, 6), 'F(budget, len(voters)) == F(1, 6)')
    return projects, len(voters), budget, baseline, deviation, clauses


def phragmen(projects, n, budget, submitted):
    reset = [F(0)] * n
    remaining = set(submitted)
    rank = {name: i for i, name in enumerate(projects)}
    elected, events = [], []
    time, spent = F(0), F(0)
    while remaining and spent < budget:
        choices = []
        for name in remaining:
            p = projects[name]
            if p.supporters:
                t = max(time, (p.cost + sum(reset[v] for v in p.supporters)) / len(p.supporters))
                choices.append((t, rank[name], name))
        if not choices:
            break
        time, _, name = min(choices)
        remaining.remove(name)
        p = projects[name]
        if spent + p.cost <= budget:
            require(sum(time - reset[v] for v in p.supporters) >= p.cost, 'sum(time - reset[v] for v in p.supporters) >= p.cost')
            for v in p.supporters:
                reset[v] = time
            spent += p.cost
            elected.append(name)
            events.append((time, name))
    return elected, events, reset


def minimum_rho(p, balances):
    if sum(balances[v] for v in p.supporters) < p.cost:
        return None
    left, payers = p.cost, len(p.supporters)
    for b in sorted(balances[v] for v in p.supporters):
        rho = left / (payers * p.cost)
        if rho * p.cost <= b:
            return rho
        left -= b
        payers -= 1
    raise AssertionError("affordable project had no price")


def mes(projects, n, budget, submitted):
    balances = [F(budget, n)] * n
    remaining = set(submitted)
    rank = {name: i for i, name in enumerate(projects)}
    elected, events = [], []
    while remaining:
        choices = []
        for name in remaining:
            rho = minimum_rho(projects[name], balances)
            if rho is not None:
                choices.append((rho, rank[name], name))
        if not choices:
            break
        rho, _, name = min(choices)
        remaining.remove(name)
        p = projects[name]
        payments = {v: min(balances[v], rho * p.cost) for v in p.supporters}
        require(sum(payments.values()) == p.cost, 'sum(payments.values()) == p.cost')
        for v, amount in payments.items():
            balances[v] -= amount
            require(balances[v] >= 0, 'balances[v] >= 0')
        elected.append(name)
        events.append((rho, name))
    require(sum(projects[name].cost for name in elected) <= budget, 'sum(projects[name].cost for name in elected) <= budget')
    return elected, events, balances


def payoff(projects, elected):
    return {owner: sum(projects[c].cost for c in elected if projects[c].owner == owner)
            for owner in sorted({p.owner for p in projects.values()})}


def main():
    for is_mes in (False, True):
        projects, n, budget, baseline, deviation, clauses = instance(is_mes)
        rule = mes if is_mes else phragmen
        print("MES" if is_mes else "Phragmen", "projects", len(projects), "voters", n, "budget", budget)
        results = []
        for label, submitted in [("profile", baseline), ("add-star", deviation)]:
            elected, events, accounts = rule(projects, n, budget, submitted)
            utilities = payoff(projects, elected)
            require(utilities["L"] == (6 if label == "profile" else 7), 'utilities["L"] == (6 if label == "profile" else 7)')
            require(not (set(clauses) & set(elected)), 'not (set(clauses) & set(elected))')
            require(events[:3] == [(F(1, 36), "p1"), (F(1, 9) if is_mes else F(5, 36), "q2"), (F(1, 9) if is_mes else F(5, 36), "q3")], 'events[:3] == [(F(1, 36), "p1"), (F(1, 9) if is_mes else F(5, 36), "q2"), (F(1, 9) if is_mes else F(5, 36), "q3")]')
            require(len(elected) == (11 if not is_mes or label == "profile" else 12), 'len(elected) == (11 if not is_mes or label == "profile" else 12)')
            print(label, "submitted", len(submitted), "elected", len(elected), "payoffs", {k: str(v) for k, v in utilities.items()})
            print("  " + ", ".join(f"{name}@{value}" for value, name in events))
            results.append(utilities["L"])
        require(results == [F(6), F(7)], 'results == [F(6), F(7)]')
        # Snapshot immediately after the nine purchases preceding clauses/star.
        early = set(["p1", "q2", "q3"] + [f"x{i}+" for i in range(1, 7)])
        _, _, accounts = rule(projects, n, budget, early)
        totals = [sum(accounts[v] if is_mes else F(1, 6) - accounts[v]
                      for v in projects[c].supporters) for c in clauses]
        require(max(totals) == F(17, 18), 'max(totals) == F(17, 18)')
        require(sum(t == F(17, 18) for t in totals) == 1, 'sum(t == F(17, 18) for t in totals) == 1')
        print("  maximum clause balance at the relevant step:", max(totals))
    print("PASS: the specified profile admits L's single add-star deviation under both rules.")


if __name__ == "__main__":
    main()
