#!/usr/bin/env python3
"""Finite checks for one-voter sequential Phragmen (Python 3.10+, stdlib).

Run: python3 -B single.py
Projects are indexed in increasing price order, with index breaking ties.
Every owner must submit a nonempty subset. The exhaustive reference enumerates
all such profiles and all unilateral deviations. The separate decision test
uses subset queries and the proposed last-funded-position criterion.

These bounded checks test the criterion and small reduction instances; they
do not establish the complexity lower bound or its general proof.
"""

import itertools as it
import json
from functools import lru_cache


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def reference(prices, owners, budget):
    """Enumerate outcomes, then best replies for every opponents' submission."""
    count = max(owners) + 1
    groups = [sum(1 << p for p, owner in enumerate(owners) if owner == i)
              for i in range(count)]
    strategies = []
    for group in groups:
        choices, subset = [], group
        while subset:
            choices.append(subset)
            subset = (subset - 1) & group
        strategies.append(choices)
    outcomes, best = {}, [{} for _ in groups]
    for profile in it.product(*strategies):
        mask = sum(profile)
        remaining, payoff = budget, [0] * count
        for p, (price, owner) in enumerate(zip(prices, owners)):
            if mask & (1 << p):
                if price > remaining:
                    break
                remaining -= price
                payoff[owner] += price
        outcomes[mask] = tuple(payoff)
        for i, group in enumerate(groups):
            opponents = mask & ~group
            best[i][opponents] = max(best[i].get(opponents, 0), payoff[i])
    equilibria = tuple(mask for mask, payoff in outcomes.items()
                       if all(payoff[i] == best[i][mask & ~group]
                              for i, group in enumerate(groups)))
    return equilibria, outcomes


@lru_cache(maxsize=1)
def subset_queries(prices, owners):
    """Reuse budget-independent oracle inputs for consecutive budget checks."""
    size, count = len(prices), max(owners) + 1
    # Each entry is (last project, total price); construction independent of
    # the reference's outcome and best-reply enumeration.
    subsets = []
    for i in range(count):
        entries = [(-1, 0)]
        for p in range(size):
            if owners[p] == i:
                entries += [(p, total + prices[p]) for _, total in entries]
        subsets.append(entries[1:])
    prefix = [[sum(prices[q] for q in range(p + 1) if owners[q] == i)
               for p in range(size)] for i in range(count)]
    return subsets, prefix


def last_position(prices, owners, budget, omit_deviations=False):
    """Exact proposed criterion, with exhaustive finite subset-query oracles."""
    count = max(owners) + 1
    if min(prices) > budget:
        return True
    subsets, prefix = subset_queries(prices, owners)
    guarantees = []
    for i in range(count):
        guarantees.append(max((total for p, total in subsets[i]
                               if total + sum(prefix[j][p] for j in range(count)
                                              if j != i) <= budget), default=0))
    for c, i in enumerate(owners):
        value = guarantees[i]
        spent = value + sum(prefix[j][c] for j in range(count) if j != i)
        if spent > budget or any(price <= budget - spent for price in prices[c + 1:]):
            continue
        if not any(p == c and total == value for p, total in subsets[i]):
            continue
        valid = True
        if not omit_deviations:
            for j in range(count):
                if j == i:
                    continue
                current = prefix[j][c]
                for d, total in subsets[j]:
                    if d <= c or total <= current:
                        continue
                    opponents = value + prefix[i][d] - prefix[i][c]
                    opponents += sum(prefix[k][d] for k in range(count)
                                     if k != i and k != j)
                    if total + opponents <= budget:
                        valid = False
                        break
                if not valid:
                    break
        if valid:
            return True
    return False


def exhaustive_games():
    games = profiles = empty = ties = absent = 0
    control = None
    # All price orders with 2..4 projects, prices 1..3, and 2 or 3 owners,
    # up to owner renaming. Ownership words cover all distinct tie priorities.
    # Budgets run from zero through total price + 1.
    for size in range(2, 5):
        for count in (2, 3):
            if count > size:
                continue
            for owners in it.product(range(count), repeat=size):
                if tuple(dict.fromkeys(owners)) != tuple(range(count)):
                    continue
                for prices in it.combinations_with_replacement(range(1, 4), size):
                    for budget in range(sum(prices) + 2):
                        equilibria, outcomes = reference(prices, owners, budget)
                        decision = last_position(prices, owners, budget)
                        case = (prices, owners, budget)
                        require(decision == bool(equilibria), ("criterion", case))
                        games += 1
                        profiles += len(outcomes)
                        empty += sum(not any(payoff) for payoff in outcomes.values())
                        ties += len(set(prices)) < size
                        absent += not equilibria
                        if control is None and not equilibria and last_position(
                                prices, owners, budget, omit_deviations=True):
                            control = case
    require(control is not None, "missing-deviation mutation escaped detection")
    require(empty and ties and absent, "missing generic edge-case coverage")
    return dict(games=games, profiles=profiles, empty_outcomes=empty,
                games_with_ties=ties, games_without_equilibrium=absent,
                missing_deviation_counterexample=control)


def truth_codes(formula, variables, designated):
    codes = set()
    for bits in it.product((False, True), repeat=variables):
        if all(any(bits[abs(literal) - 1] == (literal > 0) for literal in clause)
               for clause in formula):
            codes.add(sum(int(bits[v]) << (designated - v - 1)
                          for v in range(designated)))
    return codes


def encode(formula, variables, designated, bob):
    """Decimal variable/clause columns; low bits implement the code."""
    radix = 1 << designated
    scale = 2 * radix + 2
    target = sum(10 ** v for v in range(variables))
    target += 4 * sum(10 ** (variables + c) for c in range(len(formula)))
    early = []
    for v in range(variables):
        for truth in (False, True):
            number = 10 ** v
            for c, clause in enumerate(formula):
                satisfied = sum(abs(literal) == v + 1 and (literal > 0) == truth
                                for literal in clause)
                number += satisfied * 10 ** (variables + c)
            low = (1 << (designated - v - 1)) if v < designated and truth != bob else 0
            low += int(bob and v == 0)
            early.append(scale * number + low)
    for c in range(len(formula)):
        early.extend((scale * 10 ** (variables + c),
                      2 * scale * 10 ** (variables + c)))
    return early, scale * target, radix, scale


def all_sums(prices):
    sums = [0]
    for price in prices:
        sums += [total + price for total in sums]
    return sums


def reduction_checks():
    # Every one-variable three-literal clause, with repetitions and without
    # literal-order duplicates. All four formulas are satisfiable.
    formulas = [(clause,) for clause in it.combinations_with_replacement((-1, 1), 3)]
    cases = profiles = equal = strict_yes = strict_no = mutation_hits = 0
    for formula_f, formula_g in it.product(formulas, repeat=2):
        codes_f = truth_codes(formula_f, 1, 1)
        codes_g = truth_codes(formula_g, 1, 1)
        require(codes_f and codes_g, "unsatisfiable reduction input")
        f, g = min(codes_f), min(codes_g)
        a, target, radix, scale = encode(formula_f, 1, 1, False)
        b, target_b, radix_b, scale_b = encode(formula_g, 1, 1, True)
        require((target, radix, scale) == (target_b, radix_b, scale_b), "dimensions")
        sums_a, sums_b = all_sums(a), all_sums(b)
        require({s - target for s in sums_a if s // scale == target // scale}
                == codes_f, ("Alice code table", formula_f))
        require({s - target for s in sums_b if s // scale == target // scale}
                == {radix - code for code in codes_g}, ("Bob code table", formula_g))
        require(min(s for s in sums_a if s >= target) == target + f, "minimum omission")
        require(max(s for s in sums_b if s < target + radix + 1)
                == target + radix - g, "maximum replacement")
        budget = sum(a) + sum(b) + radix

        def game(increment):
            projects = [(price, 0) for price in a + [target + radix]]
            projects += [(price, 1) for price in b + [target + radix + increment]]
            # Stable sort gives a concrete fixed tie priority.
            projects.sort(key=lambda project: project[0])
            prices, owners = zip(*projects)
            return prices, owners

        prices, owners = game(1)
        require(max(prices) <= budget, "unaffordable encoded project")
        equilibria, outcomes = reference(prices, owners, budget)
        expected = f <= g
        require(bool(equilibria) == expected, ("reduction", formula_f, formula_g, f, g))
        require(last_position(prices, owners, budget) == expected, "encoded criterion")
        cases += 1
        profiles += len(outcomes)
        equal += f == g
        strict_yes += f < g
        strict_no += f > g
        if f == g:
            # Removing the +1 from Bob's final project changes the equality
            # boundary. The unrestricted reference must expose this error.
            mutated, _ = reference(*game(0), budget)
            mutation_hits += bool(mutated) != expected
    require(equal and strict_yes and strict_no, "missing comparison coverage")
    require(mutation_hits, "off-by-one reduction mutation escaped detection")
    return dict(formula_pairs=cases, profiles=profiles, equal_codes=equal,
                strict_accept=strict_yes, strict_reject=strict_no,
                off_by_one_mutation_detections=mutation_hits)


def main():
    result = dict(status="PASS", exhaustive=exhaustive_games(), reduction=reduction_checks())
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
