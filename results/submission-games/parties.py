#!/usr/bin/env python3
"""Exact finite checks for party-list binary-utility MES without completion.

Run ``python3 parties.py --quick`` (Python 3.10+, standard library only).
Projects have positive integer costs, disjoint owners, a strict priority, and
either one approving party or no supporters. Voters start with equal shares
of the budget. Tests compare literal voter-level MES and exhaustive unilateral
deviations with the prefix rule, the one-party canonical algorithm, and the
fixed-party boundary dynamic program. Tiny unrestricted-submission games also
check decomposition, nonempty filling, and canonical optimum witnesses.

All checks raise exceptions explicitly and remain active under ``python -O``.
Finite tests provide reproducible evidence, not proofs of general claims.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, permutations, product
import json
from random import Random
from time import perf_counter


@dataclass(frozen=True)
class Project:
    owner: int
    cost: int
    party: int | None
    priority: int


@dataclass(frozen=True)
class Game:
    owners: int
    sizes: tuple[int, ...]
    budget: Fraction
    projects: tuple[Project, ...]

    def __post_init__(self):
        if self.owners < 0 or not self.sizes or any(s <= 0 for s in self.sizes):
            raise ValueError("Invalid owner count or party sizes")
        if self.budget < 0:
            raise ValueError("Negative budget")
        if len({p.priority for p in self.projects}) != len(self.projects):
            raise ValueError("Project priority must be strict")
        for p in self.projects:
            if not 0 <= p.owner < self.owners or p.cost <= 0:
                raise ValueError("Invalid owner or cost")
            if p.party is not None and not 0 <= p.party < len(self.sizes):
                raise ValueError("Invalid party")

    @property
    def capacities(self):
        return tuple(Fraction(s) * self.budget // sum(self.sizes)
                     for s in self.sizes)

    @property
    def owned(self):
        return tuple(tuple(j for j, p in enumerate(self.projects) if p.owner == i)
                     for i in range(self.owners))

    @property
    def ordered(self):
        return tuple(tuple(sorted((j for j, p in enumerate(self.projects)
                                   if p.party == a),
                                  key=lambda j: (self.projects[j].cost,
                                                 self.projects[j].priority)))
                     for a in range(len(self.sizes)))


def require(condition, message, game=None):
    if not condition:
        raise RuntimeError(message + ("\n" + repr(game) if game is not None else ""))


def subsets(items, nonempty=False):
    return tuple(combinations(items, r)
                 for r in range(int(nonempty), len(items) + 1))


def actions(game, unrestricted=False, nonempty=False):
    if unrestricted:
        return tuple(tuple(s for level in subsets(ids, nonempty) for s in level)
                     for ids in game.owned)
    return tuple(tuple((j,) for j in ids) for ids in game.owned)


def literal_mes(game, profile):
    """Voter-level water filling; no party-capacity or prefix shortcut."""
    offsets = [0]
    for s in game.sizes:
        offsets.append(offsets[-1] + s)
    balances = [Fraction(game.budget, offsets[-1])] * offsets[-1]
    remaining = set(j for choice in profile for j in choice)
    funded = set()
    while remaining:
        offers = []
        for j in remaining:
            p = game.projects[j]
            if p.party is None:
                continue
            voters = range(offsets[p.party], offsets[p.party + 1])
            levels = sorted(balances[v] for v in voters)
            if sum(levels) < p.cost:
                continue
            paid = Fraction(0)
            for t, balance in enumerate(levels):
                price = Fraction(p.cost - paid, len(levels) - t)
                if price <= balance:
                    offers.append((price, p.priority, j))
                    break
                paid += balance
        if not offers:
            break
        price, _, j = min(offers)
        p = game.projects[j]
        for v in range(offsets[p.party], offsets[p.party + 1]):
            balances[v] -= min(balances[v], price)
        remaining.remove(j)
        funded.add(j)
    return frozenset(funded)


def prefix_outcome(game, profile):
    submitted = set(j for choice in profile for j in choice)
    funded = set()
    for ids, capacity in zip(game.ordered, game.capacities):
        total = 0
        for j in ids:
            if j in submitted:
                total += game.projects[j].cost
                if total <= capacity:
                    funded.add(j)
    return frozenset(funded)


def payoffs(game, funded):
    result = [0] * game.owners
    for j in funded:
        result[game.projects[j].owner] += game.projects[j].cost
    return tuple(result)


class Exhaustive:
    """Enumerate every legal profile and every unilateral alternative."""

    def __init__(self, game, unrestricted=False, nonempty=False):
        self.game = game
        self.actions = actions(game, unrestricted, nonempty)
        self.outcomes = {}
        self.values = {}
        self.deviations = 0
        self.equilibria = set()
        for profile in product(*self.actions):
            outcome = literal_mes(game, profile)
            require(outcome == prefix_outcome(game, profile),
                    "Literal MES disagrees with prefix rule", game)
            self.outcomes[profile] = outcome
            self.values[profile] = payoffs(game, outcome)
        for profile, value in self.values.items():
            stable = True
            for i, choices in enumerate(self.actions):
                for choice in choices:
                    if choice == profile[i]:
                        continue
                    alternative = profile[:i] + (choice,) + profile[i + 1:]
                    self.deviations += 1
                    if self.values[alternative][i] > value[i]:
                        stable = False
            if stable:
                self.equilibria.add(profile)


def stable(game, profile, unrestricted=False):
    value = payoffs(game, literal_mes(game, profile))
    for i, choices in enumerate(actions(game, unrestricted)):
        for choice in choices:
            alternative = profile[:i] + (choice,) + profile[i + 1:]
            if payoffs(game, literal_mes(game, alternative))[i] > value[i]:
                return False
    return True


def canonical_one(game, last_tie=False):
    """Exactly one submission per owner; return a witness or None."""
    require(len(game.sizes) == 1, "One-party algorithm needs one party")
    if any(not ids for ids in game.owned):
        return None
    ids = game.ordered[0]
    if not any(game.projects[j].cost <= game.capacities[0] for j in ids):
        return tuple((owned[0],) for owned in game.owned)
    position = {j: t for t, j in enumerate(ids)}
    for t, w in enumerate(ids):
        profile = []
        for i, owned in enumerate(game.owned):
            if i == game.projects[w].owner:
                choice = w
            else:
                early = [j for j in owned if j in position and position[j] <= t]
                if early:
                    maximum = max(game.projects[j].cost for j in early)
                    tied = sorted((j for j in early if game.projects[j].cost == maximum),
                                  key=position.__getitem__)
                    choice = tied[-1 if last_tie else 0]
                else:
                    later = [j for j in owned if j in position]
                    choice = min(later, key=position.__getitem__) if later else owned[0]
            profile.append((choice,))
        candidate = tuple(profile)
        if stable(game, candidate):
            return candidate
    return None


def boundary_dp(game):
    """Fixed-party exact-one algorithm with last-winner/first-loser guesses.

    Position -1 denotes no winners, and position m denotes no losers. Exact
    funded sums are guessed from subset sums of the allowed winning prefix.
    The DP keeps one witness per vector of funded sums, processing owners.
    """
    ordered = game.ordered
    capacities = game.capacities
    positions = tuple({j: t for t, j in enumerate(ids)} for ids in ordered)
    guesses = []
    for ids, capacity in zip(ordered, capacities):
        local = []
        sums = {0}
        for w in range(-1, len(ids)):
            if w >= 0:
                c = game.projects[ids[w]].cost
                sums |= {v + c for v in tuple(sums) if v + c <= capacity}
            for f in range(w + 1, len(ids) + 1):
                for total in sorted(sums):
                    if w >= 0 and total < game.projects[ids[w]].cost:
                        continue
                    if f < len(ids) and game.projects[ids[f]].cost <= capacity - total:
                        continue
                    local.append((w, f, total))
        guesses.append(local)
    for boundary in product(*guesses):
        forced = {}
        consistent = True
        for a, (w, f, _) in enumerate(boundary):
            for t in (w, f):
                if 0 <= t < len(ordered[a]):
                    j = ordered[a][t]
                    i = game.projects[j].owner
                    if i in forced and forced[i] != j:
                        consistent = False
                    forced[i] = j
        if not consistent:
            continue
        target = tuple(b[2] for b in boundary)
        choices_by_owner = []
        for i, owned in enumerate(game.owned):
            retained = []
            for j in owned:
                if i in forced and forced[i] != j:
                    continue
                p = game.projects[j]
                vector = [0] * len(ordered)
                x = 0
                if p.party is not None:
                    w, f, _ = boundary[p.party]
                    t = positions[p.party][j]
                    if w < t < f:
                        continue
                    if t <= w:
                        x = p.cost
                        vector[p.party] = x
                safe = True
                for alternative in owned:
                    q = game.projects[alternative]
                    if alternative == j or q.party is None or q.cost <= x:
                        continue
                    a = q.party
                    w, f, total = boundary[a]
                    t = positions[a][alternative]
                    z = x if p.party == a else 0
                    if t <= w or (t < f and total - z + q.cost <= capacities[a]):
                        safe = False
                        break
                if safe:
                    retained.append((j, tuple(vector)))
            choices_by_owner.append(retained)
        states = {(0,) * len(ordered): ()}
        for retained in choices_by_owner:
            following = {}
            for state, profile in states.items():
                for j, vector in retained:
                    total = tuple(a + b for a, b in zip(state, vector))
                    if all(a <= b for a, b in zip(total, target)):
                        following.setdefault(total, profile + ((j,),))
            states = following
            if not states:
                break
        if target in states:
            return states[target]
    return None


def canonical_unrestricted(game, last_tie=False):
    """One relaxed party; brute subset optimization replaces an NP oracle."""
    require(len(game.sizes) == 1, "One-party algorithm needs one party")
    ids = game.ordered[0]
    capacity = game.capacities[0]
    if not any(game.projects[j].cost <= capacity for j in ids):
        return ((),) * game.owners
    for t, w in enumerate(ids):
        i = game.projects[w].owner
        compulsory = [j for j in ids[:t] if game.projects[j].owner != i]
        available = capacity - sum(game.projects[j].cost for j in compulsory)
        own = [j for j in ids[:t + 1] if game.projects[j].owner == i]
        feasible = [s for level in subsets(own) for s in level
                    if w in s and sum(game.projects[j].cost for j in s) <= available]
        if not feasible:
            continue
        maximum = max(sum(game.projects[j].cost for j in s) for s in feasible)
        optimum = [s for s in feasible if sum(game.projects[j].cost for j in s) == maximum]
        witness = optimum[-1 if last_tie else 0]
        submitted = set(compulsory) | set(witness) | set(ids[t + 1:])
        profile = tuple(tuple(j for j in owned if j in submitted) for owned in game.owned)
        funded = literal_mes(game, profile)
        if w in funded and not any(j in funded for j in ids[t + 1:]):
            if stable(game, profile, unrestricted=True):
                return profile
    return None


def fill_empty(game, profile):
    filled = profile
    for i, choice in enumerate(profile):
        if not choice:
            filled = filled[:i] + ((game.owned[i][0],),) + filled[i + 1:]
    return filled


def make_game(costs, destinations, priorities, sizes=(1,), budget=0, owners=None):
    if owners is None:
        owners = tuple(i // 2 for i in range(len(costs)))
    n = max(owners, default=-1) + 1
    return Game(n, tuple(sizes), Fraction(budget),
                tuple(Project(o, c, a, p)
                      for o, c, a, p in zip(owners, costs, destinations, priorities)))


def check_exact(game, counts):
    brute = Exhaustive(game)
    counts["exact_games"] += 1
    counts["exact_profiles"] += len(brute.outcomes)
    counts["exact_deviations"] += brute.deviations
    counts["exact_games_with_equilibrium"] += bool(brute.equilibria)
    counts["fractional_party_shares"] += sum(
        (Fraction(s) * game.budget / sum(game.sizes)).denominator != 1
        for s in game.sizes)
    for a, p in enumerate(game.projects):
        for q in game.projects[a + 1:]:
            if p.party is not None and q.party is not None:
                counts["equal_cost_pairs"] += p.party == q.party and p.cost == q.cost
                counts["cross_party_price_ties"] += (
                    p.party != q.party and
                    Fraction(p.cost, game.sizes[p.party]) ==
                    Fraction(q.cost, game.sizes[q.party]))
    ordered = game.ordered
    positions = tuple({j: t for t, j in enumerate(ids)} for ids in ordered)
    for profile, funded in brute.outcomes.items():
        submitted = set(j for choice in profile for j in choice)
        counts["unsupported_submissions"] += sum(
            game.projects[j].party is None for j in submitted)
        boundaries = []
        for ids in ordered:
            selected = submitted.intersection(ids)
            counts["empty_winning_boundaries"] += not bool(selected & funded)
            counts["empty_losing_boundaries"] += not bool(selected - funded)
            counts["both_empty_boundaries"] += not bool(selected)
            wins = [t for t, j in enumerate(ids) if j in funded]
            losses = [t for t, j in enumerate(ids) if j in selected - funded]
            boundaries.append((max(wins, default=-1), min(losses, default=len(ids)),
                               sum(game.projects[j].cost for j in selected & funded)))
        # Independently test the boundary deviation criterion on every real
        # profile, including options excluded from that profile's open gaps.
        for i, (old,) in enumerate(profile):
            p = game.projects[old]
            x = brute.values[profile][i]
            for (j,) in brute.actions[i]:
                q = game.projects[j]
                if q.party is None or q.cost <= x or j == old:
                    continue
                a = q.party
                w, f, total = boundaries[a]
                t = positions[a][j]
                z = x if p.party == a else 0
                predicted = t <= w or (t < f and total - z + q.cost <= game.capacities[a])
                alternative = profile[:i] + ((j,),) + profile[i + 1:]
                require(predicted == (j in brute.outcomes[alternative]),
                        "Boundary deviation criterion mismatch", game)
                counts["boundary_deviation_tests"] += 1
                counts["gap_deviation_tests"] += w < t < f
                counts["removed_first_loser_tests"] += (
                    p.party == a and positions[a][old] == f)
    witness = boundary_dp(game)
    require((witness is not None) == bool(brute.equilibria),
            "Boundary DP existence mismatch", game)
    if witness is not None:
        require(witness in brute.equilibria, "Boundary DP returned an unstable witness", game)
    if len(game.sizes) == 1:
        for last_tie in (False, True):
            witness = canonical_one(game, last_tie)
            require((witness is not None) == bool(brute.equilibria),
                    "One-party canonical existence mismatch", game)
            if witness is not None:
                require(witness in brute.equilibria,
                        "One-party canonical returned an unstable witness", game)
        counts["one_party_games"] += 1


def check_unrestricted(game, counts):
    relaxed = Exhaustive(game, unrestricted=True)
    local_exists = True
    for a, size in enumerate(game.sizes):
        projects = tuple(Project(p.owner, p.cost, 0, p.priority)
                         for p in game.projects if p.party == a)
        local = Game(game.owners, (1,), Fraction(game.capacities[a]), projects)
        brute = Exhaustive(local, unrestricted=True)
        counts["local_games"] += 1
        counts["local_profiles"] += len(brute.outcomes)
        counts["local_deviations"] += brute.deviations
        local_exists = local_exists and bool(brute.equilibria)
        for last_tie in (False, True):
            witness = canonical_unrestricted(local, last_tie)
            require((witness is not None) == bool(brute.equilibria),
                    "Unrestricted canonical existence mismatch", local)
            if witness is not None:
                require(witness in brute.equilibria,
                        "Unrestricted canonical returned unstable witness", local)
    require(local_exists == bool(relaxed.equilibria), "Party decomposition mismatch", game)
    mandatory = Exhaustive(game, unrestricted=True, nonempty=True)
    feasible = all(game.owned)
    require(bool(mandatory.equilibria) == (feasible and bool(relaxed.equilibria)),
            "Global nonempty equivalence mismatch", game)
    if feasible:
        for profile in relaxed.equilibria:
            filled = fill_empty(game, profile)
            require(filled in mandatory.equilibria, "Filling destroyed equilibrium", game)
            require(relaxed.outcomes[profile] == mandatory.outcomes[filled],
                    "Filling changed winners", game)
            counts["filled_equilibria"] += 1
    counts["unrestricted_games"] += 1
    counts["unrestricted_profiles"] += len(relaxed.outcomes) + len(mandatory.outcomes)
    counts["unrestricted_deviations"] += relaxed.deviations + mandatory.deviations


def quick_suite():
    counts = dict.fromkeys(("exact_games", "exact_profiles", "exact_deviations",
                           "exact_games_with_equilibrium", "one_party_games",
                           "unrestricted_games", "unrestricted_profiles",
                           "unrestricted_deviations", "local_games", "local_profiles",
                           "local_deviations", "filled_equilibria",
                           "fractional_party_shares", "equal_cost_pairs",
                           "cross_party_price_ties", "unsupported_submissions",
                           "empty_winning_boundaries", "empty_losing_boundaries",
                           "both_empty_boundaries", "hand_fixtures",
                           "boundary_deviation_tests", "gap_deviation_tests",
                           "removed_first_loser_tests"), 0)
    # Hand-calculated outcomes anchor the independent MES oracle.
    fixtures = [
        (make_game((2, 2, 2), (0, 0, 0), (2, 0, 1), budget=2,
                   owners=(0, 1, 2)), frozenset((1,))),
        (make_game((1, 2, 2, 1), (0, 1, 1, None), (1, 2, 0, 3),
                   (1, 2), 5, owners=(0, 1, 2, 3)), frozenset((0, 2))),
        (make_game((1, 2, 1, 1), (0, 1, 1, None), (1, 2, 0, 3),
                   (1, 2), Fraction(7, 2), owners=(0, 1, 2, 3)), frozenset((0, 2))),
    ]
    for game, expected in fixtures:
        profile = tuple((j,) for j in range(len(game.projects)))
        require(literal_mes(game, profile) == expected, "Hand MES fixture mismatch", game)
        check_exact(game, counts)
        counts["hand_fixtures"] += 1
    # Reversing only the equal-cost high bids changes equilibrium existence.
    cycle = make_game((1, 4, 3, 4), (0,) * 4, (0, 1, 2, 3), budget=5)
    settled = make_game((1, 4, 3, 4), (0,) * 4, (0, 3, 2, 1), budget=5)
    require(not Exhaustive(cycle).equilibria, "Expected four-profile improvement cycle")
    require(Exhaustive(settled).equilibria == {((0,), (3,))},
            "Expected unique priority-dependent equilibrium")
    for game in (cycle, settled):
        check_exact(game, counts)
        counts["hand_fixtures"] += 1
    # Exhaust all costs, strict priorities, budgets, profiles and deviations
    # in this four-project, two-owner, one-party family.
    for costs, priority, budget in product(product((1, 2), repeat=4),
                                          permutations(range(4)), range(5)):
        check_exact(make_game(costs, (0,) * 4, priority, budget=budget), counts)
    # Exhaust every support assignment, including unsupported choices.
    for destinations, costs, priority, budget in product(
            product((None, 0, 1), repeat=4), ((1, 1, 1, 1), (1, 2, 2, 1)),
            ((0, 1, 2, 3), (3, 2, 1, 0)), (0, 2, 4)):
        check_exact(make_game(costs, destinations, priority, (1, 2), budget), counts)
    # Explicit infeasible and empty games; zero/fractional capacities; ties;
    # an empty party; a supported option larger than the entire budget.
    cases = [
        Game(1, (1,), Fraction(3), ()),
        Game(0, (1, 2), Fraction(1), ()),
        make_game((2, 2, 3, 1), (0, 1, None, 0), (3, 0, 1, 2),
                  (2, 3, 1), Fraction(7, 2)),
        make_game((9, 1, 2, 2), (0, None, 1, 1), (0, 1, 3, 2), (2, 1), 2),
        make_game((1, 1, 2, 2), (0, 0, 0, 0), (0, 1, 2, 3), budget=3),
        make_game((1, 2, 1, 3), (0, 0, 0, 0), (3, 2, 1, 0), budget=9),
    ]
    rng = Random(20261226)
    for t in range(120):
        k = 1 + t % 3
        n = 1 + (t // 3) % 3
        owners = tuple(i for i in range(n) for _ in range(1 + rng.randrange(3)))
        priority = list(range(len(owners)))
        rng.shuffle(priority)
        cases.append(make_game(tuple(1 + rng.randrange(5) for _ in owners),
                               tuple(rng.choice((None,) + tuple(range(k))) for _ in owners),
                               tuple(priority), tuple(1 + rng.randrange(3) for _ in range(k)),
                               Fraction(rng.randrange(17), 2), owners))
    for game in cases:
        check_exact(game, counts)
    # Tiny unrestricted games exhaust all subsets and unilateral replacements.
    # Every support assignment is covered for two owners with two options each.
    for t, destinations in enumerate(product((None, 0, 1), repeat=4)):
        game = make_game((1, 2, 2, 1), destinations,
                         (0, 1, 2, 3) if t % 2 else (3, 2, 1, 0),
                         (1, 2), t % 7)
        check_unrestricted(game, counts)
    for game in cases[:6]:
        check_unrestricted(game, counts)
    for game in (cycle, settled):
        check_unrestricted(game, counts)
    for destinations, sizes in (((0,) * 6, (1,)), ((0, 1, None, 0, 1, 1), (2, 3))):
        check_unrestricted(make_game((1, 2, 1, 2, 2, 3), destinations,
                                     (5, 1, 4, 0, 3, 2), sizes, 5), counts)
    # One-party subset optimization with multiple possible optimum witnesses.
    for costs in product((1, 2), repeat=4):
        for budget in (1, 2, 3, 4):
            check_unrestricted(make_game(costs, (0,) * 4, (3, 1, 2, 0),
                                         budget=budget), counts)
    for key in ("fractional_party_shares", "equal_cost_pairs", "cross_party_price_ties",
                "unsupported_submissions", "empty_winning_boundaries",
                "empty_losing_boundaries", "both_empty_boundaries",
                "gap_deviation_tests", "removed_first_loser_tests"):
        require(counts[key] > 0, "Missing coverage: " + key)
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="run the bounded suite (default)")
    parser.parse_args()
    started = perf_counter()
    counts = quick_suite()
    print(json.dumps({"status": "PASS", "counts": counts,
                      "seconds": round(perf_counter() - started, 3)}, sort_keys=True))


if __name__ == "__main__":
    main()
