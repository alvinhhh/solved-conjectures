#!/usr/bin/env python3
"""Check constructive connectivity of single-peaked rank-PJR+ committees.

Python 3.10 or later; standard library only. Run with ``python3 -IB verify.py``.
The default suite is finite and exhaustive on its stated small domains. It is
computational evidence, not a proof for arbitrary numbers of candidates/voters.
It covers every anonymous profile with 1 <= m <= 4 and 1 <= n <= 4, and with
m = 5 and 1 <= n <= 3, at every committee size. It also checks the six-voter,
16-candidate example whose feasible swap distance is three rather than two.

Candidates are numbered 0 through m-1 on their common axis. Ballots are strict
permutations, best first. At rank r, a nonempty voter group S violates rank-PJR+
when its common prefix contains an omitted candidate and, for some integer ell,
    k * |S| >= n * ell,    |W intersect union(prefixes of S)| < ell.
Testing ell = floor(k * |S| / n) checks every admissible ell. All ranks are used.

Construction uses interval demands, ordered by (rank, anchor, left, right).
An eligible demand at a partial fixed set F has an omitted anchor and
    k * |G| >= n * (|F intersect I| + 1),
where G contains every voter whose rank-r prefix contains the anchor and is
contained in I. Fix the earliest eligible anchor, with the stated tie order.
To insert an anchor q, try winners outside the already fixed prefix in axis
order, moving each to its nearest vacant seat toward q. Take the first feasible
move. The rank-PJR+ oracle used to validate every committee and path step instead
enumerates literal voter groups, without interval demands or single-peakedness.
Each insertion prefix costs at most k*k*(m-1). Every committee containing the
fixed anchors is independently checked. Any two such completions can exchange
their differing seats directly, costing at most k additional swaps in total.
The supplementary paths to the canonical completion cost up to k more per side.

"Ties" in the tests concern equal demand ranks; preference ties are excluded.
Quota comparisons are exact, including equality and nonintegral voter mass.
No correctness check depends on Python assertions or optimization mode.
"""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
import hashlib
from itertools import combinations, combinations_with_replacement, permutations
import json
import sys
from typing import Callable, Iterable


class VerificationError(RuntimeError):
    """A claimed mathematical property failed a finite check."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise VerificationError(message)


def positions(mask: int) -> Iterable[int]:
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def mask_of(candidates: Iterable[int]) -> int:
    result = 0
    for candidate in candidates:
        result |= 1 << candidate
    return result


def interval_mask(left: int, right: int) -> int:
    return ((1 << (right - left + 1)) - 1) << left


def committee_masks(m: int, k: int) -> Iterable[int]:
    for committee in combinations(range(m), k):
        yield mask_of(committee)


class Profile:
    def __init__(self, ballots: Iterable[Iterable[int]]) -> None:
        self.ballots = tuple(tuple(ballot) for ballot in ballots)
        if not self.ballots or not self.ballots[0]:
            raise ValueError("A nonempty electorate and candidate set are required")
        self.n = len(self.ballots)
        self.m = len(self.ballots[0])
        self.full = (1 << self.m) - 1
        expected = set(range(self.m))
        prefixes = []
        for ballot in self.ballots:
            if (len(ballot) != self.m or any(type(c) is not int for c in ballot)
                    or set(ballot) != expected):
                raise ValueError("Each ballot must be a permutation of the axis")
            row = [0]
            for candidate in ballot:
                prefix = row[-1] | (1 << candidate)
                left = (prefix & -prefix).bit_length() - 1
                right = prefix.bit_length() - 1
                if prefix.bit_count() != right - left + 1:
                    raise ValueError("Every ballot prefix must be an axis interval")
                row.append(prefix)
            prefixes.append(tuple(row))
        self.prefixes = tuple(prefixes)

    def check_k(self, k: int) -> None:
        if type(k) is not int or not 1 <= k <= self.m:
            raise ValueError("Committee size must be between 1 and m")

    def check_committee(self, committee: int, k: int) -> None:
        if (type(committee) is not int or committee < 0
                or committee & ~self.full or committee.bit_count() != k):
            raise ValueError("Committee must contain exactly k axis candidates")


@dataclass(frozen=True, slots=True)
class GroupRow:
    rank: int
    voters: int
    size: int
    common: int
    union: int


@dataclass(frozen=True, slots=True)
class LiteralWitness:
    rank: int
    voters: int
    omitted_common: int
    union: int
    ell: int


class LiteralGroups:
    """Literal prefix unions/intersections for every nonempty voter subset."""

    def __init__(self, profile: Profile) -> None:
        self.profile = profile
        rows = []
        for rank in range(1, profile.m + 1):
            unions = [0] * (1 << profile.n)
            commons = [profile.full] * (1 << profile.n)
            for voters in range(1, 1 << profile.n):
                bit = voters & -voters
                previous = voters ^ bit
                voter = bit.bit_length() - 1
                prefix = profile.prefixes[voter][rank]
                unions[voters] = unions[previous] | prefix
                commons[voters] = commons[previous] & prefix
                rows.append(GroupRow(rank, voters, voters.bit_count(),
                                     commons[voters], unions[voters]))
        self.rows = tuple(rows)


class LiteralOracle:
    def __init__(self, groups: LiteralGroups, k: int) -> None:
        self.profile = groups.profile
        self.profile.check_k(k)
        self.k = k
        self.rows = groups.rows
        self.requirements = tuple((row, k * row.size // self.profile.n)
                                  for row in self.rows
                                  if row.common and k * row.size >= self.profile.n)
        self.calls = 0

    def bad(self, committee: int) -> LiteralWitness | None:
        self.profile.check_committee(committee, self.k)
        self.calls += 1
        for row, quota in self.requirements:
            omitted = row.common & ~committee
            if omitted:
                winners = (row.union & committee).bit_count()
                if winners < quota:
                    return LiteralWitness(row.rank, row.voters, omitted,
                                          row.union, winners + 1)
        return None

    def row_bad(self, committee: int, rank: int, voters: int) -> bool:
        self.profile.check_committee(committee, self.k)
        for row in self.rows:
            if (row.rank, row.voters) == (rank, voters):
                winners = (row.union & committee).bit_count()
                return bool(row.common & ~committee) and (
                    self.k * row.size >= self.profile.n * (winners + 1))
        raise ValueError("Unknown rank or voter group")


@dataclass(frozen=True, slots=True)
class Demand:
    rank: int
    anchor: int
    left: int
    right: int
    interval: int
    voters: int
    size: int


def interval_demands(profile: Profile) -> tuple[Demand, ...]:
    """Enumerate all ranks, all closed axis intervals, and all anchors in them."""
    demands = []
    for rank in range(1, profile.m + 1):
        for anchor in range(profile.m):
            anchor_bit = 1 << anchor
            for left in range(anchor + 1):
                for right in range(anchor, profile.m):
                    interval = interval_mask(left, right)
                    voters = 0
                    for voter, prefixes in enumerate(profile.prefixes):
                        prefix = prefixes[rank]
                        if prefix & anchor_bit and not prefix & ~interval:
                            voters |= 1 << voter
                    if voters:
                        demands.append(Demand(rank, anchor, left, right, interval,
                                              voters, voters.bit_count()))
    return tuple(demands)


class DemandOracle:
    def __init__(self, profile: Profile, demands: tuple[Demand, ...], k: int) -> None:
        profile.check_k(k)
        self.profile = profile
        self.k = k
        self.demands = tuple(d for d in demands if k * d.size >= profile.n)
        self.cache: dict[int, Demand | None] = {}

    def bad(self, selected: int) -> Demand | None:
        # Partial fixed sets are allowed. Validate before consulting the cache.
        if type(selected) is not int or selected < 0 or selected >= 1 << self.profile.m:
            raise ValueError("Candidate mask is outside the axis")
        if selected in self.cache:
            return self.cache[selected]
        for demand in self.demands:
            if not selected & (1 << demand.anchor):
                winners = (selected & demand.interval).bit_count()
                if self.k * demand.size >= self.profile.n * (winners + 1):
                    self.cache[selected] = demand
                    return demand
        self.cache[selected] = None
        return None

    def canonical(self) -> tuple[tuple[Demand, ...], int]:
        fixed = 0
        records = []
        while True:
            demand = self.bad(fixed)
            if demand is None:
                break
            require(not records or records[-1].rank <= demand.rank,
                    "Greedy demand ranks decreased")
            records.append(demand)
            fixed |= 1 << demand.anchor
            require(fixed.bit_count() <= self.k, "Greedy list exceeded k")
        canonical = fixed
        for candidate in range(self.profile.m):
            if canonical.bit_count() == self.k:
                break
            canonical |= 1 << candidate
        self.profile.check_committee(canonical, self.k)
        require(self.bad(canonical) is None, "Canonical committee failed demands")
        return tuple(records), canonical


@dataclass(frozen=True, slots=True)
class Step:
    anchor: int | None
    after: int


def construct_path(oracle: DemandOracle, records: tuple[Demand, ...],
                   canonical: int, start: int) -> tuple[list[Step], int]:
    profile, k = oracle.profile, oracle.k
    profile.check_committee(start, k)
    require(oracle.bad(start) is None, "Path start failed interval demands")
    committee = start
    fixed = 0
    steps: list[Step] = []
    trials = 0
    bound = k * k * (profile.m - 1) + k
    for record in records:
        q = record.anchor
        while not committee & (1 << q):
            next_committee = None
            for winner in positions(committee & ~fixed):
                direction = 1 if q > winner else -1
                vacancy = winner + direction
                while committee & (1 << vacancy):
                    vacancy += direction
                require(0 <= vacancy < profile.m
                        and abs(vacancy - q) < abs(winner - q),
                        "Nearest vacancy did not lie toward the anchor")
                trials += 1
                candidate = (committee ^ (1 << winner)) | (1 << vacancy)
                if oracle.bad(candidate) is None:
                    next_committee = candidate
                    break
            require(next_committee is not None, "All nearest-vacancy moves failed")
            committee = next_committee
            steps.append(Step(q, committee))
            require(len(steps) <= bound, "Construction exceeded its path bound")
        fixed |= 1 << q
    for missing in positions(canonical & ~committee):
        extras = committee & ~canonical
        require(bool(extras), "Completion had no removable winner")
        removed = extras & -extras
        committee = (committee ^ removed) | (1 << missing)
        steps.append(Step(None, committee))
    require(committee == canonical, "Construction missed the canonical committee")
    return steps, trials


def validate_path(literal: LiteralOracle, records: tuple[Demand, ...],
                  canonical: int, start: int, steps: list[Step]) -> int:
    """Replay the path using literal groups and an independent move check."""
    profile, k = literal.profile, literal.k
    require(literal.bad(start) is None, "Path start failed literal rank-PJR+")
    committee, fixed, index, nonadjacent = start, 0, 0, 0
    for record in records:
        q = record.anchor
        phase_steps = 0
        while not committee & (1 << q):
            require(index < len(steps), "Insertion path ended prematurely")
            step = steps[index]
            require(step.anchor == q, "Path inserted anchors out of order")
            after = step.after
            profile.check_committee(after, k)
            removed, added = committee & ~after, after & ~committee
            require(removed.bit_count() == added.bit_count() == 1,
                    "A path edge was not one-for-one")
            require(after & fixed == fixed and not removed & fixed,
                    "A path edge removed a fixed candidate")
            winner, vacancy = removed.bit_length() - 1, added.bit_length() - 1
            require((winner < vacancy <= q) or (q <= vacancy < winner),
                    "Replacement was not toward the current anchor")
            between = range(min(winner, vacancy) + 1, max(winner, vacancy))
            require(all(committee & (1 << seat) for seat in between),
                    "Replacement skipped a nearer vacant seat")
            before_potential = sum(abs(seat - q) for seat in positions(committee))
            after_potential = sum(abs(seat - q) for seat in positions(after))
            require(after_potential < before_potential, "Phase potential failed")
            require(literal.bad(after) is None, "Path step failed literal rank-PJR+")
            nonadjacent += int(abs(winner - vacancy) > 1)
            committee = after
            index += 1
            phase_steps += 1
            require(phase_steps <= k * (profile.m - 1), "Insertion phase too long")
        fixed |= 1 << q
    while committee != canonical:
        require(index < len(steps), "Completion path ended prematurely")
        step = steps[index]
        require(step.anchor is None, "Unexpected insertion after the greedy list")
        after = step.after
        profile.check_committee(after, k)
        removed, added = committee & ~after, after & ~committee
        require(removed.bit_count() == added.bit_count() == 1,
                "A completion edge was not one-for-one")
        require(after & fixed == fixed and not removed & canonical
                and added & canonical == added, "Invalid canonical completion swap")
        require(literal.bad(after) is None, "Completion step failed literal rank-PJR+")
        committee = after
        index += 1
    require(index == len(steps), "Path had unused steps")
    require(len(steps) <= k * k * (profile.m - 1) + k,
            "Path exceeded the one-endpoint bound")
    return nonadjacent


def single_peaked_orders(m: int) -> tuple[tuple[int, ...], ...]:
    """Generate orders by repeatedly removing an axis endpoint as worst."""
    orders = []

    def remove(left: int, right: int, worst_first: tuple[int, ...]) -> None:
        if left == right:
            orders.append((left,) + tuple(reversed(worst_first)))
        else:
            remove(left + 1, right, worst_first + (left,))
            remove(left, right - 1, worst_first + (right,))

    remove(0, m - 1, ())
    return tuple(sorted(orders))


def no_valley(order: tuple[int, ...]) -> bool:
    ranks = {candidate: rank for rank, candidate in enumerate(order)}
    return all(not (ranks[left] < ranks[middle] and ranks[right] < ranks[middle])
               for left, middle, right in combinations(range(len(order)), 3))


def check_order_generation() -> dict[str, int]:
    result = {}
    for m in range(1, 6):
        orders = single_peaked_orders(m)
        reference = tuple(order for order in permutations(range(m)) if no_valley(order))
        require(orders == reference and len(orders) == 1 << (m - 1),
                "Single-peaked order enumeration was not exhaustive")
        result[str(m)] = len(orders)
    return result


def verify_case(profile: Profile, groups: LiteralGroups, demands: tuple[Demand, ...],
                k: int, trace: object) -> tuple[dict[str, int], dict[int, bool]]:
    literal = LiteralOracle(groups, k)
    interval = DemandOracle(profile, demands, k)
    records, canonical = interval.canonical()
    require(literal.bad(canonical) is None, "Canonical committee failed literal axiom")
    require(len({d.anchor for d in records}) == len(records), "Repeated fixed anchor")
    fixed = mask_of(d.anchor for d in records)
    feasible = {}
    stats = {"cases": 1, "committees": 0, "feasible_committees": 0,
             "paths": 0, "path_steps": 0, "move_trials": 0,
             "nonadjacent_steps": 0, "equal_rank_pairs": 0,
             "maximum_path_steps": 0, "maximum_install_steps": 0,
             "fractional_voter_mass_cases": int(k % profile.n != 0),
             "nonintegral_quota_cases": int(profile.n % k != 0),
             "k_one_cases": int(k == 1), "k_full_cases": int(k == profile.m),
             "interior_k_cases": int(1 < k < profile.m),
             "completion_slack_cases": int(len(records) < k)}
    stats["equal_rank_pairs"] = sum(a.rank == b.rank for a, b in zip(records, records[1:]))
    trace.update(repr((profile.ballots, k, tuple((d.rank, d.anchor) for d in records),
                       canonical)).encode("ascii"))
    for committee in committee_masks(profile.m, k):
        by_groups = literal.bad(committee) is None
        by_intervals = interval.bad(committee) is None
        require(by_groups == by_intervals, "Literal and interval feasibility disagreed")
        require(not (committee & fixed == fixed) or by_groups,
                "A completion of the greedy list was infeasible")
        feasible[committee] = by_groups
        stats["committees"] += 1
        trace.update(f"C{committee}:{int(by_groups)};".encode("ascii"))
    for committee, is_feasible in feasible.items():
        if is_feasible:
            steps, trials = construct_path(interval, records, canonical, committee)
            nonadjacent = validate_path(literal, records, canonical, committee, steps)
            stats["feasible_committees"] += 1
            stats["paths"] += 1
            stats["path_steps"] += len(steps)
            installed = sum(step.anchor is not None for step in steps)
            completion = steps[installed - 1].after if installed else committee
            require(completion & fixed == fixed and feasible[completion],
                    "Insertion prefix did not end at a valid completion")
            stats["maximum_install_steps"] = max(stats["maximum_install_steps"], installed)
            stats["maximum_path_steps"] = max(stats["maximum_path_steps"], len(steps))
            stats["move_trials"] += trials
            stats["nonadjacent_steps"] += nonadjacent
            trace.update(repr((committee, tuple((s.anchor, s.after) for s in steps))).encode("ascii"))
    stats["literal_checks"] = literal.calls
    stats["literal_group_rank_rows"] = len(groups.rows)
    require(bool(stats["feasible_committees"]), "No feasible committee existed")
    require(2 * stats["maximum_install_steps"] + k <= 2 * k * k * (profile.m - 1) + k,
            "The two insertions and direct completion exceeded the theorem bound")
    require(2 * stats["maximum_path_steps"] <= 2 * k * k * (profile.m - 1) + 2 * k,
            "Canonical paths exceeded the stated diameter bound")
    return stats, feasible


def add_counts(total: dict[str, int], part: dict[str, int]) -> None:
    for key, value in part.items():
        total[key] = max(total.get(key, 0), value) if key.startswith("maximum_") else total.get(key, 0) + value


def exhaustive_profiles(trace: object) -> dict[str, object]:
    total: dict[str, int] = {}
    domains = []
    for m, max_n in ((1, 4), (2, 4), (3, 4), (4, 4), (5, 3)):
        orders = single_peaked_orders(m)
        for n in range(1, max_n + 1):
            profiles = 0
            for ballots in combinations_with_replacement(orders, n):
                profile = Profile(ballots)
                groups = LiteralGroups(profile)
                demands = interval_demands(profile)
                for k in range(1, m + 1):
                    stats, _ = verify_case(profile, groups, demands, k, trace)
                    add_counts(total, stats)
                profiles += 1
            domains.append({"m": m, "n": n, "anonymous_profiles": profiles})
    require(total["fractional_voter_mass_cases"] > 0
            and total["nonintegral_quota_cases"] > 0 and total["equal_rank_pairs"] > 0,
            "Fractional quotas or equal-rank demands were not exercised")
    require(total["k_one_cases"] > 0 and total["k_full_cases"] > 0,
            "Boundary committee sizes were not exercised")
    require(total["nonadjacent_steps"] > 0, "Nearest vacancies never crossed winners")
    return {"domains": domains, "totals": total}


def six_voter_profile() -> Profile:
    left_prefixes = ((6, 7, 8, 9, 10, 5), (8, 7, 6, 9, 10, 5),
                     (2, 3, 4, 5, 6, 1))
    left = []
    for prefix in left_prefixes:
        completion = tuple(range(min(prefix) - 1, 0, -1)) + tuple(range(max(prefix) + 1, 17))
        left.append(tuple(c - 1 for c in prefix + completion))
    right = [tuple(15 - c for c in ballot) for ballot in left]
    return Profile(left + right)


def graph_distances(start: int, feasible: dict[int, bool], m: int) -> dict[int, int]:
    distances = {start: 0}
    queue = deque([start])
    full = (1 << m) - 1
    while queue:
        committee = queue.popleft()
        for removed in positions(committee):
            for added in positions(full & ~committee):
                neighbor = (committee ^ (1 << removed)) | (1 << added)
                if feasible[neighbor] and neighbor not in distances:
                    distances[neighbor] = distances[committee] + 1
                    queue.append(neighbor)
    return distances


def check_six_voter_example(trace: object) -> dict[str, object]:
    profile = six_voter_profile()
    groups = LiteralGroups(profile)
    stats, feasible = verify_case(profile, groups, interval_demands(profile), 4, trace)
    literal = LiteralOracle(groups, 4)
    shown = ((1, 8, 9, 16), (6, 8, 9, 16), (6, 8, 11, 16), (1, 6, 11, 16))
    path = tuple(mask_of(c - 1 for c in committee) for committee in shown)
    for committee in path:
        require(literal.bad(committee) is None, "Displayed example path was infeasible")
    for before, after in zip(path, path[1:]):
        require((before & ~after).bit_count() == (after & ~before).bit_count() == 1,
                "Displayed example path contained a non-swap")
    require((path[0] & ~path[-1]).bit_count() == 2, "Example endpoints had wrong difference")
    blocked = ((8, 11, 2, 0b000011), (9, 6, 2, 0b011000),
               (8, 6, 5, 0b111000), (9, 11, 5, 0b000111))
    for removed, added, rank, voters in blocked:
        committee = (path[0] ^ (1 << (removed - 1))) | (1 << (added - 1))
        require(literal.row_bad(committee, rank, voters), "A claimed obstruction was absent")
        require(literal.bad(committee) is not None, "A two-swap first step was feasible")
    distances = graph_distances(path[0], feasible, profile.m)
    require(distances.get(path[-1]) == 3, "Example graph distance was not three")
    require(len(distances) == stats["feasible_committees"], "Example feasible graph disconnected")
    return {"candidates": 16, "voters": 6, "k": 4, "counts": stats,
            "displayed_path": shown, "unrestricted_distance": 2,
            "rank_pjr_plus_distance": distances[path[-1]],
            "theorem_diameter_bound": 2 * 4 * 4 * (16 - 1) + 4,
            "via_canonical_committee_bound": 2 * 4 * 4 * (16 - 1) + 2 * 4,
            "blocked_two_swap_first_steps": len(blocked),
            "reachable_feasible_committees": len(distances)}


def expect_value_error(call: Callable[[], object], label: str) -> None:
    try:
        call()
    except ValueError:
        return
    raise VerificationError(f"Invalid input was accepted: {label}")


def expect_verification_error(call: Callable[[], object], expected: str) -> None:
    try:
        call()
    except VerificationError as error:
        require(str(error) == expected, "A rejection control failed for the wrong reason")
        return
    raise VerificationError("A corrupted path was accepted")


def controls() -> dict[str, object]:
    # A selected common anchor exempts a group even if its union has too few winners.
    profile = Profile(((2, 1, 0, 3, 4), (2, 3, 4, 1, 0)))
    groups = LiteralGroups(profile)
    literal = LiteralOracle(groups, 2)
    committee = mask_of((0, 2))
    require(literal.bad(committee) is None, "Omitted-anchor positive control failed")
    selected_anchor_row = next(row for row in groups.rows if row.rank == 2 and row.voters == 3)
    require(selected_anchor_row.common == 1 << 2
            and not selected_anchor_row.common & ~committee
            and (selected_anchor_row.union & committee).bit_count() == 1,
            "Selected-anchor control did not isolate the omission condition")
    require(2 * selected_anchor_row.size >= profile.n * 2,
            "Omitted-anchor mutant did not reject the positive control")
    demands = interval_demands(profile)
    partial = DemandOracle(profile, demands, 2)
    partial.bad(0)
    partial.bad(1)
    invalid_partial = (-1, 1 << profile.m, True, 0.0)
    for mask in invalid_partial:
        expect_value_error(lambda: partial.bad(mask), "invalid partial committee mask")
    selected_demand = next(d for d in demands if (d.rank, d.anchor, d.left, d.right) == (2, 2, 1, 3))
    require(selected_demand.size == 2 and DemandOracle(profile, demands, 2).bad(committee) is None,
            "Interval oracle ignored the selected-anchor exemption")

    # Replacing >= by > accepts this infeasible committee at every rank.
    equality = Profile(((0, 1, 2), (2, 1, 0)))
    equality_groups = LiteralGroups(equality)
    equality_literal = LiteralOracle(equality_groups, 2)
    equality_committee = mask_of((1, 2))
    witness = equality_literal.bad(equality_committee)
    require(witness is not None and witness.rank == 1 and witness.ell == 1,
            "Quota equality was not rejected")
    require(2 * witness.voters.bit_count() == equality.n * witness.ell
            and DemandOracle(equality, interval_demands(equality), 2).bad(equality_committee) is not None,
            "Quota equality did not fail both independent oracles")
    mutant_bad = any(row.common & ~equality_committee
                     and 2 * row.size > equality.n * ((row.union & equality_committee).bit_count() + 1)
                     for row in equality_groups.rows)
    require(not mutant_bad, "Strict-quota mutant did not accept its negative control")
    tie_records, _ = DemandOracle(equality, interval_demands(equality), 2).canonical()
    require(tuple((d.rank, d.anchor) for d in tie_records) == ((1, 0), (1, 2)),
            "Equal-rank tie ordering changed")

    fraction = Profile(((0, 1, 2), (0, 1, 2), (2, 1, 0)))
    fraction_literal = LiteralOracle(LiteralGroups(fraction), 2)
    require(fraction_literal.row_bad(mask_of((1, 2)), 1, 0b011),
            "Fractional mass 4/3 did not impose one winner")
    slack = Profile(((0, 1, 2, 3), (0, 1, 2, 3), (3, 2, 1, 0)))
    slack_literal = LiteralOracle(LiteralGroups(slack), 2)
    slack_committee = mask_of((0, 3))
    require(slack_literal.bad(slack_committee) is None, "Strict-slack profile was infeasible")
    slack_demands = interval_demands(slack)
    slack_row = next(d for d in slack_demands if (d.rank, d.anchor, d.left, d.right) == (2, 1, 0, 1))
    slack_margin = Fraction((slack_committee & slack_row.interval).bit_count() + 1) - Fraction(2 * slack_row.size, slack.n)
    require(slack_margin == Fraction(2, 3) and not slack_committee & (1 << slack_row.anchor)
            and DemandOracle(slack, slack_demands, 2).bad(slack_committee) is None,
            "Fractional strict-slack control did not have the expected margin")
    exact_comparisons = equalities = strict_slack = 0
    for n in range(1, 8):
        for k in range(1, 8):
            for size in range(n + 1):
                mass = Fraction(k * size, n)
                for winners in range(k + 1):
                    threshold = winners + 1
                    require((k * size >= n * threshold) == (mass >= threshold),
                            "Integer quota comparison differed from exact fractions")
                    require((winners < k * size // n) == (mass >= threshold),
                            "Largest-ell reduction differed from exact fractions")
                    exact_comparisons += 1
                    equalities += int(mass == threshold)
                    strict_slack += int(mass < threshold)
    require(equalities > 0 and strict_slack > 0, "Quota equality or strict slack missing")

    # The packing-only abstraction has an isolated feasible committee.
    abstract = ((0, interval_mask(0, 3)), (3, interval_mask(1, 5)),
                (6, interval_mask(4, 8)), (9, interval_mask(6, 9)))

    def abstract_ok(selected: int) -> bool:
        return all(selected & (1 << anchor) or (selected & interval).bit_count() >= 2
                   for anchor, interval in abstract)

    isolated = mask_of((0, 4, 5, 9))
    other = mask_of((0, 3, 6, 9))
    require(abstract_ok(isolated) and abstract_ok(other), "Abstract feasible examples failed")
    abstract_neighbors = 0
    for removed in positions(isolated):
        for added in positions(((1 << 10) - 1) & ~isolated):
            neighbor = (isolated ^ (1 << removed)) | (1 << added)
            require(not abstract_ok(neighbor), "Abstract committee was not isolated")
            abstract_neighbors += 1

    invalid = (
        (lambda: Profile(()), "empty electorate"),
        (lambda: Profile(((),)), "empty axis"),
        (lambda: Profile(((0, 0),)), "duplicate candidate"),
        (lambda: Profile(((0, 2),)), "candidate outside axis"),
        (lambda: Profile(((0, 1), (0,))), "inconsistent ballot length"),
        (lambda: Profile(((0, 2, 1),)), "non-single-peaked ballot"),
        (lambda: Profile(((False,),)), "noninteger candidate"),
        (lambda: equality.check_k(0), "zero committee size"),
        (lambda: equality.check_k(4), "oversized committee"),
        (lambda: equality_literal.bad(-1), "negative committee"),
        (lambda: equality_literal.bad(1), "wrong committee size"),
        (lambda: equality_literal.bad((1 << 1) | (1 << 3)), "out-of-axis committee"),
    )
    for call, label in invalid:
        expect_value_error(call, label)

    # Every singleton is feasible here, so corrupted paths reach the move checks.
    path_profile = Profile(((0, 1, 2, 3), (3, 2, 1, 0)))
    path_literal = LiteralOracle(LiteralGroups(path_profile), 1)
    records, canonical = DemandOracle(path_profile, interval_demands(path_profile), 1).canonical()
    require(canonical == 1 << 1 and path_literal.bad(1 << 3) is None,
            "Corrupted-path control did not have its feasible start")
    expect_verification_error(
        lambda: validate_path(path_literal, records, canonical, 1 << 3, [Step(1, 1 << 1)]),
        "Replacement skipped a nearer vacant seat")
    expect_verification_error(
        lambda: validate_path(path_literal, records, canonical, 1 << 3, [Step(0, 1 << 2)]),
        "Path inserted anchors out of order")
    fixed_profile = Profile(((0, 1, 2, 3, 4), (1, 0, 2, 3, 4),
                             (3, 4, 2, 1, 0), (4, 3, 2, 1, 0)))
    fixed_literal = LiteralOracle(LiteralGroups(fixed_profile), 2)
    fixed_records, fixed_canonical = DemandOracle(fixed_profile, interval_demands(fixed_profile), 2).canonical()
    fixed_start = mask_of((0, 4))
    require(tuple(d.anchor for d in fixed_records) == (0, 3)
            and fixed_literal.bad(fixed_start) is None,
            "Fixed-seat control did not have the intended prefix")
    expect_verification_error(
        lambda: validate_path(fixed_literal, fixed_records, fixed_canonical, fixed_start,
                              [Step(3, mask_of((3, 4)))]),
        "A path edge removed a fixed candidate")
    # Full-rank demands force the actual greedy list to have k members. Exercise
    # the optional completion code separately with an empty fixed list in a
    # profile for which every singleton committee is feasible.
    completion_steps, _ = construct_path(
        DemandOracle(path_profile, interval_demands(path_profile), 1), (), canonical, 1 << 3)
    validate_path(path_literal, (), canonical, 1 << 3, completion_steps)
    require(len(completion_steps) == 1 and completion_steps[0].anchor is None,
            "Optional completion branch was not exercised")
    return {"omitted_anchor_mutant_detected": True, "strict_quota_mutant_detected": True,
            "fractional_mass": "4/3", "equal_rank_anchors": [0, 2],
            "strict_slack_profile_margin": str(slack_margin),
            "exact_fraction_comparisons": exact_comparisons,
            "quota_equalities": equalities, "strict_slack_comparisons": strict_slack,
            "abstract_isolated_neighbors_rejected": abstract_neighbors,
            "invalid_partial_masks_rejected": len(invalid_partial),
            "invalid_inputs_rejected": len(invalid), "corrupted_paths_rejected": 3,
            "optional_completion_checks": 1}


def run_suite() -> dict[str, object]:
    trace = hashlib.sha256()
    orders = check_order_generation()
    checks = controls()
    exhaustive = exhaustive_profiles(trace)
    six_voter = check_six_voter_example(trace)
    return {"result": "PASS", "single_peaked_order_counts": orders,
            "controls": checks, "exhaustive": exhaustive, "six_voter": six_voter,
            "trace_sha256": trace.hexdigest()}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n", 1)[0])
    parser.parse_args()
    try:
        result = run_suite()
    except (VerificationError, ValueError) as error:
        print(json.dumps({"result": "FAIL", "error": str(error)}, sort_keys=True), file=sys.stderr)
        return 1
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
