#!/usr/bin/env python3
"""Bounded, exact checks of the variable first group in RANGE.md."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import accumulate
from math import prod
import sys


class CheckFailure(Exception):
    pass


def need(condition: bool, message: str) -> None:
    if not condition:
        raise CheckFailure(message)


@dataclass
class Group:
    stage: int
    size: int
    selector: int | None
    xs: tuple[int, ...]
    y: int
    u: int


@dataclass
class Game:
    g: int
    k: int
    terminal_pair: bool
    capacities: tuple[int, ...]
    weights: tuple[int, ...]
    quota: int
    digits: tuple[tuple[int, ...], ...]
    targets: tuple[int, ...]
    expected: tuple[tuple[int, ...], ...]
    base: int

    def direct(self, counts: tuple[int, ...]) -> bool:
        values = tuple(sum(a * x for a, x in zip(row, counts))
                       for row in self.digits)
        return values <= self.targets


def construct(g: int, k: int, terminal_pair: bool = False) -> Game:
    need(g >= 1 and 1 <= k <= 2 * g + 3, "invalid parameters")
    capacities: list[int] = []

    def column(capacity: int = 1) -> int:
        result = len(capacities)
        capacities.append(capacity)
        return result

    groups: list[Group] = []
    special: tuple[int, ...] = ()
    if k <= 2:
        special = ((column(),) if k == 2 else ()) + (column(2),)
    elif k == 3:
        special = (column(2), column(), column(2))

    for stage in range(1, g + 1):
        if stage == 1 and k <= 3:
            continue
        size = k // 2 if stage == 1 else g + 2 - stage
        selector = column() if stage > 1 or k % 2 else None
        xs = tuple(column() for _ in range(2 * size - 1))
        groups.append(Group(stage, size, selector, xs, column(), column(2)))
    tail = ((column(), column()) if terminal_pair else
            (column(), column(2), column(2), column()))
    width = len(capacities)
    digits: list[list[int]] = []
    targets: list[int] = []

    def digit(terms: list[tuple[int, int]], target: int) -> None:
        coefficients = [0] * width
        for index, value in terms:
            coefficients[index] += value
        digits.append(coefficients)
        targets.append(target)

    if k <= 2:
        if k == 2:
            digit([(special[0], 1)], 0)
        digit([(special[-1], 1)], 1)
    elif k == 3:
        digit(list(zip(special, (11, 10, 6))), 21)

    for group in groups:
        if group.selector is not None:
            digit([(group.selector, 1)], 0)
        digit([(x, 11) for x in group.xs] +
              [(group.xs[0], 2), (group.y, 10), (group.u, 6)],
              11 * (group.size - 1) + 10)
        terms = []
        active = 0
        for earlier in groups:
            if earlier.stage >= group.stage:
                continue
            # Stages are numbered from one; retain the central equal pair.
            if earlier.stage == 1 and group.stage >= earlier.size:
                continue
            distance = group.stage - earlier.stage
            terms += [(earlier.xs[distance], 1),
                      (earlier.xs[2 * earlier.size - distance - 1], -1)]
            active += 1
        digit(terms, -active)
    digit(list(zip(tail, (1, 0) if terminal_pair else (4, 2, 1, 0))),
          0 if terminal_pair else 3)

    base = 100 * (sum(capacities) + 1)
    for coefficients, target in zip(digits, targets):
        low = sum(min(0, a) * n for a, n in zip(coefficients, capacities))
        high = sum(max(0, a) * n for a, n in zip(coefficients, capacities))
        need(max(abs(low - target), abs(high - target)) < base // 2,
             "base does not separate the digits")
    raw_weights = [0] * width
    quota = 0
    for coefficients, target in zip(digits, targets):
        raw_weights = [base * w + a for w, a in zip(raw_weights, coefficients)]
        quota = base * quota + target
    need(all(w >= 0 for w in raw_weights), "negative voter weight")
    need(all(a >= b for a, b in zip(raw_weights, raw_weights[1:])),
         "displayed voter order is not decreasing")

    merged: list[list[int]] = []
    for index, weight in enumerate(raw_weights):
        if merged and raw_weights[merged[-1][0]] == weight:
            need(all(row[index] == row[merged[-1][0]] for row in digits),
                 "equal encoded weights have different digits")
            merged[-1].append(index)
        else:
            merged.append([index])
    weights = tuple(raw_weights[indices[0]] for indices in merged)
    bounds = tuple(sum(capacities[index] for index in indices) for indices in merged)
    compact_digits = tuple(tuple(row[indices[0]] for indices in merged) for row in digits)

    expected = []
    for first_strict in range(1, g + 2):
        row = [0] * width
        if k <= 2:
            row[special[-1]] = int(first_strict > 1)
        elif k == 3:
            for index, value in zip(special, (1, 0, 1) if first_strict == 1 else (1, 1, 0)):
                row[index] = value
        for group in groups:
            if group.stage > first_strict:
                for index in group.xs + (group.y, group.u):
                    row[index] = capacities[index]
                if group.selector is not None:
                    row[group.selector] = 1
            elif group.stage == first_strict:
                for index in group.xs[:group.size - 1]:
                    row[index] = 1
                row[group.u] = 1
            else:
                distance = min(first_strict - group.stage, group.size - 1)
                pattern = ([0] * distance + [1] * (group.size - distance) +
                           [0] * (group.size - distance) + [1] * (distance - 1))
                need(len(pattern) == len(group.xs), "bad equality pattern length")
                for index, value in zip(group.xs, pattern):
                    row[index] = value
                row[group.y] = 1
        tail_row = (tuple(capacities[index] for index in tail) if first_strict <= g else
                    ((0, 1) if terminal_pair else (0, 1, 1, 1)))
        for index, value in zip(tail, tail_row):
            row[index] = value
        expected.append(tuple(sum(row[index] for index in indices) for indices in merged))
    return Game(g, k, terminal_pair, bounds, weights, quota, compact_digits, tuple(targets),
                tuple(expected), base)


def enumerate_box(game: Game, cap: int, direct_all: bool) -> tuple[set[tuple[int, ...]], int, int]:
    bounds, weights, quota = game.capacities, game.weights, game.quota
    profiles = prod(n + 1 for n in bounds)
    need(profiles <= cap, f"profile cap: {profiles} > {cap}")
    counts = [0] * len(bounds)
    maximal: set[tuple[int, ...]] = set()
    visited = 0
    winning = 0
    width = len(bounds)

    def visit(position: int, score: int) -> None:
        nonlocal visited, winning
        if position < width:
            for count in range(bounds[position] + 1):
                counts[position] = count
                visit(position + 1, score + count * weights[position])
            return
        visited += 1
        wins = score <= quota
        if direct_all:
            need(game.direct(tuple(counts)) == wins, "digit/scalar disagreement in box")
        if not wins:
            return
        winning += 1
        for index in range(width - 1, -1, -1):
            if counts[index] < bounds[index]:
                if score + weights[index] <= quota:
                    return
                break
        for index in range(width - 1):
            if (counts[index] < bounds[index] and counts[index + 1] > 0 and
                    score + weights[index] - weights[index + 1] <= quota):
                return
        maximal.add(tuple(counts))

    visit(0, 0)
    need(visited == profiles, "count-box traversal incomplete")
    return maximal, visited, winning


def check(game: Game, cap: int) -> tuple[int, int]:
    label = f"g={game.g} k={game.k} terminal={2 if game.terminal_pair else 6}"
    expected_types = (game.g + 1) ** 2 + game.k - 2 * game.terminal_pair
    need(len(game.weights) == expected_types, f"{label}: numerical weight class count")
    need(len(set(game.expected)) == game.g + 1, f"{label}: repeated proposed rows")
    prefixes = [tuple(accumulate(row)) for row in game.expected]
    for i, first in enumerate(prefixes):
        for j, second in enumerate(prefixes):
            if i != j:
                need(not all(a <= b for a, b in zip(first, second)),
                     f"{label}: proposed rows comparable")
    for row in game.expected:
        need(game.direct(row), f"{label}: proposed row loses by direct digits")
        need(sum(a * b for a, b in zip(row, game.weights)) <= game.quota,
             f"{label}: proposed row loses by scalar arithmetic")
    maxima, profiles, winners = enumerate_box(game, cap, game.g == 1)
    need(maxima == set(game.expected),
         f"{label}: wrong exact maximal rows; found={sorted(maxima)} expected={game.expected}")

    for boundary in range(len(game.weights) - 1):
        witnessed = False
        for row in maxima:
            if row[boundary] >= game.capacities[boundary] or row[boundary + 1] == 0:
                continue
            shifted = list(row)
            shifted[boundary] += 1
            shifted[boundary + 1] -= 1
            shifted_tuple = tuple(shifted)
            scalar_loses = sum(a * b for a, b in zip(shifted, game.weights)) > game.quota
            need(scalar_loses == (not game.direct(shifted_tuple)),
                 f"{label}: boundary digit/scalar disagreement")
            if scalar_loses:
                witnessed = True
                break
        need(witnessed, f"{label}: no intrinsic strictness witness at boundary {boundary + 1}")

    full = game.capacities
    need(game.direct(tuple(0 for _ in full)), f"{label}: grand coalition loses")
    need(not game.direct(full), f"{label}: empty coalition wins")
    for index in range(len(full)):
        singleton = list(full)
        singleton[index] -= 1
        need(not game.direct(tuple(singleton)), f"{label}: winning singleton in class {index + 1}")
    return profiles, winners


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile-cap", type=int, default=800_000)
    parser.add_argument("--g", type=int, choices=(1, 2), help="restrict to one group count")
    args = parser.parse_args()
    total = 0
    cases = 0
    requested = [(g, k, False) for g in ((args.g,) if args.g else (1, 2))
                 for k in range(1, 2 * g + 4)]
    if args.g is None:
        requested += [(3, 1, True), (3, 2, True)]
    for g, k, terminal_pair in requested:
        game = construct(g, k, terminal_pair)
        profiles, winners = check(game, args.profile_cap)
        total += profiles
        cases += 1
        print(f"PASS g={g} k={k} terminal={2 if terminal_pair else 6} "
              f"rows={g + 1} types={len(game.weights)} profiles={profiles} winning={winners}")
    print(f"PASS cases={cases} profiles={total} cap={args.profile_cap}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except CheckFailure as error:
        print(f"FAIL {error}", file=sys.stderr)
        raise SystemExit(1)
