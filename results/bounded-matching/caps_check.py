#!/usr/bin/env python3
"""Exact finite checks for online matching with maximum degree caps.

Use Python 3.10 or later. Add --details to print small examples and controls.
Every lottery outcome uses one seed for the entire input. All fractional
quantities use Fraction. The general guarantees are proved separately. Empty neighborhoods and all input prefixes are included.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb
import sys


Q = Fraction
Neighborhood = tuple[int, ...]
Instance = tuple[Neighborhood, ...]
Output = tuple[int | None, ...]
WEIGHTS = (Q(1, 2), Q(1, 4), Q(1, 4))
TARGET = Q(3, 4)


class CheckFailure(RuntimeError):
    """A failed check, including when Python runs with -O."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise CheckFailure(message)


def mask_of(neighbors: Neighborhood) -> int:
    return sum(1 << i for i in neighbors)


def validate(instance: Instance, n: int, cap: int | None = None) -> None:
    require(n >= 0, "negative vertex count")
    visits = [0] * n
    for neighbors in instance:
        require(neighbors == tuple(sorted(set(neighbors))),
                "neighborhoods must contain distinct labels in increasing order")
        for i in neighbors:
            require(0 <= i < n, "vertex label out of range")
            visits[i] += 1
            if cap is not None:
                require(visits[i] <= cap, "input exceeds the appearance cap")


def threshold_sorted(prices: tuple[Q, ...]) -> Q:
    """At each cardinality, only the cheapest subset can be binding."""
    prefix = Q(0)
    threshold = Q(1)
    for size, price in enumerate(sorted(prices), 1):
        prefix += price
        if size >= 2:
            threshold = min(threshold, prefix / (size - 1))
    return threshold


def threshold_subsets(prices: tuple[Q, ...]) -> Q:
    """Independent exponential reference: inspect every subset constraint."""
    threshold = Q(1)
    for size in range(2, len(prices) + 1):
        for subset in combinations(prices, size):
            threshold = min(threshold, sum(subset, Q(0)) / (size - 1))
    return threshold


def check_threshold(prices: tuple[Q, ...]) -> Q:
    v = threshold_sorted(prices)
    require(v == threshold_subsets(prices), "sorted/subset threshold mismatch")
    require(0 < v <= 1, "threshold is not in (0, 1]")
    spend = sum((max(v - price, Q(0)) for price in prices), Q(0))
    require(spend <= v, "threshold exceeds the arrival budget")
    require(v == 1 or spend == v, "subunit threshold is not tight")
    return v


def offline_optimum(instance: Instance) -> int:
    """Enumerate reachable sets of matched labels, allowing every skip."""
    states = {0}
    for neighbors in instance:
        neighborhood = mask_of(neighbors)
        following = set(states)
        for used in states:
            available = neighborhood & ~used
            while available:
                bit = available & -available
                following.add(used | bit)
                available -= bit
        states = following
    return max(state.bit_count() for state in states)


def cover_optimum(instance: Instance, n: int) -> int:
    """Independent reference: enumerate all choices of offline cover vertices.

    Every arrival touching an uncovered label must itself enter the cover.
    The minimum cover size equals the maximum bipartite matching size.
    """
    neighborhoods = tuple(map(mask_of, instance))
    return min(covered.bit_count() + sum(bool(u & ~covered) for u in neighborhoods)
               for covered in range(1 << n))


@dataclass(frozen=True)
class FractionalResult:
    mass: Q
    optimum: int
    loads: tuple[Q, ...]
    prices: tuple[Q, ...]


def check_fractional(instance: Instance, n: int, k: int,
                     *, enforce_cap: bool = True) -> FractionalResult:
    require(k >= 2, "the price policy requires k >= 2")
    validate(instance, n, k if enforce_cap else None)
    q = Q(k - 1, k) ** k
    prices = [q] * n
    loads = [Q(0)] * n
    products = [Q(1)] * n
    arrival_credits = []
    mass = Q(0)
    for neighbors in instance:
        v = check_threshold(tuple(prices[i] for i in neighbors))
        assigned = Q(0)
        increases = Q(0)
        for i in neighbors:
            before = prices[i]
            after = max(before, v)
            z = (after - before) / v
            require(1 - z == before / after, "per-edge factor identity failed")
            prices[i] = after
            loads[i] += z
            products[i] *= 1 - z
            assigned += z
            increases += after - before
            require(products[i] == q / prices[i], "price product did not telescope")
            require(q <= products[i] <= 1, "telescoping product is below q")
            require(loads[i] <= 1, "offline capacity exceeded")
            if enforce_cap:
                require((1 - loads[i] / k) ** k >= products[i],
                        "padded arithmetic/geometric mean certificate failed")
        beta = 1 - v
        require(assigned <= 1, "arrival capacity exceeded")
        require(v == 1 or assigned == 1, "subunit arrival was not filled")
        require(increases + beta == assigned, "credit increase is not assigned mass")
        arrival_credits.append(beta)
        mass += assigned
    credits = tuple(price - q for price in prices)
    require(all(credit >= 0 for credit in credits), "negative offline credit")
    require(sum(credits, Q(0)) + sum(arrival_credits, Q(0)) == mass,
            "total fractional credits differ from assigned mass")
    for neighbors, beta in zip(instance, arrival_credits):
        for i in neighbors:
            require(credits[i] + beta >= 1 - q, "fractional edge dual failed")
    optimum = offline_optimum(instance)
    require(mass >= (1 - q) * optimum, "fractional competitive inequality failed")
    return FractionalResult(mass, optimum, tuple(loads), tuple(prices))


def deterministic_policy(instance: Instance, seed: int) -> Output:
    """A fixed column, with old meaning appeared, whether matched or not."""
    require(seed in (0, 1, 2), "seed must select one of three columns")
    seen = used = 0
    output = []
    for neighbors in instance:
        neighborhood = mask_of(neighbors)
        old_free = neighborhood & seen & ~used
        fresh = tuple(i for i in neighbors if not (seen & (1 << i)))
        if old_free:
            choice = (old_free & -old_free).bit_length() - 1
        elif fresh:
            index = 0 if len(fresh) == 1 or seed == 0 else (1 if len(fresh) == 2 else seed)
            choice = fresh[index]
        else:
            choice = None
        output.append(choice)
        if choice is not None:
            used |= 1 << choice
        seen |= neighborhood
    return tuple(output)


def weighted_size(outputs: tuple[Output, ...], weights: tuple[Q, ...] = WEIGHTS) -> Q:
    require(len(outputs) == len(weights), "output/weight count mismatch")
    return sum((weight * sum(i is not None for i in output)
                for weight, output in zip(weights, outputs)), Q(0))


@dataclass(frozen=True)
class LotteryResult:
    expected: Q
    optimum: int
    outputs: tuple[Output, ...]


def check_lottery(instance: Instance, n: int) -> LotteryResult:
    validate(instance, n, 2)
    outputs = tuple(deterministic_policy(instance, seed) for seed in range(3))
    first = {}
    for time, neighbors in enumerate(instance):
        for i in neighbors:
            first.setdefault(i, time)
    x = [Q(0)] * n
    for weight, output in zip(WEIGHTS, outputs):
        require(len(output) == len(instance), "incorrect output horizon")
        used = set()
        for time, (neighbors, choice) in enumerate(zip(instance, output)):
            if choice is not None:
                require(choice in neighbors and choice not in used, "invalid matching")
                used.add(choice)
                if first[choice] == time:
                    x[choice] += weight
    alpha = tuple(max(probability - Q(1, 4), Q(0)) for probability in x)
    beta_sum = Q(0)
    for time, neighbors in enumerate(instance):
        fresh = tuple(i for i in neighbors if first[i] == time)
        old = tuple(i for i in neighbors if first[i] < time)
        p = sum((w for w, out in zip(WEIGHTS, outputs) if out[time] is not None), Q(0))
        old_match = sum((w for w, out in zip(WEIGHTS, outputs)
                         if out[time] in old), Q(0))
        fresh_credit = sum((alpha[i] for i in fresh), Q(0))
        beta = p - fresh_credit
        require(beta >= old_match >= 0, "lottery arrival credit is too small")
        if fresh:
            require(p == 1, "fresh neighbor without a certain match")
        for i in fresh:
            require(fresh_credit - alpha[i] <= Q(1, 4), "other fresh credits exceed 1/4")
        for i in old:
            require(old_match >= 1 - x[i], "free old neighbor was not served")
        for i in neighbors:
            require(alpha[i] + beta >= TARGET, "lottery edge dual failed")
        beta_sum += beta
    expected = weighted_size(outputs)
    require(sum(alpha, Q(0)) + beta_sum == expected, "lottery credits do not telescope")
    optimum = offline_optimum(instance)
    require(optimum == cover_optimum(instance, n), "offline matching/cover mismatch")
    require(expected >= TARGET * optimum, "lottery competitive inequality failed")
    return LotteryResult(expected, optimum, outputs)


def all_instances(n: int, horizon: int, cap: int):
    """All ordered neighborhood sequences up to the horizon, with empty rows."""
    neighborhoods = tuple(tuple(i for i in range(n) if mask & (1 << i))
                          for mask in range(1 << n))
    visits = [0] * n
    prefix = []

    def visit():
        yield tuple(prefix)
        if len(prefix) == horizon:
            return
        for neighbors in neighborhoods:
            if all(visits[i] < cap for i in neighbors):
                for i in neighbors:
                    visits[i] += 1
                prefix.append(neighbors)
                yield from visit()
                prefix.pop()
                for i in neighbors:
                    visits[i] -= 1

    yield from visit()


def expected_count(n: int, horizon: int, cap: int) -> int:
    # Each label independently chooses its at-most-cap appearance times.
    return sum(sum(comb(t, j) for j in range(min(t, cap) + 1)) ** n
               for t in range(horizon + 1))


def fresh_first_policy(instance: Instance, seed: int) -> Output:
    """Deliberately wrong control: fresh vertices take precedence over old."""
    seen = used = 0
    output = []
    for neighbors in instance:
        fresh = tuple(i for i in neighbors if not (seen & (1 << i)))
        old_free = mask_of(neighbors) & seen & ~used
        if fresh:
            index = 0 if len(fresh) == 1 or seed == 0 else (1 if len(fresh) == 2 else seed)
            choice = fresh[index]
        elif old_free:
            choice = (old_free & -old_free).bit_length() - 1
        else:
            choice = None
        output.append(choice)
        if choice is not None:
            used |= 1 << choice
        seen |= mask_of(neighbors)
    return tuple(output)


def check_examples() -> list[str]:
    details = []
    for k in (2, 3, 4):
        row = tuple(range(k))
        result = check_fractional((row,) * k, k, k)
        require(result.loads == (Q(1),) * k, "repeated row should saturate all vertices")
        details.append(f"capacity k={k}: mass {result.mass}, every load 1")
    sharp = check_fractional(((0, 1, 2), (0, 1), (0,)), 3, 3)
    require(sharp.mass == Q(19, 9) and sharp.optimum == 3, "nested fractional example")
    details.append(f"nested k=3: mass {sharp.mass}, OPT 3, ratio {sharp.mass / 3}")
    instance = ((0, 1, 2), (0,), (1, 2), (3, 4))
    result = check_lottery(instance, 5)
    require(result.outputs == ((0, None, 1, 3), (1, 0, 2, 4), (2, 0, 1, 4)),
            "global seed outputs or old/fresh semantics changed")
    require(result.expected == Q(7, 2) and result.optimum == 4, "mixed lottery example")
    details.append(f"mixed lottery: outputs {result.outputs}, expected {result.expected}, OPT 4")
    wide = check_lottery(((0, 1, 2, 3, 4), (0,), (1, 2, 3, 4)), 5)
    details.append(f"five-neighbor lottery: expected {wide.expected}, OPT {wide.optimum}")
    return details


def check_negative_controls() -> list[str]:
    caught = []
    prices = (Q(1, 4),) * 3
    pair_only = min(Q(1), min(sum(pair, Q(0)) for pair in combinations(prices, 2)))
    require(sum((max(pair_only - p, Q(0)) for p in prices), Q(0)) > pair_only,
            "pair-only threshold control was not detected")
    caught.append("pair-only threshold: allocates 3/2 on a triple")
    before, after, v = Q(1, 4), Q(1, 2), Q(1, 2)
    require(1 - (after - before) != before / after,
            "missing threshold denominator control was not detected")
    caught.append("unnormalized allocation: breaks the product identity")
    singleton = check_fractional(((0,),), 1, 2)
    require(sum(singleton.prices, Q(0)) != singleton.mass,
            "unshifted price credit control was not detected")
    caught.append("unshifted price credits: total credit exceeds assigned mass")
    require(Q(1, 4) - Q(1, 4) + (1 - Q(1)) < TARGET,
            "pre-update edge dual control was not detected")
    caught.append("pre-update offline credit: singleton edge dual fails")
    try:
        check_fractional(((0, 1), (0, 2), (0, 3)), 4, 2, enforce_cap=False)
    except CheckFailure as error:
        require(str(error) == "offline capacity exceeded", "unexpected cap control failure")
    else:
        raise CheckFailure("missing appearance cap control was not detected")
    caught.append("three visits with k=2: central load 13/12 exceeds capacity")
    trap = ((0, 1), (0, 2), (2,))
    wrong = tuple(fresh_first_policy(trap, seed) for seed in range(3))
    require(weighted_size(wrong) == 2 < TARGET * offline_optimum(trap),
            "fresh-priority policy control was not detected")
    caught.append("fresh priority: expected 2 versus OPT 3")
    triple = ((0, 1, 2), (0,), (1,))
    two = tuple(deterministic_policy(triple, seed) for seed in (0, 1))
    require(weighted_size(two, (Q(1, 2), Q(1, 2))) == 2 < TARGET * 3,
            "two-column triple policy control was not detected")
    caught.append("two columns on a triple: expected 2 versus OPT 3")
    disjoint = ((0, 1), (2, 3))
    global_outputs = tuple(deterministic_policy(disjoint, seed) for seed in range(3))
    require(global_outputs == ((0, 2), (1, 3), (1, 3)), "seed was redrawn per arrival")
    independently_redrawn = {}
    for first_seed, second_seed in product(range(3), repeat=2):
        outcome = (global_outputs[first_seed][0], global_outputs[second_seed][1])
        independently_redrawn[outcome] = (independently_redrawn.get(outcome, Q(0))
                                          + WEIGHTS[first_seed] * WEIGHTS[second_seed])
    require(independently_redrawn.get((0, 3)) == Q(1, 4)
            and (0, 3) not in global_outputs, "global/redrawn joint-law control failed")
    caught.append("independent redraw: forbidden cross-output has probability 1/4")
    return caught


def check_support_necessity() -> int:
    count = 0
    # Even optimal future choices cannot repair these fixed first choices.
    for choices in product((None, 0, 1, 2), repeat=2):
        covered = {i for i in choices if i is not None}
        for i in range(3):
            if len(covered) < 2:
                covered.add(i)
        require(len(covered) == 2, "support witness needs two distinct singletons")
        instance = ((0, 1, 2),) + tuple((i,) for i in sorted(covered))
        require(offline_optimum(instance) == 3, "support witness is not perfect")
        for choice in choices:
            best = (0 if choice is None else 1) + sum(i != choice for i in covered)
            require(best <= 2, "two-support witness permits more than two matches")
        count += 1
    for omitted in range(3):
        instance = ((0, 1, 2),) + tuple((i,) for i in range(3) if i != omitted)
        result = check_lottery(instance, 3)
        require(result.expected == 2 + WEIGHTS[omitted], "first-choice necessity identity")
        require(TARGET * 3 - 2 == Q(1, 4), "required first-choice probability changed")
        count += 1
    return count


def run(details: bool = False) -> None:
    price_count = 0
    grid = (Q(1, 16), Q(1, 4), Q(1, 2), Q(3, 4), Q(1))
    for size in range(6):
        for prices in combinations_with_replacement(grid, size):
            check_threshold(prices)
            price_count += 1
    require(price_count == 252, "price-grid enumeration is incomplete")
    fractional_count = 0
    fractional_worst = {}
    for k in (2, 3):
        count = 0
        worst = Q(1)
        for instance in all_instances(3, 3, k):
            result = check_fractional(instance, 3, k)
            if result.optimum:
                worst = min(worst, result.mass / result.optimum)
            count += 1
        require(count == expected_count(3, 3, k), "fractional enumeration is incomplete")
        require(worst == 1 - Q(k - 1, k) ** k, "fractional sharp witness was not exercised")
        fractional_worst[k] = worst
        fractional_count += count
    lottery_count = 0
    worst = Q(1)
    for n, horizon in ((3, 4), (4, 3)):
        count = 0
        for instance in all_instances(n, horizon, 2):
            result = check_lottery(instance, n)
            if result.optimum:
                worst = min(worst, result.expected / result.optimum)
            count += 1
        require(count == expected_count(n, horizon, 2), "lottery enumeration is incomplete")
        lottery_count += count
    require(worst == TARGET, "lottery sharp witness was not exercised")
    examples = check_examples()
    controls = check_negative_controls()
    support_count = check_support_necessity()
    print(f"Passed {price_count} price lists, {fractional_count} fractional inputs, "
          f"{lottery_count} lottery inputs.")
    print(f"Worst fractional ratios were k=2 {fractional_worst[2]}, "
          f"k=3 {fractional_worst[3]}. Worst lottery ratio was {worst}.")
    print(f"{len(examples)} examples, {len(controls)} negative controls, "
          f"{support_count} support checks.")
    if details:
        for line in examples + controls:
            print(line)


def main() -> int:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true", help="print examples and negative controls")
    args = parser.parse_args()
    try:
        run(args.details)
    except CheckFailure as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
