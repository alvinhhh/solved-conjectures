#!/usr/bin/env python3
"""Exact finite checks for two-choice online matching (Python 3.10+, stdlib).

Rows are tuples of zero, one, or two distinct integer labels. Inputs are fixed
before online coins are drawn. Every successful match has unit value. This
program checks finite cases; it is not a proof for unbounded input sizes.
Run with ``python -IB duel_check.py``; output is deterministic.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from heapq import heapify, heappop, heappush
from itertools import combinations


class CheckFailure(RuntimeError):
    """A checked mathematical or implementation invariant failed."""


def require(condition, message):
    if not condition:
        raise CheckFailure(message)


def half_half_step(distribution, row):
    """Literal transitions on occupied sets; no marginal factorization."""
    result = defaultdict(Fraction)
    for occupied, probability in distribution.items():
        available = [i for i in row if not occupied & (1 << i)]
        if not available:
            result[occupied] += probability
        else:
            share = probability / len(available)
            for i in available:
                result[occupied | (1 << i)] += share
    return dict(result)


def half_half(rows):
    distribution = {0: Fraction(1)}
    for row in rows:
        distribution = half_half_step(distribution, row)
    return distribution


def coin_tapes(rows):
    """Independent simulation: enumerate one pre-sampled bit per pair row.

    A bit is consumed even if zero or one neighbors are free. Unused bits do
    not affect the result. Only integer counts are used until normalization.
    """
    pairs = sum(len(row) == 2 for row in rows)
    counts = Counter()
    for tape in range(1 << pairs):
        occupied = 0
        position = 0
        for row in rows:
            if len(row) == 2:
                left, right = row
                bit = (tape >> position) & 1
                position += 1
                left_free = not occupied & (1 << left)
                right_free = not occupied & (1 << right)
                if left_free and right_free:
                    occupied |= 1 << (right if bit else left)
                elif left_free:
                    occupied |= 1 << left
                elif right_free:
                    occupied |= 1 << right
            elif row and not occupied & (1 << row[0]):
                occupied |= 1 << row[0]
        counts[occupied] += 1
    return {mask: Fraction(count, 1 << pairs) for mask, count in counts.items()}


def expectation(distribution):
    require(sum(distribution.values()) == 1, "probability mass is not one")
    require(all(p > 0 for p in distribution.values()), "nonpositive mass")
    return sum((p * mask.bit_count() for mask, p in distribution.items()),
               Fraction(0))


def offline_optimum(rows, forbidden=0):
    """Maximum bipartite matching by augmenting paths, allowing skipped rows."""
    owner = {}

    def augment(index, seen):
        for label in rows[index]:
            if forbidden & (1 << label) or label in seen:
                continue
            seen.add(label)
            if label not in owner or augment(owner[label], seen):
                owner[label] = index
                return True
        return False

    for index in range(len(rows)):
        augment(index, set())
    return len(owner)


def offline_by_subsets(rows):
    """Independent optimum: all reachable occupied sets, including skips."""
    reachable = {0}
    for row in rows:
        following = set(reachable)
        for occupied in reachable:
            for label in row:
                if not occupied & (1 << label):
                    following.add(occupied | (1 << label))
        reachable = following
    return max(mask.bit_count() for mask in reachable)


def weight(size):
    return Fraction(1, 1 << (size - 1))


def tree_table(limit):
    losses = [Fraction(0)] * (limit + 1)
    splits = [0] * (limit + 1)
    for size in range(2, limit + 1):
        split = max(range(1, size),
                    key=lambda a: losses[a] + losses[size - a])
        losses[size] = weight(size) + losses[split] + losses[size - split]
        splits[size] = split
    return losses, splits


def huffman_loss(size):
    heap = [1] * size
    heapify(heap)
    total = Fraction(0)
    while len(heap) > 1:
        merged = heappop(heap) + heappop(heap)
        total += weight(merged)
        heappush(heap, merged)
    return total


@lru_cache(None)
def plateau(k):
    return 1 - sum((Fraction(1, 1 << ((1 << j) + j - 1))
                    for j in range(1, k)), Fraction(0))


def verify_bounds(rows, labels, distribution, losses, optimum=None):
    actual = expectation(distribution)
    rank = offline_optimum(rows) if optimum is None else optimum
    require(rank == offline_by_subsets(rows), "offline solvers disagree")
    require(actual <= rank, "online expectation exceeds offline optimum")
    counts = Counter(label for row in rows for label in row)
    cap = max(counts.values(), default=0)
    # Test each applicable k in a finite range, including weaker promises.
    for k in range(1, max(4, cap + 1) + 1):
        if cap <= k:
            require(actual >= plateau(k) * rank, "appearance-cap bound")
        if rank < 1 << k:
            require(actual >= plateau(k) * rank, "strict rank-cutoff bound")
    # Every comparison size, not just the largest matching.
    for size in range(1, rank + 1):
        require(actual >= size - losses[size], "exact-size bound")
    require(all(0 <= label < labels for row in rows for label in row),
            "label outside universe")
    return rank, actual


def verify_joint_lemma(rows, labels, distribution):
    marginals = [sum((p for mask, p in distribution.items()
                      if not mask & (1 << i)), Fraction(0))
                 for i in range(labels)]
    for subset in range(1 << labels):
        joint = sum((p for mask, p in distribution.items()
                     if not mask & subset), Fraction(0))
        if not joint:
            continue
        independent = Fraction(1)
        for i in range(labels):
            if subset & (1 << i):
                independent *= marginals[i]
        require(joint == independent, "positive joint factorization")
        require(joint.numerator == 1 and
                joint.denominator & (joint.denominator - 1) == 0,
                "positive joint is not an inverse power of two")
        exponent = joint.denominator.bit_length() - 1
        require(offline_optimum(rows, forbidden=subset) >= exponent,
                "disjoint matching witness is too small")


def exhaustive_cases(losses):
    count = 0
    features = Counter()

    def visit(rows, labels, distribution, alphabet, remaining):
        nonlocal count
        rank, unused = verify_bounds(rows, labels, distribution, losses)
        require(distribution == coin_tapes(rows), "coin simulators disagree")
        verify_joint_lemma(rows, labels, distribution)
        count += 1
        features["empty_input"] += not rows
        features["empty_row"] += () in rows
        features["singleton"] += any(len(row) == 1 for row in rows)
        features["repeat"] += len(set(rows)) < len(rows)
        features["forced_skip"] += len(rows) > rank
        if remaining:
            for row in alphabet:
                visit(rows + (row,), labels,
                      half_half_step(distribution, row), alphabet, remaining - 1)

    for labels in range(5):
        alphabet = ((),) + tuple((i,) for i in range(labels)) + tuple(
            combinations(range(labels), 2))
        visit((), labels, {0: Fraction(1)}, alphabet, 4 if labels < 4 else 3)
    # All pair-only histories on four labels through horizon four.
    visit((), 4, {0: Fraction(1)}, tuple(combinations(range(4), 2)), 4)
    for feature, hits in features.items():
        require(hits > 0, "missing exhaustive feature: " + feature)
    return count, features


def make_tree(size, splits, first=0):
    if size == 1:
        return first
    left = splits[size]
    return (make_tree(left, splits, first),
            make_tree(size - left, splits, first + left))


def tournament_inputs(tree, size):
    """Explicit labeled rows for every independent survivor-coin tape."""
    support = []
    for tape in range(1 << (size - 1)):
        rows = []
        bit_index = 0

        def process(node):
            nonlocal bit_index
            if isinstance(node, int):
                return node
            left, right = (process(child) for child in node)
            rows.append(tuple(sorted((left, right))))
            survivor = right if (tape >> bit_index) & 1 else left
            bit_index += 1
            return survivor

        survivor = process(tree)
        rows.append((survivor,))
        require(bit_index == size - 1, "wrong number of survivor coins")
        support.append(tuple(rows))
    return tuple(support)


def smallest_policy(rows, skip_first=False):
    occupied = set()
    for index, row in enumerate(rows):
        if skip_first and index == 0:
            continue
        available = sorted(set(row) - occupied)
        if available:
            occupied.add(available[0])
    return len(occupied)


def optimal_causal_average(support):
    """Best policy knowing the distribution but only the revealed prefix.

    Sum values over equiprobable inputs. Group by the current observed row
    before maximizing over available matches AND an explicit skip action.
    This is a finite decision tree, not a clairvoyant per-input optimizer.
    Randomization cannot improve the maximum over actions at a decision node.
    """
    horizon = len(support[0])
    skip_evaluations = 0

    @lru_cache(None)
    def solve(position, candidates, occupied):
        nonlocal skip_evaluations
        if position == horizon:
            return 0
        groups = defaultdict(list)
        for index in candidates:
            groups[support[index][position]].append(index)
        total = 0
        for row, indices in sorted(groups.items()):
            indices = tuple(indices)
            best = solve(position + 1, indices, occupied)
            skip_evaluations += 1
            for label in row:
                if not occupied & (1 << label):
                    value = len(indices) + solve(
                        position + 1, indices, occupied | (1 << label))
                    best = max(best, value)
            total += best
        return total

    value = Fraction(solve(0, tuple(range(len(support))), 0), len(support))
    require(skip_evaluations > 0, "skip actions were not evaluated")
    return value, skip_evaluations


def tournament_cases(losses, splits):
    lines = []
    skip_evaluations = 0
    for size in range(1, 8):
        tree = make_tree(size, splits)
        support = tournament_inputs(tree, size)
        average = Fraction(0)
        smallest = Fraction(0)
        skipped = Fraction(0)
        for rows in support:
            require(len(rows) == size, "tournament horizon")
            require(offline_optimum(rows) == size, "tournament is not perfect")
            distribution = half_half(rows)
            require(distribution == coin_tapes(rows), "tournament coin mismatch")
            rank, actual = verify_bounds(rows, size, distribution, losses)
            average += actual / len(support)
            smallest += Fraction(smallest_policy(rows), len(support))
            skipped += Fraction(smallest_policy(rows, True), len(support))
        causal, skips = optimal_causal_average(support)
        skip_evaluations += skips
        target = size - losses[size]
        require(average == target, "Half-Half tournament average is not tight")
        require(smallest == target, "smallest-label tournament average")
        require(causal == target, "best causal policy exceeds tournament bound")
        require(skipped < target, "deliberate skip did not change the test")
        cap = max(max(Counter(i for row in rows for i in row).values())
                  for rows in support)
        if size & (size - 1) == 0:
            k = size.bit_length()
            require(cap == k, "dyadic tournament appearance cap")
            require(target / size == plateau(k), "dyadic plateau tightness")
        representative = ";".join("{" + ",".join(map(str, row)) + "}"
                                  for row in support[0])
        lines.append(f"n={size} support={len(support)} HH={average} "
                     f"smallest={smallest} causal={causal} "
                     f"skip-first={skipped} ratio={target / size} "
                     f"sample={representative}")
    return lines, skip_evaluations


def explicit_cases(losses):
    cases = (
        ("empty", 0, ()),
        ("isolates_and_empty", 4, ((), (0,), (), (0,), ())),
        ("repeated_pair", 2, ((0, 1), (0, 1), (0, 1))),
        ("triangle", 3, ((0, 1), (1, 2), (0, 2))),
        ("four_cycle", 4, ((0, 1), (1, 2), (2, 3), (0, 3))),
        ("cycle_then_singletons", 4,
         ((0, 1), (1, 2), (2, 3), (0, 3), (0,), (1,), ())),
        ("cap_two_long_path", 7,
         ((0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6))),
    )
    for name, labels, rows in cases:
        distribution = half_half(rows)
        require(distribution == coin_tapes(rows), name + ": coin mismatch")
        verify_bounds(rows, labels, distribution, losses)
        verify_joint_lemma(rows, labels, distribution)
    # After a pair, both marginals are positive but the joint event is zero.
    distribution = half_half(((0, 1),))
    require(distribution == {1: Fraction(1, 2), 2: Fraction(1, 2)},
            "zero-joint dependency witness")
    # An announced horizon or universe can be padded without changing value.
    rows = ((0, 1), (0,))
    require(half_half(rows) == half_half(rows + ((), (), ())), "empty padding")
    verify_bounds(rows + ((), ()), 7, half_half(rows), losses)
    return len(cases) + 2


def negative_controls(losses):
    caught = []

    def reject(name, test):
        try:
            test()
        except CheckFailure:
            caught.append(name)
        else:
            raise CheckFailure("negative control escaped: " + name)

    rows = ((0, 1), (0,))
    reject("biased_coin", lambda: verify_bounds(
        rows, 2, {1: Fraction(1)}, losses))
    reject("lost_probability", lambda: expectation({1: Fraction(1, 2)}))
    reject("greedy_offline", lambda: verify_bounds(
        rows, 2, half_half(rows), losses, optimum=smallest_policy(rows)))
    wrong_losses = list(losses)
    wrong_losses[2] = Fraction(0)
    reject("zero_exact_loss", lambda: verify_bounds(
        rows, 2, half_half(rows), wrong_losses))
    reject("independent_occupied_labels", lambda: require(
        half_half(((0, 1),)) == {
            0: Fraction(1, 4), 1: Fraction(1, 4),
            2: Fraction(1, 4), 3: Fraction(1, 4)}, "literal distribution"))
    wrong_losses[2] = losses[2]
    wrong_losses[5] = Fraction(5, 4)
    five_rows = ((0, 1), (3, 4), (2, 3), (0, 2), (0,))
    reject("wrong_D5", lambda: verify_bounds(
        five_rows, 5, half_half(five_rows), wrong_losses))
    reject("nonstrict_rank_cutoff", lambda: require(
        expectation(half_half(rows)) >= plateau(1) * offline_optimum(rows),
        "rank cutoff must be strict"))
    # Reversing observation/maximization order gives the clairvoyant value 2.
    support = (((0, 1), (0,)), ((0, 1), (1,)))
    clairvoyant = Fraction(sum(offline_optimum(r) for r in support), 2)
    causal, unused = optimal_causal_average(support)
    require(causal == Fraction(3, 2), "causal information control")
    reject("clairvoyant_policy", lambda: require(
        causal == clairvoyant, "future information leaked"))
    return caught


def main():
    losses, splits = tree_table(100)
    for size in range(1, 101):
        require(losses[size] == huffman_loss(size), "Huffman mismatch")
    require(losses[5] == Fraction(21, 16), "exact D(5)")
    require(1 - losses[5] / 5 == Fraction(59, 80), "exact size-five ratio")
    require(plateau(3) == Fraction(23, 32), "size-bound-five ratio")
    require(tuple(plateau(k) for k in range(1, 5)) ==
            (Fraction(1), Fraction(3, 4), Fraction(23, 32),
             Fraction(735, 1024)), "plateau constants")
    count, features = exhaustive_cases(losses)
    explicit = explicit_cases(losses)
    tournaments, skips = tournament_cases(losses, splits)
    controls = negative_controls(losses)
    print("PASS exact Fraction checks; exhaustive histories=" + str(count))
    print("Coverage: " + ", ".join(f"{key}={features[key]}"
                                     for key in sorted(features)))
    print(f"Explicit cases={explicit}; tree split=Huffman for n=1..100")
    print("Exact n=5: D=21/16, ratio=59/80; rank<=5 plateau=23/32")
    for line in tournaments:
        print(line)
    print(f"Causal skip actions evaluated={skips}")
    print("Negative controls rejected: " + ", ".join(controls))


if __name__ == "__main__":
    main()
