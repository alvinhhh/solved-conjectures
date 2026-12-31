#!/usr/bin/env python3
"""Exact illustrative checks of the largest-weight insertion sampler.

Python 3 standard library only; no random sampling or floating-point arithmetic.
Labels remain distinct at equal weights. For the listed populations (size <= 6),
compare the recursive insertion law with direct sequential-draw probabilities.
At each sampled prefix, check every pair of comparable distinct feasible paths
(also equal pairs), every fixed slot, and every shared-uniform quantile cell and
boundary. Old paths have at most five items; enlarged paths have at most six.

For each nonconstant population, vary only the uniform at the first strictly
heavier insertion. For every subsequent prefix and nonconstant residual index,
give a positive-volume paired witness using simultaneous first/last slots at
later insertions. This verifies finite examples, not the general theorem,
association, the exponential-spacing representation, or a novelty claim.
Run: python3 -B INSERT_VERIFY.py
"""

from bisect import bisect_left
from fractions import Fraction as F
from itertools import permutations


SAMPLES = (
    (1,),
    (1, 1),
    (2, 1),
    (1, 1, 1),
    (1, 2, 2),
    (1, 1, 2, 2),
    (4, 1, 3, 2),
    (1, 1, 2, 3, 5),
    (2, 2, 2, 2, 2, 2),
    (1, 2, 3, 4, 5, 6),
    (1, 1, 2, 2, 3, 5),
    (F(1, 2), F(1, 2), F(3, 4), F(3, 2), 2, F(5, 2)),
)


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def residual_path(ordered_weights):
    remaining = sum(ordered_weights, F(0))
    path = [remaining]
    for weight in ordered_weights:
        remaining -= weight
        path.append(remaining)
    return tuple(path)


def direct_probability(weights, order):
    """Sequential size-biased draws; no insertion kernel is used here."""
    remaining = sum((weights[label] for label in order), F(0))
    probability = F(1)
    for label in order:
        probability *= weights[label] / remaining
        remaining -= weights[label]
    return probability


def insertion_cdf(path, added):
    """Equations (1)-(2): survival products, including the final zero mass."""
    survival = F(1)
    cdf = []
    for remaining in path:
        survival *= remaining / (added + remaining)
        cdf.append(1 - survival)
    return tuple(cdf)


def slot_probabilities(cdf):
    return tuple(right - left for left, right in zip((F(0),) + cdf, cdf))


def insertion_slot(cdf, uniform):
    """Increasing inverse CDF, with the harmless extension J(0)=1."""
    return 1 + bisect_left(cdf, uniform)


def update(path, added, slot):
    """Equation (3), retaining the deterministic first and last coordinates."""
    n = len(path) - 1
    return ((added + path[0],) + tuple(
        added + path[k] if slot > k else path[k - 1]
        for k in range(1, n + 1)
    ) + (F(0),))


def below(left, right):
    return all(x <= y for x, y in zip(left, right))


def verify_law(weights, cases):
    law = {(): F(1)}
    prefix = []
    atoms = kernels = 0
    for label in sorted(range(len(weights)), key=lambda i: (weights[i], i)):
        added = weights[label]
        old_weights = tuple(sorted(weights[i] for i in prefix))
        if prefix:
            cases.add((old_weights, added))
        enlarged = {}
        for order, probability in law.items():
            path = residual_path(tuple(weights[i] for i in order))
            probabilities = slot_probabilities(insertion_cdf(path, added))
            check(sum(probabilities, F(0)) == 1 and min(probabilities) > 0,
                  (weights, order, added, "insertion normalization"))
            kernels += 1
            for position, conditional in enumerate(probabilities):
                new_order = order[:position] + (label,) + order[position:]
                check(new_order not in enlarged, "nonunique insertion history")
                enlarged[new_order] = probability * conditional
                actual = residual_path(tuple(weights[i] for i in new_order))
                check(update(path, added, position + 1) == actual,
                      (weights, new_order, "residual update"))
        prefix.append(label)
        check(set(enlarged) == set(permutations(prefix)), "labelled support")
        check(sum(enlarged.values(), F(0)) == 1, "full law normalization")
        for order, probability in enlarged.items():
            check(probability == direct_probability(weights, order),
                  (weights, order, "direct probability", probability))
            atoms += 1
        law = enlarged
    if len(set(weights)) == 1:
        check(len({residual_path(tuple(weights[i] for i in order))
                   for order in law}) == 1, "equal-weight path must be fixed")
    return atoms, kernels


def verify_monotonicity(old_weights, added):
    paths = sorted({residual_path(order) for order in permutations(old_weights)})
    cdfs = [insertion_cdf(path, added) for path in paths]
    images = [tuple(update(path, added, j) for j in range(1, len(path) + 1))
              for path in paths]
    for path, row in zip(paths, images):
        check(all(below(x, y) for x, y in zip(row, row[1:])),
              (old_weights, added, path, "slot monotonicity"))
    pairs = fixed_slots = uniforms = 0
    for i, left in enumerate(paths):
        for j in range(i, len(paths)):
            right = paths[j]
            if not below(left, right):
                continue
            pairs += 1
            for x, y in zip(images[i], images[j]):
                check(below(x, y), (left, right, added, "fixed slot"))
                fixed_slots += 1
            cuts = sorted(set((F(0),) + cdfs[i] + cdfs[j]))
            probes = cuts + [(x + y) / 2 for x, y in zip(cuts, cuts[1:])]
            # Quantiles are constant on each open cell. Boundaries also matter
            # for the chosen inverse-CDF convention, despite having zero mass.
            for uniform in probes:
                a = insertion_slot(cdfs[i], uniform)
                b = insertion_slot(cdfs[j], uniform)
                check(a <= b and below(images[i][a - 1], images[j][b - 1]),
                      (left, right, added, uniform, "shared uniform"))
                uniforms += 1
    return pairs, fixed_slots, uniforms


def simultaneous_extreme(left, right, added, first):
    cdf_left = insertion_cdf(left, added)
    cdf_right = insertion_cdf(right, added)
    if first:
        lo, hi = F(0), min(cdf_left[0], cdf_right[0])
        slot = 1
    else:
        lo, hi = max(cdf_left[-2], cdf_right[-2]), F(1)
        slot = len(left)
    check(lo < hi, "empty simultaneous extreme interval")
    uniform = (lo + hi) / 2
    check(insertion_slot(cdf_left, uniform) == slot
          and insertion_slot(cdf_right, uniform) == slot,
          "simultaneous extreme slots")
    return update(left, added, slot), update(right, added, slot), hi - lo


def verify_strict_influence(weights):
    """Positive-volume witnesses, not probability assigned to single points.

    At the first strict increase all earlier weights equal c; inserting a>c
    first versus last separates residual indices 1,...,t-1 by a-c (t items).
    Subsequent common first slots shift this interval one index to the right;
    common last slots preserve it. The two initial uniforms range independently
    over their first/last open cells; all future uniforms are shared. Products
    of these interval widths are exact positive paired-event probabilities.
    """
    weights = tuple(sorted(weights))
    first = next((i for i in range(1, len(weights))
                  if weights[i] > weights[i - 1]), None)
    if first is None:
        return 0
    path = residual_path(weights[:first])
    cdf = insertion_cdf(path, weights[first])
    probabilities = slot_probabilities(cdf)
    initial_left = update(path, weights[first], 1)
    initial_right = update(path, weights[first], len(path))
    check(insertion_slot(cdf, probabilities[0] / 2) == 1
          and insertion_slot(cdf, 1 - probabilities[-1] / 2) == len(path),
          "first strict insertion extremes")
    check(all(initial_right[k] - initial_left[k]
              == weights[first] - weights[0] for k in range(1, first + 1)),
          "first strict insertion differences")
    witnesses = 0
    for size in range(first + 1, len(weights) + 1):
        for target in range(1, size):
            left, right = initial_left, initial_right
            volume = probabilities[0] * probabilities[-1]
            early_count = max(0, target - first)
            for step, added in enumerate(weights[first + 1:size]):
                left, right, width = simultaneous_extreme(
                    left, right, added, step < early_count)
                volume *= width
                check(below(left, right), "strict witness path order")
            check(volume > 0 and left[target] < right[target],
                  (weights, size, target, "positive-volume strict influence"))
            witnesses += 1
    return witnesses


def main():
    cases = set()
    atoms = kernels = witnesses = 0
    for sample in SAMPLES:
        weights = tuple(F(weight) for weight in sample)
        check(weights and all(weight > 0 for weight in weights), sample)
        count, normalizations = verify_law(weights, cases)
        atoms += count
        kernels += normalizations
        witnesses += verify_strict_influence(weights)
    pairs = slots = uniforms = 0
    for old_weights, added in sorted(cases):
        p, s, u = verify_monotonicity(old_weights, added)
        pairs += p
        slots += s
        uniforms += u
    print(f"PASS: {len(SAMPLES)} samples, sizes 1..6; {atoms} exact labelled "
          f"prefix probabilities; {kernels} insertion normalizations.")
    print(f"PASS: {len(cases)} distinct insertion cases; {pairs} comparable "
          f"path pairs; {slots} fixed-slot and {uniforms} shared-uniform checks.")
    print(f"PASS: {witnesses} positive-volume first-strict-insertion influence "
          "witnesses, covering every later nonconstant residual index.")
    print("Scope: listed samples and their sorted prefixes only; "
          "finite checks are not a proof.")


if __name__ == "__main__":
    main()
