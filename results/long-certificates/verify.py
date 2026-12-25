#!/usr/bin/env python3
"""Exact finite checks for the weighted row/column g-certificate construction.

Python standard library only. Run `python3 -B verify.py` or `python3 -O -B
verify.py`; checks remain active under optimization. Output is deterministic JSON.
Exhaustive checks cover r=3,4. Larger orders are explicitly labelled samples.
These finite checks supplement, rather than replace, the general proof.
"""

from collections import defaultdict
from itertools import combinations_with_replacement
from math import comb, factorial
from random import Random
import json
import sys


class VerificationError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def grid(r):
    """Row-major coefficients of the stated base-three linear form."""
    b = 3 ** ((r - 1) ** 2)
    weights = [b] * (r * r)
    for i in range(r - 1):
        for j in range(r - 1):
            digit = 3 ** (i * (r - 1) + j)
            weights[i * r + j] += digit
            weights[i * r + r - 1] -= digit
            weights[(r - 1) * r + j] -= digit
            weights[-1] += digit
    rows = [sum(1 << (i * r + j) for j in range(r)) for i in range(r)]
    columns = [sum(1 << (i * r + j) for i in range(r)) for j in range(r)]
    return weights, r * b, rows, columns


def weight(mask, weights):
    total = 0
    while mask:
        bit = mask & -mask
        total += weights[bit.bit_length() - 1]
        mask ^= bit
    return total


def all_sums(weights):
    sums = [0] * (1 << len(weights))
    for mask in range(1, len(sums)):
        bit = mask & -mask
        sums[mask] = sums[mask ^ bit] + weights[bit.bit_length() - 1]
    return sums


def signature(multiset, line_masks, n):
    return tuple(sum((line_masks[k] >> p) & 1 for k in multiset)
                 for p in range(n))


def certificate_counts(r, lines):
    """Count every pair of line multisets of lengths 1,...,r.

    Left lines are all 2r lines. Right lines exclude winning row R1.
    Reordering either sequence does not affect eligibility or balance.
    Repetitions and common coalitions are included. A balanced pair is a
    certificate precisely when its left multiset contains R1 (index 0).
    """
    output = []
    for length in range(1, r + 1):
        right = defaultdict(int)
        right_count = 0
        for ys in combinations_with_replacement(range(1, 2 * r), length):
            right[signature(ys, lines, r * r)] += 1
            right_count += 1
        left_count = balanced = certificates = 0
        for xs in combinations_with_replacement(range(2 * r), length):
            matches = right.get(signature(xs, lines, r * r), 0)
            left_count += 1
            balanced += matches
            if 0 in xs:
                certificates += matches
        require(left_count == comb(2 * r + length - 1, length),
                f"r={r}: left multiset enumeration incomplete")
        require(right_count == comb(2 * r + length - 2, length),
                f"r={r}: right multiset enumeration incomplete")
        require(certificates == (1 if length == r else 0),
                f"r={r}, length={length}: unexpected certificate count")
        output.append(dict(length=length, left_multisets=left_count,
                           right_multisets=right_count,
                           candidate_pairs=left_count * right_count,
                           balanced_pairs=balanced,
                           certificate_pairs=certificates))
    return output


def finite_order(r):
    base, target, rows, columns = grid(r)
    lines = rows + columns
    require(min(base) > 0, f"r={r}: nonpositive base weight")
    require(len(set(lines)) == 2 * r, f"r={r}: repeated line")
    base_sums = all_sums(base)
    level = {mask for mask, value in enumerate(base_sums) if value == target}
    require(level == set(lines), f"r={r}: exact-level coalitions differ from lines")
    first_row = rows[0]
    cell_weights = [2 * r * w + (p < r) for p, w in enumerate(base)]
    quota = 2 * r * target + r
    require(min(cell_weights) > r, f"r={r}: g is not strictly lightest")
    classes = dict(winning=0, pre_swing=0, loses_with_g=0)
    for mask, value in enumerate(base_sums):
        score = 2 * r * value + (mask & first_row).bit_count()
        status = ("winning" if score >= quota else
                  "pre_swing" if score + r >= quota else "loses_with_g")
        classes[status] += 1
        expected = ("winning" if value > target or mask == first_row else
                    "pre_swing" if value == target else "loses_with_g")
        require(status == expected, f"r={r}, mask={mask}: wrong coalition class")
    # Every cell and g belongs to a directly checked minimal winning column+g.
    for column in columns:
        score = weight(column, cell_weights) + r
        require(score >= quota, f"r={r}: column+g loses")
        require(score - r < quota, f"r={r}: g removable from column+g")
        for p in range(r * r):
            if (column >> p) & 1:
                require(score - cell_weights[p] < quota,
                        f"r={r}: cell removable from column+g")
    counts = certificate_counts(r, lines)
    return dict(r=r, players=r * r + 1, subsets_checked=len(base_sums),
                base_weights=base, target=target, exact_level_count=len(level),
                exact_level_masks=sorted(level), coalition_classes=classes,
                shortest_certificate_length=r,
                ordered_shortest_certificate_count=factorial(r) ** 2,
                line_multiset_counts=counts)


def substitution_check(r, h, hweights, expect_valid=True):
    """Enumerate the entire finite composition; multiply rational weights by r."""
    hsums = all_sums(hweights)
    losing = [value for value in hsums if value < h]
    require(losing and max(hsums) >= h, "substitute must be nonconstant")
    delta = min(h - value for value in losing)
    if expect_valid:
        require(r * delta > h, "substitution requires strict r > h/delta")
    base, target, rows, _ = grid(r)
    m = sum(hweights) + h + 1
    quota = r * m * target + r * h
    original_quota = 2 * r * target + r
    mismatches = 0
    checked = 0
    first_mismatch = None
    for mask, value in enumerate(all_sums(base)):
        bonus = (mask & rows[0]).bit_count()
        original = 2 * r * value + bonus
        for hmask, hsum in enumerate(hsums):
            expected = (original >= original_quota or
                        (original + r >= original_quota and hsum >= h))
            actual = r * m * value + h * bonus + r * hsum >= quota
            checked += 1
            if actual != expected:
                mismatches += 1
                if first_mismatch is None:
                    first_mismatch = dict(cell_mask=mask, h_mask=hmask,
                                          expected=expected, actual=actual)
    require((mismatches == 0) == expect_valid, "unexpected substitution outcome")
    return dict(r=r, substitute_quota=h, substitute_weights=hweights,
                delta=delta, strict_bound_satisfied=r * delta > h,
                coalitions_checked=checked, mismatches=mismatches,
                first_mismatch=first_mismatch)


def larger_samples(r):
    base, target, rows, columns = grid(r)
    line_set = set(rows + columns)
    n = r * r
    rng = Random(20261224 + r)
    masks = {0, (1 << n) - 1} | line_set
    for line in line_set:
        for p in range(n):
            masks.add(line ^ (1 << p))
    masks.update(rng.getrandbits(n) for _ in range(256))
    quota = 2 * r * target + r
    require(min(base) > 0, f"r={r}: nonpositive sampled grid")
    require(signature(range(r), rows + columns, n) ==
            signature(range(r, 2 * r), rows + columns, n),
            f"r={r}: displayed trade unbalanced")
    for mask in sorted(masks):
        value = weight(mask, base)
        require((value == target) == (mask in line_set),
                f"r={r}: sampled exact-level failure")
        score = 2 * r * value + (mask & rows[0]).bit_count()
        require((score >= quota) == (value > target or mask == rows[0]),
                f"r={r}: sampled winning-class failure")
        require((score + r >= quota) == (value >= target),
                f"r={r}: sampled g-class failure")
    return dict(r=r, scope="deterministic samples; not exhaustive",
                subsets_checked=len(masks), exact_level_hits=2 * r)


def main():
    result = dict(
        status="PASS",
        exhaustive_orders=[finite_order(r) for r in (3, 4)],
        substitution_examples=[
            substitution_check(3, 2, [1, 1, 1]),
            substitution_check(4, 3, [2, 1, 1]),
            substitution_check(3, 2, [2, 0]),
        ],
        strictness_counterexample=substitution_check(3, 3, [2, 1, 1], False),
        larger_order_samples=[larger_samples(r) for r in (5, 6, 8)],
    )
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except VerificationError as error:
        print(json.dumps(dict(status="FAIL", error=str(error))), file=sys.stderr)
        sys.exit(1)
