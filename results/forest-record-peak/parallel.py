#!/usr/bin/env python3
"""Exact, independent finite check of the necessary tie test in TIES.md.

Only the Python standard library is used.  All correctness checks are explicit;
none depend on assert, floating point arithmetic, or Python optimization flags.
"""

import argparse
from bisect import bisect_left, bisect_right
from fractions import Fraction
import json
from math import isqrt
import sys
from time import monotonic


LAST_K = 10015
ROW_BOUND = 100_000_000


class CheckFailure(Exception):
    pass


class InterruptedCheck(Exception):
    pass


def require(condition, message):
    if not condition:
        raise CheckFailure(message)


def checkpoint(deadline):
    if monotonic() >= deadline:
        raise InterruptedCheck("wall time budget reached")


def broad_interval(k):
    return max(2 * k + 2, k * k - 2 * k * ((k + 1).bit_length() - 1)), k * (k + 1) - 1


def exponent(p, a, i):
    if p == 2:
        return 2 * a + (i - 1) * (a - 1) + max(0, (i - 2) // 2)
    if p == 3:
        return (i + 1) * (a - 1) - (i - 1) // 2
    loss = ((i + 1) * (p - 1) + (i - 1) * (p - 2)) // ((p - 2) * (p - 1))
    return (i + 1) * a - loss


def offset_factors(limit):
    """Factor every positive offset up to limit exactly once by a sieve."""
    smallest = list(range(limit + 1))
    for p in range(2, 1 + isqrt(limit)):
        if smallest[p] == p:
            for d in range(p * p, limit + 1, p):
                if smallest[d] == d:
                    smallest[d] = p
    result = [()] * (limit + 1)
    for d in range(2, limit + 1):
        p = smallest[d]
        rest = d // p
        previous = result[rest]
        if previous and previous[0][0] == p:
            result[d] = ((p, previous[0][1] + 1),) + previous[1:]
        else:
            result[d] = ((p, 1),) + previous
    return result


def trial_factors(n):
    """Separate reference factorization, used only for the small cross-check."""
    factors = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            power = 1
            while n % p == 0:
                n //= p
                power *= p
            factors.append((p, power))
        p = 3 if p == 2 else p + 2
    if n > 1:
        factors.append((n, n))
    return factors


def feasible_residue(p, power, modulus, d, lower, upper):
    """Does this progression contain an integer of exact p-power `power`?"""
    first = d + ((lower - d + modulus - 1) // modulus) * modulus
    if first > upper:
        return False
    if first % (p * power):
        return True
    if modulus % (p * power) == 0:
        return False
    # Here the modulus is exactly power.  After a forbidden multiple of
    # p*power, the next member has exact valuation a.
    return first + modulus <= upper


def choices_for_row(k, factors):
    """Build a superset of all possible exact prime powers of a tie order.

    A group is (p, {p**a: ((modulus, offset), ...), ...}).  The empty tuple
    attached to power 3 denotes the untested factor 3.  Exponent zero is
    added by the product enumerator.
    """
    lower, upper = broad_interval(k)
    m = 2 * k + 2
    cutoff = min(k + 2, 3 * upper.bit_length())
    groups = {3: {3: set()}}
    for i in range(1, cutoff + 1):
        d = m - i
        for p, exact_a in factors[d]:
            if p == 3:
                powers = {2, exact_a} if exact_a >= 2 else ()
            else:
                powers = (exact_a,)
            for a in powers:
                e = exponent(p, a, i)
                require(e >= a, "test exponent below exact valuation")
                # n>d, so n=d+t*p**e with t>=1.  Avoid building a power
                # that already exceeds the entire possible gap.
                gap = upper - d
                if e >= gap.bit_length():
                    continue
                modulus = p ** e
                if modulus > gap:
                    continue
                power = p ** a
                if feasible_residue(p, power, modulus, d, lower, upper):
                    groups.setdefault(p, {}).setdefault(power, set()).add((modulus, d))
    answer = []
    for p, options in sorted(groups.items()):
        normalized = {}
        for power, residues in sorted(options.items()):
            kept = []
            for modulus, d in sorted(residues):
                # For one prime all moduli are nested.  A weaker retained
                # congruence already includes this stronger progression.
                if not any(modulus % old_mod == 0 and (d - old_d) % old_mod == 0
                           for old_mod, old_d in kept):
                    kept.append((modulus, d))
            normalized[power] = tuple(kept)
        answer.append((p, normalized))
    return answer


def half_products(groups, upper):
    products = [1]
    for unused_p, options in groups:
        powers = (1,) + tuple(options)
        products = [value * power for value in products for power in powers
                    if value * power <= upper]
    return products


def interval_products(groups, lower, upper):
    """Meet in the middle, pairing two coprime divisor lists by binary search."""
    left_groups, right_groups = [], []
    left_size = right_size = 1
    for group in sorted(groups, key=lambda item: (-(len(item[1]) + 1), item[0])):
        count = len(group[1]) + 1
        if left_size <= right_size:
            left_groups.append(group)
            left_size *= count
        else:
            right_groups.append(group)
            right_size *= count
    left = half_products(left_groups, upper)
    right = sorted(half_products(right_groups, upper))
    stats = (len(left), len(right))

    def pairs():
        for a in left:
            start = bisect_left(right, (lower + a - 1) // a)
            end = bisect_right(right, upper // a)
            for index in range(start, end):
                yield a * right[index]

    return pairs(), stats


def passes_residues(n, groups):
    for p, options in groups:
        if n % p:
            continue
        quotient, power = n, 1
        while quotient % p == 0:
            quotient //= p
            power *= p
        require(power in options, "enumerated product has an unavailable exact prime power")
        if p == 3 and power == 3:
            continue
        if not any((n - d) % modulus == 0 for modulus, d in options[power]):
            return False
    return True


def direct_test(n, k):
    """No offset sieve, no cutoff, no residue simplification, no product lists."""
    m = 2 * k + 2
    for p, power in trial_factors(n):
        if p == 3 and power == 3:
            continue
        a, rest = 0, power
        while rest > 1:
            rest //= p
            a += 1
        if not any((n - m + i) % (p ** exponent(p, a, i)) == 0
                   for i in range(1, k + 3)):
            return False
    return True


def multiply(left, right, degree):
    result = [Fraction(0) for unused in range(degree + 1)]
    for i, x in enumerate(left):
        for j, y in enumerate(right[:degree + 1 - i]):
            result[i + j] += x * y
    return result


def comparison(n, k):
    """Compute CROSSING.md (1), including exponent -1, using rational series."""
    d = [Fraction(0)] + [Fraction(1, j + 1) for j in range(1, k + 1)]
    ell = [Fraction(0)] + [Fraction(1, j) for j in range(1, k + 1)]
    dl = multiply(d, ell, k)
    y = [(k - 1) * d[j] + (k + 1) * ell[j] - dl[j] for j in range(k + 1)]
    series = [Fraction(0) for unused in range(k + 1)]
    d_power = [Fraction(1)] + [Fraction(0) for unused in range(k)]
    generalized_binomial = Fraction(1)
    scalar = Fraction(1)
    for j in range(k + 1):
        for r in range(k + 1):
            series[r] += generalized_binomial * scalar * d_power[r]
        d_power = multiply(d_power, d, k)
        generalized_binomial *= Fraction(n - k - 2 - j, j + 1)
        scalar *= Fraction(-1, n)
    a = multiply(series, [Fraction(j + 1) for j in range(k + 1)], k)
    require(a[k] > 0, "comparison denominator is not positive")
    correction = sum((a[k - j] * y[j] for j in range(1, k + 1)), Fraction(0))
    return n - k * (k + 1) + correction / a[k]


def small_comparisons():
    transitions, count = [], 0
    for k in range(1, 6):
        first_positive = None
        for n in range(k + 1, k * (k + 1) + 1):
            value = comparison(n, k)
            require(value != 0, "exact small comparison is zero at k=%d n=%d" % (k, n))
            if value > 0 and first_positive is None:
                first_positive = n
            count += 1
        transitions.append(first_positive)
    require(transitions == [2, 4, 7, 12, 17], "small crossing values disagree")
    return {"comparisons": count, "first_positive": transitions}


def self_test(deadline, negative=False):
    factors = offset_factors(121)
    require(factors[72] == ((2, 3), (3, 2)), "offset factorization fixture failed")
    require(exponent(2, 1, 4) == 3, "2-adic exponent fixture failed")
    require(exponent(3, 2, 3) == 3, "3-adic exponent fixture failed")
    require(exponent(5, 1, 4) == 3, "odd-prime exponent fixture failed")
    checked_pairs = candidate_count = 0
    for k in range(6, 61):
        checkpoint(deadline)
        lower, upper = broad_interval(k)
        groups = choices_for_row(k, factors)
        products, unused_stats = interval_products(groups, lower, upper)
        listed = list(products)
        enumerated = set(listed)
        require(len(listed) == len(enumerated), "duplicate meet-in-the-middle product")
        # This reference scans every integer and factors it directly.  It
        # checks the product enumeration separately from the witness test.
        expected = {n for n in range(lower, upper + 1)
                    if all(power in dict(groups).get(p, {})
                           for p, power in trial_factors(n))}
        if k == 7:
            require(30 in expected, "missing fixed enumeration fixture 30 at k=7")
            if negative:
                enumerated.discard(30)
        require(enumerated == expected,
                "product enumeration mismatch at k=%d%s" %
                (k, " (deliberately corrupted fixture)" if negative else ""))
        survivors = {n for n in enumerated if passes_residues(n, groups)}
        direct = {n for n in range(lower, upper + 1) if direct_test(n, k)}
        require(survivors == direct, "direct witness mismatch at k=%d" % k)
        require(not survivors, "small necessary-test survivor at k=%d" % k)
        candidate_count += len(enumerated)
        checked_pairs += upper - lower + 1
    return {"k": [6, 60], "direct_pairs": checked_pairs,
            "interval_products": candidate_count, "survivors": 0}


def tail_certificate():
    next_k = LAST_K + 1
    lower = next_k * next_k - 2 * next_k * ((next_k + 1).bit_length() - 1)
    require(lower == 100_059_840 and lower > ROW_BOUND, "row coverage threshold failed")
    return {"next_k": next_k, "lower_bound": lower, "row_bound": ROW_BOUND}


def full_check(first_k, last_k, deadline):
    factors = offset_factors(2 * last_k + 1)
    pairs = products = 0
    largest_half = 0
    survivors = []
    for k in range(first_k, last_k + 1):
        checkpoint(deadline)
        lower, upper = broad_interval(k)
        groups = choices_for_row(k, factors)
        candidates, sizes = interval_products(groups, lower, upper)
        largest_half = max(largest_half, *sizes)
        pairs += upper - lower + 1
        for n in candidates:
            products += 1
            if passes_residues(n, groups):
                survivors.append([k, n])
        require(not survivors, "necessary-test survivor: " + repr(survivors))
        if k % 1000 == 0:
            print(json.dumps({"through_k": k, "interval_products": products}), flush=True)
    if first_k == 6 and last_k == LAST_K:
        require((pairs, products, largest_half) == (1264758794, 856, 128),
                "unexpected full-range coverage totals")
    return {"k": [first_k, last_k], "broad_pairs": pairs,
            "interval_products": products, "largest_half_list": largest_half,
            "survivors": survivors,
            "full_claim": first_k == 6 and last_k == LAST_K}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", help="small exhaustive cross-check only")
    parser.add_argument("--negative-fixture", action="store_true", help="omit a known candidate; must exit 1")
    parser.add_argument("--first-k", type=int, default=6)
    parser.add_argument("--last-k", type=int, default=LAST_K)
    parser.add_argument("--max-seconds", type=float, default=600.0,
                        help="wall time budget, checked between rows (default 600)")
    args = parser.parse_args()
    require(6 <= args.first_k <= args.last_k <= LAST_K, "invalid k range")
    require(0 < args.max_seconds <= 3600, "wall time budget must be in (0,3600]")
    deadline = monotonic() + args.max_seconds
    checkpoint(deadline)
    small = small_comparisons()
    tail = tail_certificate()
    reference = self_test(deadline, args.negative_fixture)
    result = {"small": small, "reference": reference, "tail": tail}
    if not (args.self_test or args.negative_fixture):
        result["finite"] = full_check(args.first_k, args.last_k, deadline)
    print(json.dumps(result, sort_keys=True), flush=True)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailure as error:
        print("FAIL: " + str(error), file=sys.stderr)
        sys.exit(1)
    except InterruptedCheck as error:
        print("INCOMPLETE: " + str(error), file=sys.stderr)
        sys.exit(2)
