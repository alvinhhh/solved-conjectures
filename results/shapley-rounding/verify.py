#!/usr/bin/env python3
"""Exhaustive exact verification for monotone Boolean games on at most 5 voters.

Voter i is bit i of a coalition; bit s of a truth table is its value at s.
A simple game is monotone and normalized: v(empty)=0 and v(all)=1.
Both constant monotone functions are also checked, with zero pivot powers.
For constants the error bounds hold; the normalized simplicity conclusion
is checked only for simple input games.

For each k, the retained voters are 0,...,k-1. Each section is rounded to
one precisely when strictly more than half its tail coalitions win.
The pivot index uses uniformly distributed voter orders. Delta is the sum
of the original indices of voters k,...,n-1. With C=2+2*2**k and D=1+k*C,
the checks are |phi_i(v)-phi_i(round(v))| <= C*delta for retained voters,
the full-vector L1 error <= D*delta, and simplicity when D*delta < 1.
Rounded indices are extended by zero on the tail. Every comparison uses
integers with factorial denominators. No floating-point arithmetic is used.

All labelled monotone truth tables are generated recursively by their two
sections on the last voter, retaining every ordered pair lower <= upper.
There is no symmetry reduction. Keeping the first k voters suffices for
every retained set of size k by relabelling. The factorial subset formula
is compared with a separate direct enumeration of every permutation.

Run with Python 3.10 or later. Output is deterministic, including with -O.
"""

from itertools import permutations
from math import factorial


def require(condition, message):
    """A verification guard that remains active under Python optimization."""
    if not condition:
        raise RuntimeError(message)


def monotone(table, n):
    for coalition in range(1 << n):
        if (table >> coalition) & 1:
            for voter in range(n):
                if not ((table >> (coalition | (1 << voter))) & 1):
                    return False
    return True


def validate(table, n):
    if type(n) is not int or not 1 <= n <= 5:
        raise ValueError("voter count must be an integer from 1 through 5")
    if type(table) is not int or not 0 <= table < (1 << (1 << n)):
        raise ValueError("truth table is out of range")
    if not monotone(table, n):
        raise ValueError("truth table must be monotone")


def simple(table, n):
    return not (table & 1) and bool((table >> ((1 << n) - 1)) & 1)


def monotone_tables(n):
    if n == 0:
        return (0, 1)
    smaller = monotone_tables(n - 1)
    shift = 1 << (n - 1)
    return tuple(lower | (upper << shift)
                 for lower in smaller for upper in smaller
                 if (lower & upper) == lower)


def factorial_pivots(table, n):
    """Return integer pivot numerators with common denominator n!."""
    validate(table, n)
    result = []
    for voter in range(n):
        bit = 1 << voter
        numerator = 0
        for coalition in range(1 << n):
            if coalition & bit:
                continue
            difference = (((table >> (coalition | bit)) & 1)
                          - ((table >> coalition) & 1))
            size = coalition.bit_count()
            numerator += difference * factorial(size) * factorial(n - size - 1)
        result.append(numerator)
    return tuple(result)


def permutation_pivots(table, n):
    """Independently count first winning steps over all voter orders."""
    validate(table, n)
    counts = [0] * n
    if table == 0 or table == (1 << (1 << n)) - 1:
        return tuple(counts)
    for order in permutations(range(n)):
        coalition = 0
        for voter in order:
            coalition |= 1 << voter
            if (table >> coalition) & 1:
                counts[voter] += 1
                break
        else:
            raise RuntimeError("nonconstant monotone game has no pivot")
    return tuple(counts)


def checked_pivots(table, n):
    formula = factorial_pivots(table, n)
    direct = permutation_pivots(table, n)
    require(formula == direct, f"pivot mismatch: n={n}, table={table}")
    require(all(value >= 0 for value in formula), "negative pivot power")
    expected = factorial(n) if simple(table, n) else 0
    require(sum(formula) == expected, "pivot efficiency mismatch")
    return formula


def round_sections(table, n, k):
    validate(table, n)
    if type(k) is not int or not 1 <= k < n:
        raise ValueError("retained count must be an integer between 1 and n-1")
    tail_count = 1 << (n - k)
    rounded = 0
    for retained in range(1 << k):
        wins = sum((table >> (retained | (tail << k))) & 1
                   for tail in range(tail_count))
        if 2 * wins > tail_count:
            rounded |= 1 << retained
    require(monotone(rounded, k), "rounding failed to preserve monotonicity")
    return rounded


def check_bounds(table, n, k, original, rounded, rounded_powers):
    denominator = factorial(n)
    scale = denominator // factorial(k)
    extended = tuple(value * scale for value in rounded_powers) + (0,) * (n - k)
    delta_numerator = sum(original[k:])
    errors = tuple(abs(left - right) for left, right in zip(original, extended))
    c = 2 + 2 * (1 << k)
    d = 1 + k * c
    context = f"n={n}, k={k}, table={table}, rounded={rounded}"
    require(all(error <= c * delta_numerator for error in errors[:k]),
            "individual retained bound failed: " + context)
    require(sum(errors) <= d * delta_numerator,
            "full-vector L1 bound failed: " + context)
    small = d * delta_numerator < denominator
    if simple(table, n) and small:
        require(simple(rounded, k), "simplicity conclusion failed: " + context)
    return int(simple(table, n) and small)


def fixtures():
    for n in range(1, 6):
        for table in (0, (1 << (1 << n)) - 1):
            require(checked_pivots(table, n) == (0,) * n,
                    "constant fixture failed")
    require(checked_pivots(0b10, 1) == (1,), "one-voter fixture failed")
    require(checked_pivots(0b1000, 2) == (1, 1), "unanimity fixture failed")
    require(checked_pivots(0b1110, 2) == (1, 1), "OR fixture failed")
    require(checked_pivots(0b1010, 2) == (2, 0), "dictator fixture failed")
    require(checked_pivots(0b1100, 2) == (0, 2), "tail dictator fixture failed")
    require(round_sections(0b1100, 2, 1) == 0, "ties must round to zero")
    require(round_sections(0b1110, 2, 1) == 0b10, "mixed tie fixture failed")
    require(round_sections(0b1000, 2, 1) == 0, "upper tie fixture failed")
    require(round_sections(0b1010, 2, 1) == 0b10,
            "retained dictator fixture failed")
    for call in (lambda: validate(0, 0), lambda: validate(-1, 2),
                 lambda: validate(16, 2), lambda: validate(0b0001, 2),
                 lambda: round_sections(0, 2, 0),
                 lambda: round_sections(0, 2, 2)):
        try:
            call()
        except ValueError:
            pass
        else:
            raise RuntimeError("invalid-input guard failed")
    try:
        require(False, "guard fixture")
    except RuntimeError:
        pass
    else:
        raise RuntimeError("verification guards are inactive")


def main():
    fixtures()
    expected_counts = (0, 3, 6, 20, 168, 7581)
    total_tables = total_simple = total_pairs = total_small = 0
    pivot_cache = {}
    print("Exact monotone-game checker; factorial and permutation indices agree.")
    print("Constants have zero powers; normalized simplicity uses simple inputs.")
    for n in range(1, 6):
        tables = monotone_tables(n)
        require(len(tables) == expected_counts[n], "enumeration count mismatch")
        require(len(set(tables)) == len(tables), "duplicate labelled truth tables")
        simple_count = pairs = small_count = 0
        for table in tables:
            powers = checked_pivots(table, n)
            pivot_cache[n, table] = powers
            simple_count += int(simple(table, n))
            for k in range(1, n):
                rounded = round_sections(table, n, k)
                rounded_powers = pivot_cache.get((k, rounded))
                if rounded_powers is None:
                    rounded_powers = checked_pivots(rounded, k)
                    pivot_cache[k, rounded] = rounded_powers
                small_count += check_bounds(table, n, k, powers, rounded,
                                            rounded_powers)
                pairs += 1
        require(simple_count == len(tables) - 2, "normalization count mismatch")
        print(f"n={n}: monotone={len(tables)}, simple={simple_count}, "
              f"roundings={pairs}, small-tail-simple={small_count}")
        total_tables += len(tables)
        total_simple += simple_count
        total_pairs += pairs
        total_small += small_count
    require(total_tables == 7778 and total_simple == 7768 and total_pairs == 30874,
            "total coverage mismatch")
    print(f"PASS: {total_tables} labelled monotone tables, {total_simple} simple "
          f"games, {total_pairs} roundings, {total_small} simplicity checks.")
    print("PASS: constant, strict-tie, known-index and active-guard fixtures.")


if __name__ == "__main__":
    main()
