#!/usr/bin/env python3
"""Check ordinary 2- and 3-trades for two binary omission generators.

Python 3.10+, standard library only.  No subprocesses, files, or network access
are needed at runtime.  The default covers N=5..9; --max-n 10 requests all rows.
The five-second process CPU limit applies to setup and self-tests as well.
"""

from __future__ import annotations

import argparse
from itertools import combinations, combinations_with_replacement, product
import math
import signal
import sys
import time


# (neither 2 nor 3, shortest 2, shortest 3, unordered pairs, max frontier).
# Independent reference values are checked after each classification.
EXPECTED = {
    5: (66, 0, 0, 66, 3),
    6: (347, 17, 0, 364, 4),
    7: (1442, 379, 0, 1821, 6),
    8: (4919, 3667, 0, 8586, 7),
    9: (14399, 24551, 0, 38950, 9),
    10: (37495, 134579, 10, 172084, 10),
}
FIELD_BITS = 6
VALUE_LIMIT = 32


class CheckFailure(Exception):
    """A reference value or independent control failed."""


class CpuLimit(Exception):
    """The bounded CPU allowance was exhausted."""


def require(condition: bool, message: str) -> None:
    # Deliberately independent of Python's -O/-OO assertion removal.
    if not condition:
        raise CheckFailure(message)


class Budget:
    def __init__(self, seconds: float) -> None:
        self.deadline = time.process_time() + seconds

    def check(self) -> None:
        if time.process_time() >= self.deadline:
            raise CpuLimit("CPU allowance exhausted; unfinished rows are unchecked")


def guard_mask(length: int) -> int:
    return sum(1 << (FIELD_BITS * j + 5) for j in range(length))


def pack(values: tuple[int, ...]) -> int:
    if any(x < 0 or x >= VALUE_LIMIT for x in values):
        raise ValueError("packed digits must lie in 0..31")
    return sum(x << (FIELD_BITS * j) for j, x in enumerate(values))


def packed_leq(left: int, right: int, guard: int) -> bool:
    return (((right | guard) - left) & guard) == guard


def scalar_leq(left: tuple[int, ...], right: tuple[int, ...]) -> bool:
    return all(x <= y for x, y in zip(left, right))


def prefix(bits: int, n: int) -> tuple[int, ...]:
    total = 0
    values = []
    for j in range(n):
        total += (bits >> j) & 1
        values.append(total)
    return tuple(values)


class Paths:
    """A small binary path poset, with bitset downsets and upsets."""

    def __init__(self, n: int, budget: Budget) -> None:
        if not 1 <= n <= 10:
            raise ValueError("binary path tables are bounded to N=1..10")
        self.n = n
        self.guard = guard_mask(n)
        entries = sorted(
            (pack(p), bits, p)
            for bits in range(1 << n)
            for p in (prefix(bits, n),)
        )
        self.values = tuple(e[0] for e in entries)
        self.ids = tuple(e[1] for e in entries)
        self.scalar = tuple(e[2] for e in entries)
        self.index = [0] * len(entries)
        for i, bits in enumerate(self.ids):
            self.index[bits] = i
        size = len(entries)
        self.full = (1 << size) - 1
        self.down = [0] * size
        self.up = [1 << i for i in range(size)]
        guard = self.guard
        values = self.values
        up = self.up
        for i, value in enumerate(values):
            if i % 32 == 0:
                budget.check()
            own = 1 << i
            lower = own
            guarded = value | guard
            # Numeric packed order is a linear extension of prefix dominance.
            # Thus any path strictly below i already has an index below i.
            for j in range(i):
                if ((guarded - values[j]) & guard) == guard:
                    lower |= 1 << j
                    up[j] |= own
            self.down[i] = lower
        budget.check()

    def frontier(self, a: int, b: int) -> tuple[int, ...]:
        remaining = self.full ^ (self.down[a] | self.down[b])
        result = []
        while remaining:
            first = remaining & -remaining
            i = first.bit_length() - 1
            result.append(i)
            # The first remaining path is minimal.  Remove its entire upset.
            remaining &= ~self.up[i]
        return tuple(result)

    def pair(self, a: int, b: int) -> tuple[int, int]:
        if (self.down[a] & (1 << b)) or (self.down[b] & (1 << a)):
            raise ValueError("generators must be distinct and incomparable")
        frontier = self.frontier(a, b)
        values = self.values
        bad = tuple(values[i] for i in frontier)
        return shortest_packed(values[a], values[b], bad, self.guard), len(bad)


def shortest_packed(a: int, b: int, bad: tuple[int, ...], guard: int) -> int:
    """Return 2, 3, or 0 (neither), permitting repeated paths on both sides."""
    g0 = 2 * a | guard
    g1 = a + b | guard
    g2 = 2 * b | guard
    for x, y in combinations_with_replacement(bad, 2):
        total = x + y
        if (
            ((g0 - total) & guard) == guard
            or ((g1 - total) & guard) == guard
            or ((g2 - total) & guard) == guard
        ):
            return 2
    g0 = 3 * a | guard
    g1 = 2 * a + b | guard
    g2 = a + 2 * b | guard
    g3 = 3 * b | guard
    for x, y, z in combinations_with_replacement(bad, 3):
        total = x + y + z
        if (
            ((g0 - total) & guard) == guard
            or ((g1 - total) & guard) == guard
            or ((g2 - total) & guard) == guard
            or ((g3 - total) & guard) == guard
        ):
            return 3
    return 0


def scalar_frontier(
    paths: tuple[tuple[int, ...], ...],
    a: tuple[int, ...],
    b: tuple[int, ...],
) -> tuple[tuple[int, ...], ...]:
    bad = tuple(p for p in paths if not scalar_leq(p, a) and not scalar_leq(p, b))
    return tuple(
        p for p in bad if not any(q != p and scalar_leq(q, p) for q in bad)
    )


def shortest_scalar(
    a: tuple[int, ...],
    b: tuple[int, ...],
    bad: tuple[tuple[int, ...], ...],
) -> int:
    """Small independent oracle: ordinary tuples, no packed comparisons."""
    for k in (2, 3):
        good_sums = tuple(
            tuple(copies * x + (k - copies) * y for x, y in zip(a, b))
            for copies in range(k + 1)
        )
        for chosen in combinations_with_replacement(bad, k):
            total = tuple(map(sum, zip(*chosen)))
            if any(scalar_leq(total, good) for good in good_sums):
                return k
    return 0


def selftest(budget: Budget) -> dict[int, Paths]:
    # Exhaustive small digits include guard-boundary and inter-field borrow cases.
    samples = tuple(product((0, 1, 15, 16, 30, 31), repeat=2))
    guard = guard_mask(2)
    for left in samples:
        budget.check()
        for right in samples:
            require(
                packed_leq(pack(left), pack(right), guard) == scalar_leq(left, right),
                "packed comparison disagrees with scalar comparison",
            )
    require(pack((30, 0)) < pack((29, 1)), "numeric-order negative control changed")
    require(
        not packed_leq(pack((30, 0)), pack((29, 1)), guard),
        "cross-field borrow was incorrectly accepted",
    )
    require(3 * pack((10, 9)) == pack((30, 27)), "three-path sum has a carry")

    small = Paths(5, budget)
    count = 0
    for a, pa in enumerate(small.scalar):
        budget.check()
        for b, pb in enumerate(small.scalar):
            below = scalar_leq(pa, pb)
            require(bool(small.down[b] & (1 << a)) == below, "wrong downset")
            require(bool(small.up[a] & (1 << b)) == below, "wrong upset")
            if b <= a or below or scalar_leq(pb, pa):
                continue
            oracle = scalar_frontier(small.scalar, pa, pb)
            found = tuple(small.scalar[i] for i in small.frontier(a, b))
            require(set(found) == set(oracle), "minimal bad frontier is wrong")
            require(small.pair(a, b)[0] == shortest_scalar(pa, pb, oracle), "N=5 oracle mismatch")
            count += 1
    require(count == 66, "small scalar oracle did not enumerate 66 pairs")
    for a, b in ((0, 0), (small.index[0], small.index[1])):
        try:
            small.pair(a, b)
        except ValueError:
            pass
        else:
            raise CheckFailure("comparable or duplicate generators were accepted")

    # A repeat is essential here: the minimal bad frontier consists only of 50.
    six = Paths(6, budget)
    a, b = six.index[3], six.index[60]
    front = six.frontier(a, b)
    require(tuple(six.ids[i] for i in front) == (50,), "repeat fixture frontier changed")
    require(six.pair(a, b)[0] == 2, "repeat-only two-trade was missed")
    require(
        not tuple(combinations(front, 2)) and not tuple(combinations(front, 3)),
        "repeat-free negative control unexpectedly has a candidate",
    )
    require(
        scalar_leq(tuple(2 * x for x in prefix(50, 6)), tuple(x + y for x, y in zip(prefix(3, 6), prefix(60, 6)))),
        "repeat fixture is not a scalar two-trade",
    )

    ten = Paths(10, budget)
    a, b = ten.index[19], ten.index[676]
    front = tuple(ten.scalar[i] for i in ten.frontier(a, b))
    require(ten.pair(a, b)[0] == 3, "known N=10 shortest-three fixture failed")
    require(shortest_scalar(prefix(19, 10), prefix(676, 10), front) == 3, "scalar N=10 fixture failed")
    losers = (14, 624, 898)
    pa, pb = prefix(19, 10), prefix(676, 10)
    for bits in losers:
        p = prefix(bits, 10)
        require(not scalar_leq(p, pa) and not scalar_leq(p, pb), "fixture has a winning loser")
    total = tuple(map(sum, zip(*(prefix(bits, 10) for bits in losers))))
    require(scalar_leq(total, tuple(x + 2 * y for x, y in zip(pa, pb))), "N=10 witness inequality failed")
    require(not scalar_leq(total, tuple(3 * x for x in pa)), "wrong generator multiplicity was accepted")
    require(scalar_leq(prefix(0, 10), pa), "winning-loser mutation was not detected")

    # Section 9, checked independently in its original (3,3,5) class capacities.
    profiles = tuple(
        (x, x + y, x + y + z)
        for x, y, z in product(range(4), range(4), range(6))
    )
    r, s = (2, 4, 7), (3, 5, 6)
    front = scalar_frontier(profiles, r, s)
    require(shortest_scalar(r, s, front) == 3, "section 9 is not shortest three")
    witness = ((0, 3, 8), (3, 3, 7), (3, 6, 6))
    require(all(not scalar_leq(p, r) and not scalar_leq(p, s) for p in witness), "section 9 witness includes a winner")
    require(tuple(map(sum, zip(*witness))) == tuple(3 * x for x in r), "section 9 witness is unbalanced")
    budget.check()
    return {5: small, 6: six, 10: ten}


def check_row(n: int, paths: Paths, budget: Budget) -> tuple[int, int, int, int, int]:
    expected = EXPECTED[n]
    # An independent count before classifying any game catches missing partners.
    total_pairs = sum(i + 1 - lower.bit_count() for i, lower in enumerate(paths.down))
    require(total_pairs == expected[3], f"N={n}: wrong incomparable-pair count")
    neither = short2 = short3 = pairs = maximum = 0
    for b in range(len(paths.values)):
        partners = ((1 << b) - 1) & ~paths.down[b]
        while partners:
            if pairs % 64 == 0:
                budget.check()
            bit = partners & -partners
            partners ^= bit
            a = bit.bit_length() - 1
            result, width = paths.pair(a, b)
            pairs += 1
            maximum = max(maximum, width)
            if result == 2:
                short2 += 1
            elif result == 3:
                short3 += 1
            else:
                neither += 1
    budget.check()
    result = (neither, short2, short3, pairs, maximum)
    require(result == expected, f"N={n}: reference mismatch: got {result}, expected {expected}")
    return result


def install_cpu_backstop(seconds: float) -> None:
    # process_time() provides frequent clean exits.  POSIX RLIMIT_CPU is an
    # additional backstop in case a future edit forgets a polling point.
    try:
        import resource
    except ImportError:
        return

    def expired(_signum: int, _frame: object) -> None:
        raise CpuLimit("operating-system CPU limit reached; unfinished rows are unchecked")

    signal.signal(signal.SIGXCPU, expired)
    soft, hard = resource.getrlimit(resource.RLIMIT_CPU)
    used = resource.getrusage(resource.RUSAGE_SELF)
    limit = max(1, math.ceil(used.ru_utime + used.ru_stime + seconds))
    if hard != resource.RLIM_INFINITY:
        limit = min(limit, hard)
    if soft == resource.RLIM_INFINITY or limit < soft:
        resource.setrlimit(resource.RLIMIT_CPU, (limit, hard))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-n", type=int, default=5, choices=range(5, 11))
    parser.add_argument("--max-n", type=int, default=9, choices=range(5, 11))
    parser.add_argument("--cpu-seconds", type=float, default=5.0, help="CPU allowance, greater than 0 and at most 5 (default: 5)")
    parser.add_argument("--self-test-only", action="store_true")
    args = parser.parse_args()
    if args.min_n > args.max_n:
        parser.error("--min-n must not exceed --max-n")
    if not math.isfinite(args.cpu_seconds) or not 0 < args.cpu_seconds <= 5:
        parser.error("--cpu-seconds must be greater than 0 and at most 5")
    try:
        budget = Budget(args.cpu_seconds)
        install_cpu_backstop(args.cpu_seconds)
        cache = selftest(budget)
        print("SELFTEST PASS", flush=True)
        if args.self_test_only:
            print("PASS self_test_only=1", flush=True)
            return 0
        checked = 0
        for n in range(args.min_n, args.max_n + 1):
            paths = cache.pop(n, None)
            if paths is None:
                paths = Paths(n, budget)
            neither, short2, short3, pairs, maximum = check_row(n, paths, budget)
            checked += pairs
            print(
                f"ROW n={n} neither_2_nor_3={neither} shortest2={short2} "
                f"shortest3={short3} pairs={pairs} max_frontier={maximum}",
                flush=True,
            )
        print(f"PASS n={args.min_n}..{args.max_n} pairs={checked}", flush=True)
        return 0
    except CpuLimit as exc:
        print(f"LIMIT: {exc}", file=sys.stderr, flush=True)
        return 2
    except (CheckFailure, ValueError, OSError) as exc:
        print(f"FAIL: {exc}", file=sys.stderr, flush=True)
        return 1


if __name__ == "__main__":
    sys.exit(main())
