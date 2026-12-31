#!/usr/bin/env python3
"""Compare two tests for a map between finite functional graphs.

These finite examples illustrate why different components can share a target.
The cardinal counts and the arguments about infinite paths use no computation.
"""

from itertools import product


def cycle_lengths(a):
    """Set of lengths of the directed cycles, found by following each orbit."""
    lengths = set()
    for x in range(len(a)):
        seen = {}
        while x not in seen:
            seen[x] = len(seen)
            x = a[x]
        lengths.add(len(seen) - seen[x])
    return lengths


def targets(a, maps):
    """Enumerate g, then every b satisfying b[g[x]] = g[a[x]]."""
    n = len(a)
    found = set()
    for g in maps:
        b = [None] * n
        for x in range(n):
            y = g[a[x]]
            if b[g[x]] is not None and b[g[x]] != y:
                break
            b[g[x]] = y
        else:
            holes = [i for i, value in enumerate(b) if value is None]
            for continuation in product(range(n), repeat=len(holes)):
                for i, y in zip(holes, continuation):
                    b[i] = y
                found.add(tuple(b))
    return found


def check():
    total = 0
    for n in range(1, 5):
        maps = list(product(range(n), repeat=n))
        lengths = {a: cycle_lengths(a) for a in maps}
        for a in maps:
            direct = targets(a, maps)
            for b in maps:
                # Each source cycle can choose its own target cycle.
                predicted = all(any(m % d == 0 for d in lengths[b]) for m in lengths[a])
                if predicted != (b in direct):
                    raise AssertionError((a, b, predicted))
                total += 1
    if total != sum(n ** (2 * n) for n in range(1, 5)):
        raise AssertionError(total)

    # One fixed point absorbs a separate 2-cycle. The two maps have
    # different sets of cycle lengths, yet there are maps both ways.
    a, b = (0, 2, 1), (0, 0, 0)
    maps = list(product(range(3), repeat=3))
    if cycle_lengths(a) == cycle_lengths(b) or b not in targets(a, maps) or a not in targets(b, maps):
        raise AssertionError("the absorption example failed")
    print(f"Matched both tests on {total:,} ordered pairs of maps of sizes 1 to 4.")


if __name__ == "__main__":
    check()
