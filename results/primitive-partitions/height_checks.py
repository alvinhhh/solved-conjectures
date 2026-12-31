#!/usr/bin/env python3
"""Check the finite proof computations in PROOF.md, using only the stdlib.

This checks explicit witnesses, not an exact-height lookup table. Infinite
claims still depend on the mathematical arguments in the document.
"""

from itertools import combinations
from math import gcd


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def c(j):
    return 2 * 3**j - 2**j


def primitive(values):
    a = sorted(values)
    return bool(a) and a[0] > 0 and len(set(a)) == len(a) and all(
        y % x for x, y in combinations(a, 2)
    )


def slots(limit):
    result = []
    j = 0
    while c(j) <= limit:
        result.extend((m * c(j), m, j) for m in range(1, limit // c(j) + 1)
                      if gcd(m, 6) == 1)
        j += 1
    return sorted(result)


def canonical(selected):
    rows = {}
    for _, m, j in selected:
        rows.setdefault(m, []).append(j)
    result = []
    for m, indices in rows.items():
        r = len(indices)
        require(sorted(indices) == list(range(r)), "noninitial row")
        result.extend(m * 2**(r - 1 - i) * 3**i for i in range(r))
    return tuple(sorted(result))


def progression_totals(limit):
    count = total = j = 0
    while c(j) <= limit:
        for residue in (1, 5):
            n = max(0, (limit // c(j) - residue) // 6 + 1)
            count += n
            total += c(j) * (n * residue + 3 * n * (n - 1))
        j += 1
    return count, total


def finite_start():
    ordered = slots(124)
    require(len(ordered) >= 56, "insufficient slot enumeration")
    weights = [w for w, _, _ in ordered]
    prefix = [0]
    bases = {}
    for k in range(1, 57):
        prefix.append(prefix[-1] + weights[k - 1])
        bases[k] = canonical(ordered[:k])
        require(len(bases[k]) == k and primitive(bases[k]),
                "invalid minimum construction at k=%d" % k)
        require(sum(bases[k]) == prefix[k], "minimum sum mismatch")
    require((weights[54], prefix[54], prefix[55], weights[55]) ==
            (121, 3228, 3349, 124), "incorrect threshold values")
    require(weights[53] < 121 and prefix[54] <= 3348 < prefix[55],
            "incorrect last N with boundary below 121")
    require(prefix[55] <= 3349 < prefix[56], "incorrect first N at 121")
    for t in range(125):
        direct = [w for w in weights if w <= t]
        require(progression_totals(t) == (len(direct), sum(direct)),
                "arithmetic progression mismatch at t=%d" % t)

    outcomes = {"K": 0, "K-1": 0, "N=6": 0}
    tests = 0
    for k in range(2, 56):
        base = bases[k]
        for d in range(1, weights[k]):
            target = prefix[k] + d
            witness = None
            for count in (1, 2):
                for removed in combinations(base, count):
                    remaining = set(base).difference(removed)
                    trial = tuple(sorted(remaining | {sum(removed) + d}))
                    if (len(trial) == k - count + 1 and primitive(trial)
                            and (len(trial) >= 2 or target == 6)):
                        witness = trial
                        break
                if witness is not None:
                    break
            require(witness is not None,
                    "no witness at k=%d, d=%d, N=%d" % (k, d, target))
            require(sum(witness) == target and len(witness) in (k - 1, k),
                    "incorrect witness sum or size")
            outcomes["N=6" if target == 6 else
                     "K" if len(witness) == k else "K-1"] += 1
            tests += 1
    require(tests == 3414 and outcomes["N=6"] == 1,
            "incorrect finite test count or exception")
    for n in (1, 2, 3, 4, 6):
        require(not any(sum(a) == n and primitive(a)
                        for r in range(2, n + 1)
                        for a in combinations(range(1, n), r)),
                "incorrect zero-height exception")
    for n, a in ((5, (2, 3)), (7, (2, 5)), (8, (3, 5)), (9, (2, 7))):
        require(sum(a) == n and primitive(a), "incorrect small pair")
    return outcomes


def bounded_subset_sums(costs):
    """All costs are nonnegative; truncation cannot lose a gain <= 24."""
    sums = [{0}]
    for cost in costs:
        sums.append(set())
        for count in range(len(sums) - 1, 0, -1):
            sums[count].update(s + cost for s in sums[count - 1]
                               if s + cost <= 24)
    return sums


def residue_table():
    listed = {1, 4, 5, 7, 11, 13, 17, 19, 20, 23}
    actual = {n % 24 for n in range(1, 97)
              if gcd(n, 6) == 1 or (n % 4 == 0 and gcd(n // 4, 6) == 1)}
    require(actual == listed, "incorrect two-column residues")
    groups = (
        ((0, 23), {1, 3, 4, 7}),
        ((1, 2, 3, 20, 21, 22), {1, 2, 7}),
        ((4, 19), {2, 5}),
        ((5, 6, 17, 18), {1, 4, 5}),
        ((7, 8, 9, 10, 13, 14, 15, 16), {1, 2, 3, 5, 11}),
        ((11, 12), {1, 3, 4, 5, 7, 11}),
    )
    expected = {q: missing for qs, missing in groups for q in qs}
    require(sum(len(qs) for qs, _ in groups) == len(expected) == 24,
            "residue table repeats or omits a class")
    for q in range(24):
        window = [v for v in range(-24, 25) if (v + q) % 24 in listed]
        removals = bounded_subset_sums([-v for v in window if v <= 0])
        additions = bounded_subset_sums([v for v in window if v > 0])
        gains = {r + a for rs, adds in zip(removals, additions)
                 for r in rs for a in adds if r + a <= 24}
        missing = set(range(1, 25)).difference(gains)
        require(missing == expected[q], "incorrect missing gains at q=%d" % q)
        require(set(range(12, 25)) <= gains, "unfilled required excess")


def local_arithmetic():
    require([c(j) for j in range(5)] == [1, 4, 14, 46, 146],
            "incorrect first column weights")
    require(max(5 * c(2), 7 * c(2), 11 * c(1), c(3)) < 110,
            "small-row slots not forced below the window")
    require(min(13, 5 * 4, 7 * 4, 11 * 2, 2**4) > 11,
            "incorrect noncanonical cost bounds")
    smooth = set()
    power3 = 1
    while power3 <= 76:
        n = power3
        while n <= 76:
            smooth.add(n)
            n *= 2
        power3 *= 3
    four_rows = {a for a in combinations(sorted(smooth), 4)
                 if sum(a) <= 76 and primitive(a)}
    require(four_rows == {(8, 12, 18, 27), (12, 16, 18, 27)},
            "incorrect exhaustive four-entry row classification")
    require(76 == 3**4 - 2**4 + 11 and 121 > 5 * 24,
            "incorrect excess or stability threshold")
    # Odd and even gain choices reduce to these six residue cases.
    for s in range(6):
        if s % 2:
            require(any((4 * m - s) % 3 for m in (1, 5)),
                    "no permissible odd-gain residue")
        else:
            require(any((y - s) % 6 in (1, 5) for y in (1, 5)),
                    "no permissible even-gain residue")
    # The nearest-even split is periodic under D -> D+4.
    for d in range(4):
        s = 2 * ((d + 2) // 4)
        require(s % 2 == 0 and abs(2 * s - d) <= 2,
                "incorrect nearest-even split")
    require(25 > 4 * 6 and 121 > 4 * 30 and 121 > 34,
            "incorrect interval length or split endpoint bound")


def main():
    outcomes = finite_start()
    residue_table()
    local_arithmetic()
    print("PASS: 3414 finite-start constructions %s" % outcomes)
    print("PASS: 56 canonical prefixes; cutoff N=3348/3349; 125 slot totals")
    print("PASS: 24 residue classes, all gains 1..24; four-entry rows; gain residues")
    print("Scope: finite proof computations and explicit witnesses; no exact-height lookup")


if __name__ == "__main__":
    main()
