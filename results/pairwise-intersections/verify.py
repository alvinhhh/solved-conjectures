#!/usr/bin/env python3
"""Exhaustive integer check of a 30/31 bound for pairwise-intersection MMS allocations.

Setting: three agents A, B, C with nonnegative additive values over indivisible
goods.  The maximin share (MMS) of an agent is the largest value she can secure
as the least valuable bundle of a three-way partition; a partition attaining it
is an MMS partition.  Choose two agents X, Y and one MMS partition for each.  An
allocation preserves the pair when every nonempty intersection of a bundle of
X's partition with a bundle of Y's partition goes to a single recipient.

arXiv:2612.32199v1 shows that such allocations cannot guarantee every agent
more than 38/39 of her MMS and leaves open whether 38/39 can be guaranteed.
This script checks a twelve-good family showing that nothing above 30/31 can be
guaranteed, so 38/39 cannot (30/31 < 38/39).

What is checked, in integers only:

1. Base instance.  Each listed bundle is one third of its owner's total, so the
   MMS is 31 and the listed partitions are MMS partitions.  All 3^12
   allocations are enumerated; for each pair AB, AC, BC every preserving
   allocation leaves some agent with at most 30.  The preserving allocations
   are enumerated a second time directly as assignments of cells.
2. In each row assign marks 1, 8, 64 to the nonleading goods of the
   successive bundles, bringing each bundle up to 512 with its first good.
   For each subset, check that 512 marks identify exactly an own bundle.
   With base values multiplied by K > 1536, the original and marked parts
   of the value 31K + 512 are separated, forcing unique partitions.
3. Finite witness K = 8192, checked from scratch without using step 2: the
   sets worth exactly the MMS are the three own bundles, and over all 3^12
   allocations every pair-preserving one gives some agent strictly less than
   38/39 of her MMS.
4. Control: the ten-good base example of arXiv:2612.32199v1 (Table 3), whose
   published figures (11 successful allocations, minimal families of sizes
   40, 29, 29, at most 38 under each pair) are reproduced by the same code.

Standard library only, Python 3.9+.  Exit status 0 iff every check passes.
"""

import itertools
import sys

AGENTS = "ABC"
PAIRS = ((0, 1), (0, 2), (1, 2))

TWELVE_VALUES = (
    (0, 20, 11, 18, 1, 9, 3, 9, 5, 1, 15, 1),
    (1, 21, 11, 18, 1, 8, 3, 8, 4, 1, 17, 0),
    (1, 21, 11, 18, 1, 8, 3, 8, 6, 0, 15, 1),
)
TWELVE_BUNDLES = (
    ((1, 2, 3), (4, 5, 6, 7), (8, 9, 10, 11, 12)),
    ((4, 5, 8, 9), (1, 2, 6, 10), (3, 7, 11, 12)),
    ((6, 8, 11), (1, 3, 4, 12), (2, 5, 7, 9, 10)),
)
WITNESS_SCALE = 8192

TEN_VALUES = (
    (25, 22, 19, 14, 11, 11, 8, 5, 1, 1),
    (28, 24, 22, 13, 10, 9, 6, 4, 1, 0),
    (28, 25, 21, 13, 9, 9, 7, 4, 1, 0),
)
TEN_BUNDLES = (
    ((1, 4), (2, 5, 8, 10), (3, 6, 7, 9)),
    ((2, 6, 7), (1, 5, 9, 10), (3, 4, 8)),
    ((3, 5, 6), (2, 4, 9, 10), (1, 7, 8)),
)
TEN_WINNERS = (
    "ACBCBBAACA", "BACCBACABA", "BCAABCCABA", "BCABACACCA", "BCABCAACCA", "BCACABABCA",
    "BCACBAABCA", "BCACBAACBA", "BCCABAAABA", "CABCBABABA", "CBACBAABBA",
)

OUTCOMES = []


def check(label, got, want):
    passed = got == want
    OUTCOMES.append(passed)
    tail = "" if passed else "  (expected %r)" % (want,)
    print("%s %s: %r%s" % ("ok  " if passed else "FAIL", label, got, tail))


def subset_sums(row):
    sums = [0] * (1 << len(row))
    for mask in range(1, len(sums)):
        low = mask & -mask
        sums[mask] = sums[mask ^ low] + row[low.bit_length() - 1]
    return sums


def to_mask(goods):
    return sum(1 << (g - 1) for g in goods)


def survey(values, bundles):
    """Enumerate every allocation of an instance whose three MMS values coincide."""
    n = len(values[0])
    full = (1 << n) - 1
    sums = [subset_sums(row) for row in values]
    parts = [[to_mask(b) for b in agent] for agent in bundles]
    mms = [sums[i][full] // 3 for i in range(3)]
    valid = mms[0] == mms[1] == mms[2] and all(
        sums[i][full] == 3 * mms[i]
        and parts[i][0] | parts[i][1] | parts[i][2] == full
        and sum(bin(p).count("1") for p in parts[i]) == n
        and all(sums[i][p] == mms[i] for p in parts[i])
        and min(values[i]) >= 0
        for i in range(3)
    )
    goal = mms[0]

    # Sets worth exactly the MMS.  Since the total is three times the MMS, the MMS
    # partitions are exactly the partitions into three such sets.
    exact = [[m for m in range(full + 1) if sums[i][m] == goal] for i in range(3)]
    unique = [sorted(exact[i]) == sorted(parts[i]) for i in range(3)]
    partitions = [sum(1 for s in e for t in e if s & t == 0) // 6 for e in exact]

    minimal = [
        sum(
            1
            for m in range(full + 1)
            if sums[i][m] >= goal
            and all(sums[i][m ^ (1 << g)] < goal for g in range(n) if m >> g & 1)
        )
        for i in range(3)
    ]

    cells = [[x & y for x in parts[i] for y in parts[j] if x & y] for i, j in PAIRS]
    flags = bytearray(full + 1)
    for k, group in enumerate(cells):
        for m in range(full + 1):
            if all(m & c in (0, c) for c in group):
                flags[m] |= 1 << k

    sa, sb, sc = sums
    count = 0
    free = [-1, 0]
    kept = [[0, -1, 0] for _ in PAIRS]
    winners = []
    for a in range(full + 1):
        rest = full ^ a
        va = sa[a]
        fa = flags[a]
        b = rest
        while True:
            v = va
            if sb[b] < v:
                v = sb[b]
            if sc[rest ^ b] < v:
                v = sc[rest ^ b]
            count += 1
            if v > free[0]:
                free[0], free[1] = v, 1
            elif v == free[0]:
                free[1] += 1
            if v >= goal:
                winners.append((a, b))
            both = fa & flags[b]
            if both:
                for k in range(3):
                    if both >> k & 1:
                        slot = kept[k]
                        slot[0] += 1
                        if v > slot[1]:
                            slot[1], slot[2] = v, 1
                        elif v == slot[1]:
                            slot[2] += 1
            if b == 0:
                break
            b = (b - 1) & rest

    direct = []
    for group in cells:
        slot = [0, -1, 0]
        for choice in itertools.product(range(3), repeat=len(group)):
            got = [0, 0, 0]
            for cell, who in zip(group, choice):
                got[who] |= cell
            v = min(sa[got[0]], sb[got[1]], sc[got[2]])
            slot[0] += 1
            if v > slot[1]:
                slot[1], slot[2] = v, 1
            elif v == slot[1]:
                slot[2] += 1
        direct.append(slot)

    strings = sorted(
        "".join("A" if a >> g & 1 else "B" if b >> g & 1 else "C" for g in range(n))
        for a, b in winners
    )
    superset = sum(
        1
        for a, b in winners
        if any(own & got == own for i, got in enumerate((a, b, full ^ a ^ b)) for own in parts[i])
    )
    return {
        "n": n, "valid": valid, "mms": mms, "unique": unique, "partitions": partitions,
        "minimal": minimal, "cells": [len(g) for g in cells], "count": count, "free": free,
        "kept": kept, "direct": direct, "winners": strings, "superset": superset,
    }


def marks(bundles):
    """Make the low-order part of a single agent's row."""
    row = [0] * 12
    for step, (lead, *rest) in zip((1, 8, 64), bundles):
        row[lead - 1] = 512 - step * len(rest)
        for g in rest:
            row[g - 1] = step
    return row


def report(tag, values, bundles):
    out = survey(values, bundles)
    check(tag + " listed bundles are disjoint, exhaustive, each one third of the total", out["valid"], True)
    print("     %s MMS %r, cells per pair %r" % (tag, out["mms"], out["cells"]))
    check(tag + " allocations enumerated", out["count"], 3 ** out["n"])
    for k, (i, j) in enumerate(PAIRS):
        name = AGENTS[i] + AGENTS[j]
        check(tag + " pair %s preserving allocations" % name, out["kept"][k][0], 3 ** out["cells"][k])
        check(tag + " pair %s cell enumeration agrees [count, best, ties]" % name, out["direct"][k], out["kept"][k])
    return out


def main():
    base = report("base12", TWELVE_VALUES, TWELVE_BUNDLES)
    check("base12 MMS", base["mms"], [31, 31, 31])
    check("base12 best minimum per pair AB, AC, BC", [slot[1] for slot in base["kept"]], [30, 30, 30])
    print("     base12 unrestricted best minimum %d (%d allocations), allocations with all >= 31: %d"
          % (base["free"][0], base["free"][1], len(base["winners"])))
    print("     base12 MMS partitions per agent %r (unperturbed, not unique)" % (base["partitions"],))

    check("base12 assignments meeting all three shares", len(base["winners"]), 344)
    rows = [marks(bundles) for bundles in TWELVE_BUNDLES]
    for i, row in enumerate(rows):
        check("positive marks " + AGENTS[i], min(row) > 0, True)
        mark_sums = subset_sums(row)
        targets = sorted(to_mask(b) for b in TWELVE_BUNDLES[i])
        check("mark range " + AGENTS[i], (min(mark_sums), max(mark_sums)), (0, 1536))
        check("bundles with 512 marks " + AGENTS[i],
              [m for m, v in enumerate(mark_sums) if v == 512], targets)
    check("30/31 < 38/39", 30 * 39 < 38 * 31, True)

    scale = WITNESS_SCALE
    moved = tuple(tuple(scale * v + d for v, d in zip(TWELVE_VALUES[i], rows[i])) for i in range(3))
    for i in range(3):
        print("     witness %s %s" % (AGENTS[i], " ".join(str(v) for v in moved[i])))
    wit = report("witness", moved, TWELVE_BUNDLES)
    check("witness MMS", wit["mms"], [31 * scale + 512] * 3)
    check("witness sets worth the MMS are exactly the own bundles", wit["unique"], [True] * 3)
    check("witness MMS partitions per agent", wit["partitions"], [1, 1, 1])
    best = [slot[1] for slot in wit["kept"]]
    check("witness best minimum per pair AB, AC, BC", best, [247078, 247141, 247141])
    check("witness best minimum at most 30K + 1536", all(v <= 30 * scale + 1536 for v in best), True)
    check("witness best minimum below 38/39 of the MMS", all(39 * v < 38 * (31 * scale + 512) for v in best), True)
    print("     witness unrestricted best minimum %d (%d allocations), allocations with all >= MMS: %d"
          % (wit["free"][0], wit["free"][1], len(wit["winners"])))

    ten = report("ten", TEN_VALUES, TEN_BUNDLES)
    check("ten MMS", ten["mms"], [39, 39, 39])
    check("ten minimal acceptable families", ten["minimal"], [40, 29, 29])
    check("ten allocations with all >= 39", ten["winners"], sorted(TEN_WINNERS))
    check("ten such allocations giving someone a superset of an own bundle", ten["superset"], 0)
    check("ten best minimum per pair AB, AC, BC", [slot[1] for slot in ten["kept"]], [38, 38, 38])

    failed = OUTCOMES.count(False)
    if failed:
        print("RESULT: FAIL (%d checks, %d failed)" % (len(OUTCOMES), failed))
    else:
        print("RESULT: PASS (all %d checks)" % len(OUTCOMES))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
