"""Exact local checks for LOWER.md. No sampling or graph classification."""

from fractions import Fraction
from itertools import permutations

budget = 12 * 135
reserve = Fraction(1827, 2)
remaining = budget - (1248 - reserve) - 615
tests = 0


def check(predicate, *context):
    global tests
    tests += 1
    if not predicate:
        raise ArithmeticError(context)


# For k >= 6 both minima increase with k. A charged vertex has a distinct successor.
check(3075 * 2 - 615 * 6 == 2460 > budget, "uncharged six")
check(2 * (1768 * 6 - 10452 + 692) == 1696 > budget, "two sixes")
check(3075 + 1233 - 4 * 615 == 1848 > budget, "five with one equal")
for j in range(2, 6):
    for r in range(j, 6):
        net = 3075 + 1233*r - 1848*(r-j) - 1307*(5-r)
        check(net >= budget and (net == budget) == (j == r == 2), "five", j, r)

# Each 594 payment at a vertex needs an adjacent distinct payer.
for r in (3, 4):
    nets = [1233*r - 1827*(4-r) - 594*i for i in range(r)]
    if r == 4:
        check(min(nets) == 3150 > budget, "four high neighbors")
    else:
        check(nets == [1872, 1278, 684], "three high neighbors")
        check(2*nets[2] <= budget < min(nets[0], sum(nets[1:]), 3*nets[2]),
              "only two payers with two payments each")

# Vertices 2 and 3 are the nonadjacent tips. Every start permits all four.
starts = {p[0] for p in permutations(range(4))
          if all({a,b} != {2,3} for a,b in zip(p,p[1:]))}
check(starts == set(range(4)), "diamond")
check((7 - len(starts)) + 3 < 7, "avoid a tip")

# Nonrow paths with at least two cubics, allowing refunds at every eligible end.
for m in range(2, 7):
    for low in range(3):
        if (m == 6 and low) or (m == 2 and low == 2):
            continue
        refunds = (4 - low) * 1293 if m >= 5 else 0
        net = (m-2)*1857 + low*(15-reserve) + (2-low)*3090 - refunds
        if (m, low) in ((3, 2), (5, 2)):
            check(net == {3: 60, 5: 1188}[m], "path", m, low, net)
        else:
            check(net > budget, "path", m, low, net)
check(3*(1857-1293) == 1692 > budget, "cycle")
for k in (1, 2, 3):
    check(1233 - (3-k)*431 >= 371*k, "matched", k)
check(1188 + 2*371 == 1930 > budget, "five cubics")
check(remaining == Fraction(1341, 2), "singleton and five")

# The extra request of at most 572 at g = 6 is permitted only when t = 1.
for b in range(1, 5):
    for t in range(5-b):
        for ends in range(5-b-t):
            lower = 4 - b - ends - t
            funds = 3081*b + 1233*(t+ends)
            if t == 0:
                for k in range(lower+1):
                    net = funds - 2154*ends - 431*(lower-k)
                    check(net >= 318 + 431*k, "short suffix", b, ends, k)
                continue
            if ends == 0:
                net = funds - 2132*(t-1) - 1307*lower
                check(net == 4388*b + 408*t - 3096 >= 1700, "A", b, t)
            net = funds - 3223*lower - 4248*ends - 1188*t
            check(net == 6304*b + 208*ends + 3268*t - 12892, "B", b, t, ends)
            if (b,t) == (1,1):
                # Its one other neighbor is a nonpeak, so remove the short-peak allowance.
                check(net + 1188 == funds - 3223*lower - 4248*ends == -2132 + 208*ends,
                      "single other neighbor", ends)
            else:
                check(net + 1188 - (572 if t == 1 else 0) > remaining,
                      "saving at other counts", b, t, ends)

one_incidence = Fraction(3223, 2)
check(1700 - (2132 - one_incidence) > remaining, "neighbor with g = 5")


def end(*caps):
    return max(0, sum(caps) - 1233)


full = end(1827,1827,1827)
supplies = end(683,1827,1827)
zero = end(0,1827,1827)
both = end(0,683,1827)
extra = full + supplies - 6780
check((full, supplies, zero, both, extra) == (4248,3104,2421,1277,572), "end demands")
check(supplies + zero == full + both == 5525, "distinct or shared end peak")
margins = [4314-1827-extra, 5547-full-extra, 5547-zero-1827-extra,
           6780-supplies-zero-extra, 6780-full-both-extra]
check(min(margins) == 683 > remaining, "direct zero or end peak", margins)
check(318+431 > remaining and 318+2154-end(0,1129,1129) > remaining, "suffix two")
check(budget - remaining + 371 + reserve - 609 == 1625 > budget, "opposite outside Z")
print(f"{tests} local checks passed. No graph search or existence claim.")
