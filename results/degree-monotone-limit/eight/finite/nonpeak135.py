"""Exact checks of the local arithmetic in NONPEAK.md. No graph generation."""

from itertools import combinations_with_replacement, product

CAP = 12 * 135
H = 3 * 1827 - 1233
SUPPLY = 2 * 1827 + 683 - 1233
SHORT = 2 * (1827 - 1233)


def check(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def budget(b, t, ends):
    return 3081 * b + 1233 * (t + ends)


def deficit(ends):
    return (2 - ends) * 3223 + ends * H - budget(1, 1, ends)


check([deficit(i) for i in range(3)] == [2132, 1924, 1716], "arm deficits")
check((H, SUPPLY, SHORT) == (4248, 3104, 1188), "peak caps")
for b in range(1, 5):
    for ends in range(5 - b):
        if ends == 1:  # A path to the sole end would need another end.
            continue
        pay = (4 - b - ends) * 431 + ends * (3 * 1129 - 1233)
        margin = budget(b, 0, ends) - pay + (2 * 1129 if ends else 0)
        check(margin >= (2576 if ends else 1788) > CAP, "short suffix", b, ends)

stars = {}
for t in range(1, 4):
    for b in range(1, 5 - t):
        for m in range(t + 1):
            low = (4 - b - t) * 1307
            margin = budget(b, t, 0) - low - m * deficit(0) - (t - m) * SHORT
            check(margin == 4388 * b + 1352 * t - 944 * m - 5228, b, t, m)
            if b >= 2:
                check(margin >= 3548 > CAP, b, t, m)
            elif m <= t - 2:
                check(margin >= 1864 > CAP, b, t, m)
            elif m == t - 1:
                check(margin + SHORT >= 1700 > CAP, b, t, m)
            else:
                for arms in combinations_with_replacement(range(3), t):
                    bill = budget(1, t, 0) - sum(deficit(i) for i in arms)
                    check(bill == 3081 - 899 * t + 208 * sum(arms), arms)
                    check(bill + 3223 - 1381 > CAP, "direct three", arms)
                    if t == 1:
                        check(bill > CAP, "one arm", arms)
                    elif sum(i > 0 for i in arms) < 2:
                        continue  # Fewer than two supplying arms.
                    elif t == 2:
                        check(bill >= 1699 > CAP, "two arms", arms)
                    elif sum(arms) >= 3 and bill <= CAP:
                        stars[arms] = bill
        for ends in range(5 - t - b):
            pay = 3223 * (4 - b - t - ends) + H * ends + SHORT * t
            margin = budget(b, t, ends) - pay
            check(margin == 6304 * b + 208 * ends + 3268 * t - 12892, b, t, ends)
            if b >= 2 or t >= 3:
                check(margin >= 2984 and margin - 572 > CAP, b, t, ends)
            elif t == 2:
                check(margin + 2 * SHORT >= 2324 > CAP, "two nonpeaks", ends)
                check(2 * (margin + SHORT) >= 2272 > CAP, "mixed", ends)
                if not ends:
                    check(margin + 3223 == 3171 > CAP, "triangle")
check(stars == {(0, 1, 2): 1008, (1, 1, 1): 1008, (0, 2, 2): 1216,
                (1, 1, 2): 1216, (1, 2, 2): 1424}, stars)
check(budget(1, 3, 0) - 3 * deficit(2) == 12 * 136, "six ends")
check(min(stars.values()) + 698 > CAP, "star arm loss")

# A side is described by number of end peaks, direct four, suppliers.
sides = {}
for ends, direct in product(range(3), range(2)):
    if ends + direct > 2:
        continue
    for suppliers in range(ends + 1):
        if not (direct or suppliers):
            continue
        pay = (2 - ends - direct) * 1827 + (ends - suppliers) * H + suppliers * SUPPLY
        sides[ends, direct, suppliers] = budget(1, 1, ends) - pay
pairs = {}
for a, b in combinations_with_replacement(sides, 2):
    if a[1:] == b[1:] == (0, 1):
        continue  # Two unique suppliers without a direct four violate avoidance.
    bill = sides[a] + sides[b]
    if bill <= CAP:
        pairs[a, b] = bill
check(pairs == {((1, 0, 1), (2, 0, 2)): 1188, ((1, 1, 0), (2, 0, 1)): 727,
                ((2, 0, 1), (2, 0, 2)): 0, ((2, 0, 2), (2, 0, 2)): 1144}, pairs)
check(1188 + 1827 - 1381 == 1634 > CAP, "one end")
check(3 * (2466 - 2 * 1129) + 1129 == 1753 > CAP, "peak triangle")
cubic = 1857 + 2 * 15 - 1827
for q in range(1, CAP // 727 + 1):
    for c in range((q + 1) // 2, q + 1):
        bill = 727 * q + cubic * c + 431 * (3 * c - q)
        check(bill == 296 * q + 1353 * c >= 1649 > CAP, "direct four", q, c)
print("Local inequalities pass. Star bills", sorted(set(stars.values())))
print("Pair bills before cubic costs", sorted(pairs.values()))
