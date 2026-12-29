"""Exact local arithmetic for the four-component argument."""
from itertools import product


def check(ok, context):
    if not ok:
        raise ArithmeticError(context)


budget = 4704
orders = list(range(34, 119, 7))
for n in orders:
    e, rem = divmod(10*n+3, 7)
    check(not rem and 12*(718*e-1025*n) <= budget, (n, e))
check(12*(718*e-1025*n) == budget, "maximum")

# Each row records cubic order, low incidences, high inputs, adjusted cost.
exceptions = [
    (1, 1, (2, 2), 1412),
    (3, 2, (4, 3, 4), 1784),
    (5, 2, (6, 5, 4, 5, 6), 2852),
    (6, 0, (6,)*6, 3384),
    (2, 1, (2, 3, 3), 3700),
    (4, 2, (5, 4, 4, 5), 4012),
]
for size, lows, inputs, expected in exceptions:
    initial = 624*size + 1233*len(inputs) - 1842*lows
    charge = sum({5: 401, 6: -1293}.get(x, 431) for x in inputs)
    check(initial - 698*lows + charge == expected, inputs)

profiles = centers = 0
for b, ell, t in product(range(1, 5), range(4), range(4)):
    slots = 4 - b - ell - t
    if slots < 0:
        continue
    profiles += 1
    base = 3081*b + 1233*(ell+t)
    if not t:
        bound = base - 2154*ell - 431*slots
        check(bound == 3512*b - 490*ell - 1724, (b, ell))
        check(bound >= (318 if b == 1 else 4320), (b, ell))
        continue
    cost = base - 4248*ell - 1188*t - 3223*slots
    check(cost == 6304*b + 208*ell + 3268*t - 12892, (b, ell, t))
    if t == 1:
        check(cost + 1188 >= (-2132 if b == 1 else 4172), (b, ell))
        if b >= 2:
            check(base - 4248*ell - 1827*slots >= 4380, (b, ell))
    elif b >= 2:
        check(cost >= 6252, (b, ell, t))
    elif t == 2:
        check(cost == -52 + 208*ell, ell)
    else:
        check(cost == 3216, t)
    if ell:
        continue
    for k in range(t+1):
        m = t-k
        for a, tips in product(range(k+1), range(2*m+1)):
            centers += 1
            raw = base - 2132*m - 1188*(k-a) - 1307*slots + 208*tips
            check(raw == 4388*b + 408*t + 944*k - 5228 + 1188*a + 208*tips,
                  (b, t, k, a, tips))
            if not k:
                check(raw + 876*slots == 3512*b - 468*t - 1724 + 208*tips, raw)
                check(raw + 876*slots >= 384, raw)
            else:
                check(raw >= 512 and (b == 1 or raw >= 4900), raw)
                check(not a or raw >= 1700, raw)
                check(k < 2 or raw >= 1864, raw)
                check(k < 3 or raw >= 3216, raw)

pairs = stars = 0
for h in range(5):
    for f in range(h+1):
        for j in range((3, 2, 0)[min(f, 2)], 3*(4-h)+1):
            pairs += 1
            raw = 2*4314 + (1233-4248)*(4-h) - 1827*h + 1396*f + 1144*j
            check(raw == 1188*h + 1144*(j-3) + 1396*f, (h, f, j))
            check(raw >= (0, 1440, 1736)[min(f, 2)], (h, f, j))
            total = raw + 1784*((f+1)//2)
            check(total > budget or (h <= 3 and f <= 2 and j <= 7), total)
for t in (2, 3):
    for y in range(2*t+1):
        for tips in range((3, 2, 0)[min(y, 2)], 2*t-y+1):
            stars += 1
            raw = 3081 + 1233*t + 4314*t + (1233-4248)*tips - 3223*(2*t-tips)
            check(raw == 3081 - 899*t + 208*tips, (t, y, tips))
            raw += 1842*y - 431*(3-t)
            check(raw >= (1476 if t == 2 else 1008), raw)
            check(y <= 2 or raw > budget, y)
            check(t == 3 or raw+431+2852 > budget, raw)

# A suffix-three Z opposite Y consumes at most 349 of the 698 beyond
# its base, which also bounds the sum remaining at the two Y positions
# whenever that Z takes 349. Count both lows of each Y pair together.
splits = [(x, y) for x, y in product((0, 349), repeat=2)]
for hub1, hub2, first, second in product((0, 1), (0, 1), splits, splits):
    if (hub1 and first[0]+second[0]) or (hub2 and first[1]+second[1]):
        continue
    loss = sum(431 if hub else 683-max(0, x+y-15)
               for hub, x, y in zip((hub1, hub2), first, second))
    affected = sum(sum(split) <= 349 for split in (first, second))
    check(2*loss >= 431*affected, (first, second, hub1, hub2))
check(318+2*698+1784+446+5*431 > budget, "short group")
check(4380+1144-572 > budget, "pair with two higher neighbors")
check(1872 + 3216 + 1188 > budget and 2*(1278 + 1136) > budget, "large peaks")
check(3400 + 2*698 > budget, "single residual edge")
check(2460 + 1476 + 1412 > budget, "six with two-arm star")
print(f"OK: {len(orders)} orders, {len(exceptions)} exceptions, {profiles} degree profiles, "
      f"{centers} centers, {pairs} pair profiles, {stars} star profiles, low-charge splits")
