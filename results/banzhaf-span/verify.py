"""Check the half-quota family by integer enumeration and exact class counts."""
from fractions import Fraction as Q
from math import comb, factorial


def check(condition, context):
    if not condition:
        raise ArithmeticError(context)


def labelled(m):
    """Walk every edge from a losing set, keeping all labels separate."""
    w = [2*m+1]*m + [2*m-1]*m
    n = 2*m
    q = 2*m*m
    counts = [0]*n
    orders = [0]*n
    for mask in range(1 << n):
        x = sum(v for i, v in enumerate(w) if mask >> i & 1)
        if x >= q:
            continue
        for i, v in enumerate(w):
            if not (mask >> i & 1) and x+v >= q:
                counts[i] += 1
                size = mask.bit_count()
                orders[i] += factorial(size) * factorial(n-1-size)
    check(sum(orders) == factorial(n), ("pivots", m))
    check(all(c * factorial(n) == p * sum(counts) for c, p in zip(counts, orders)),
          ("power indices", m))
    return counts


def by_type(m):
    """Fix one label and count predecessors of each composition."""
    high, low = 2*m+1, 2*m-1
    quota = 2*m*m
    c = []
    for weight, nh, nl in [(high, m-1, m), (low, m, m-1)]:
        hs = [comb(nh, a) for a in range(nh+1)]
        ls = [comb(nl, b) for b in range(nl+1)]
        count = 0
        for a, x in enumerate(hs):
            for b, y in enumerate(ls):
                z = high*a + low*b
                if z < quota <= z + weight:
                    count += x*y
        c.append(count)
    return c


def test(m):
    k = (m-1)//2
    dh, dl = by_type(m)
    total = m*(dh+dl)
    if m <= 7:
        check(labelled(m) == [dh]*m + [dl]*m, ("labelled", m))
    check(total == m*comb(2*m, m), ("total", m))
    check(dh-dl == 2*comb(2*k, k)**2, ("excess", m))
    u, v = Q(2*m+1, 4*m*m), Q(2*m-1, 4*m*m)
    err = m*(abs(Q(dh, total)-u) + abs(Q(dl, total)-v))
    lower = Q(2*comb(2*k, k)**2, comb(2*m, m)) - Q(1, 2*m)
    check(err == abs(lower), ("distance", m))
    if k:
        check(m*lower + Q(1,2) > 0 and 16*(m*lower + Q(1,2))**2 > m+1,
              ("growth", m))
    return err / (u * (u/v))


def main():
    sizes = [*range(1, 102, 2), 125, 251, 501, 1001]
    ratios = {m:test(m) for m in sizes}
    subsets = sum(1 << (2*m) for m in sizes if m <= 7)
    print(f"Checked {len(sizes)} class sizes and {subsets} labelled coalitions.")
    for m in [5, 51, 101, 501, 1001]:
        r = ratios[m]
        bound = (r.numerator * 1000000 - 1) // r.denominator
        print(f"m={m:4d}  error/(maximum weight × span) > {bound//1000000}.{bound%1000000:06d}")


if __name__ == "__main__":
    main()
