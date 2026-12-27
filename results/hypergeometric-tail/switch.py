"""Exact finite checks for the optimizer refinement. No comparison certificate needed to run."""
from math import comb, prod


def falling(x, r):
    return prod(x - j for j in range(r))


def band(n, k):
    """Return (upper size, lower size) or None for a single-entry row."""
    if 3*k < n < 4*k:
        return 1, 3
    if 5*k < 2*n and n < 3*k:
        return 3, 5
    if 2*k < n and 2*n < 5*k:
        return 5, 2
    return None


def entries(n, k, pair):
    """Common-denominator numerators for U and L, followed by the denominator."""
    y = n - k
    f = falling
    if pair == (1, 3):
        return k*f(n-1, 2), f(y, 3), f(n, 3)
    if pair == (3, 5):
        return ((f(k, 3) + 3*f(k, 2)*y)*f(n-3, 2),
                f(y, 5) + 5*k*f(y, 4), f(n, 5))
    if pair == (5, 2):
        return (f(k, 5) + 5*f(k, 4)*y + 10*f(k, 3)*f(y, 2),
                f(y, 2)*f(n-2, 3), f(n, 5))
    raise ValueError(pair)


def predicted(n, sample):
    k = min(sample, n-sample)
    pair = band(n, k)
    if pair:
        a, b = pair
        u, l, _ = entries(n, k, pair)
        sizes = {i for i, v in ((a, u), (n-b, l)) if v == min(u, l)}
    elif 2*k == n:
        sizes = set(range(1, n, 2))
    elif 5*k == 2*n:
        sizes = {3, 8} if n == 10 else {3}
    elif 4*k <= n or 3*k == n:
        sizes = {1}
    else:
        raise ValueError((n, k))
    return sizes if sample == k else {n-i for i in sizes}


def count(n, k, i):
    return sum(comb(i, j)*comb(n-i, k-j)
               for j in range((i*k+n-1)//n, min(i, k)+1))


def check_small():
    cases = steps = 0
    ties, same = [], []
    for n in range(2, 60):
        for k in range(1, n):
            counts = {i: count(n, k, i) for i in range(1, n)}
            best = min(counts.values())
            actual = {i for i, v in counts.items() if v == best}
            expected = predicted(n, k)
            if actual != expected:
                raise ArithmeticError((n, k, actual, expected))
            cases += 1
            if 2*k < n and len(actual) > 1:
                ties.append((n, k, sorted(actual), best))
            pair = band(n, k)
            if not pair:
                continue
            a, b = pair
            u, l, d = entries(n, k, pair)
            if (counts[a]*d, counts[n-b]*d) != (u*comb(n, k), l*comb(n, k)):
                raise ArithmeticError(("entries", n, k))
            if a == n-b:
                same.append((n, k, a))
            if band(n-1, k) == pair:
                v, m, e = entries(n-1, k, pair)
                if not (u*e < v*d and l*e > m*d):
                    raise ArithmeticError(("monotonicity", n, k))
                steps += 1
    print(cases, "full optimizer sets checked;", steps, "within-band steps")
    print("Distinct ties for 2k < n < 60 (n, k, sizes, count):", ties)
    print("Coincident labels (n, k, size):", same)


def gap(pair, k, first):
    lo, hi = {
        (1, 3): (3*k+1, 4*k-1),
        (3, 5): (5*k//2+1, 3*k-1),
        (5, 2): (2*k+1, (5*k-1)//2),
    }[pair]
    n = lo if first else hi
    if band(n, k) != pair:
        raise ArithmeticError(("endpoint", n, k, pair))
    u, l, _ = entries(n, k, pair)
    return u-l


def check_endpoints():
    # pair, first n or last n, initial k, stride, sign of U-L
    rays = (
        ((1, 3), True, 3, 1, 1), ((1, 3), False, 3, 1, -1),
        ((3, 5), True, 24, 2, 1), ((3, 5), True, 7, 2, 1),
        ((3, 5), False, 4, 1, -1), ((5, 2), True, 4, 1, 1),
        ((5, 2), False, 12, 2, -1), ((5, 2), False, 5, 2, -1),
    )
    total = 0
    for pair, first, start, step, sign in rays:
        degree = max(pair)
        row = [sign*gap(pair, start+step*t, first) for t in range(degree+1)]
        while row:
            if row[0] <= 0:
                raise ArithmeticError((pair, first, start, step, row))
            total += 1
            row = [b-a for a, b in zip(row, row[1:])]
    for k in (5, *range(4, 24, 2)):
        if gap((3, 5), k, True) >= 0:
            raise ArithmeticError(("middle", k))
    for k in range(4, 12, 2):
        if gap((5, 2), k, False) <= 0:
            raise ArithmeticError(("last", k))
    print(total, "strict signed Newton coefficients and 15 exceptional endpoint signs")


if __name__ == "__main__":
    check_small()
    check_endpoints()
