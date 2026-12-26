"""Cross-check two-type counts from monotone tables, without a slope sweep."""
from itertools import combinations_with_replacement
from math import comb, gcd


def phi(d):
    return sum(gcd(j, d) == 1 for j in range(1, d))


def formula(n):
    return comb(n + 1, 3) + sum((phi(s) // 2) * comb(n - s + 3, 3)
                               for s in range(3, n + 1))


def fixed(a, b):
    return a * b + sum((a + 1 - d) * (b + 1 - p)
                       for d in range(1, a + 1) for p in range(d + 1, b + 1)
                       if gcd(d, p) == 1)


def separable(rows, b):
    # Weight alpha for the first class, 1 for the second. For each
    # winning boundary i and losing boundary j, impose the strict inequality
    # (i-j) alpha > rows[j]-1-rows[i]. Use integer cross-products.
    low_num, low_den, high_num, high_den = 1, 1, 1, 0
    for i, start in enumerate(rows):
        if start > b:
            continue
        for j, stop in enumerate(rows):
            if stop == 0:
                continue
            c = stop - 1 - start
            if i > j and c * low_den > low_num * (i - j):
                low_num, low_den = c, i - j
            if i < j and -c * high_den < high_num * (j - i):
                high_num, high_den = -c, j - i
            if low_num * high_den >= high_num * low_den:
                return False
    return True


def exhaustive(a, b):
    # Each monotone table specifies the least number of second-class
    # voters needed in each row. A value b+1 denotes an all-losing row.
    symmetric = {tuple(min(b + 1, max(0, k - i)) for i in range(a + 1))
                 for k in range(1, a + b + 1)}
    count = 0
    for ascending in combinations_with_replacement(range(b + 2), a + 1):
        rows = ascending[::-1]
        if rows[0] == 0 or rows[-1] == b + 1 or rows in symmetric:
            continue
        count += separable(rows, b)
    return count


if __name__ == "__main__":
    for n in range(1, 15):
        total = 0
        for a in range(1, n):
            b = n - a
            independent = exhaustive(a, b)
            if independent != fixed(a, b):
                raise AssertionError((a, b, independent, fixed(a, b)))
            total += independent
        if total != formula(n):
            raise AssertionError((n, total, formula(n)))
        print(f"n={n:2d}, games={total}")
    print("PASS")
