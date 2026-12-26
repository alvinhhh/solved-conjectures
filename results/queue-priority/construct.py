"""Construct rational instances of Theorem 4. Run with a small integer N >= 7."""

import argparse
from fractions import Fraction as F


def moment_signs(m, b, k):
    """Signs of M_(k-1), M_k for the tied pair, up to positive factors."""
    h = [F(1)] + [F(0)] * k
    for x in (1/m, F(1), 1/(m+b), m/(m+b)):
        for j in range(1, k + 1):
            h[j] += x * h[j-1]
    ratio = (m+b) / (m+1)
    return ratio * h[k-1] - h[k-2], ratio * h[k] - h[k-1]


def find_pair(k):
    lo = F(1, 2)
    while moment_signs(1+lo, lo, k)[1] >= 0:
        lo /= 2
    m, hi = 1+lo, F(1)
    while moment_signs(m, lo, k)[0] <= 0:
        mid = (lo+hi) / 2
        if moment_signs(m, mid, k)[1] < 0:
            lo = mid
        else:
            hi = mid
    return m, lo


def advantage(m, a, b, c, d, r):
    """First-event recursion comparing fixed orders 2,1,3 and 1,2,3."""
    tail = alone1 = alone2 = first1 = first2 = F(0)
    for count in range(r + 1):
        if count:
            tail += c / (c + (count-1)*d)
        rate = count*d
        alone1 = (m*(1+tail) + rate*alone1) / (m+rate)
        alone2 = (1+tail + rate*alone2) / (1+rate)
        first1 = (m*(1+alone2) + b*alone1 + rate*first1) / (m+b+rate)
        first2 = (1+alone1 + a*alone2 + rate*first2) / (1+a+rate)
    return first2 - first1


def construct(size):
    if size < 7:
        raise ValueError("The minimum first failure size is seven.")
    k, r = size-3, size-2
    m, b = find_pair(k)
    d = F(1, 2)
    while True:
        c = d**(r+1)
        if c*d < b and advantage(m, b/m, b, c, d, r) > 0:
            break
        d /= 2
    delta = F(1, 2)
    while b/m + delta >= m or advantage(m, b/m + delta, b, c, d, r) <= 0:
        delta /= 2
    a = b/m + delta
    earlier, target = moment_signs(m, b, k)
    if not (earlier > 0 > target):
        raise AssertionError("Failed check at original line 61")
    if not (m > 1 > c and m*a > b > c*d and d > c):
        raise AssertionError("Failed check at original line 62")
    if not (0 < b < 1 and 0 < a < m):
        raise AssertionError("Failed check at original line 63")
    gain = advantage(m, a, b, c, d, r)
    if not (gain > 0):
        raise AssertionError("Failed check at original line 65")
    return ((m, a), (F(1), b), (c, d)), gain


def display(value):
    try:
        return str(value)
    except ValueError:
        return f"{value.numerator:#x}/{value.denominator:#x}"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int, help="total jobs at the first reversal")
    args = parser.parse_args()
    rates, gap = construct(args.size)
    for i, (service, patience) in enumerate(rates, start=1):
        print(f"Class {i}: service {display(service)}, abandonment {display(patience)}, reward 1")
    print("Counts:", (1, 1, args.size-2))
    print("Exact advantage of order 2,1,3 over order 1,2,3:", display(gap))
