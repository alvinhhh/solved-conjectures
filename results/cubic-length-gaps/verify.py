"""Exact finite tests for adjacent cubic lengths in the semigroup <2, 41>."""
from fractions import Fraction


def check(condition, data):
    if not condition:
        raise ValueError(data)


def powers(x):
    # Enumerate the whole fiber from the second coordinate alone.
    values = set()
    for b in range(x // 41 + 1):
        a, remainder = divmod(x - 41 * b, 2)
        if not remainder:
            values.add(a**3 + b**3)
    return sorted(values)


def scaled_root(u, scale):
    """Floor of scale times the real cube root, by integer bisection."""
    target = u * scale**3
    left, right = 0, 1 << ((target.bit_length() + 2) // 3)
    while right > left + 1:
        mid = (left + right) // 2
        if mid**3 <= target:
            left = mid
        else:
            right = mid
    check(left**3 <= target < (left + 1)**3, target)
    return left


def brackets(y, places):
    """Find a constructed gap in the open interval (y, y + 10^(-places))."""
    e = Fraction(1, 10**places)
    k, scale = 10**(places + 5), 10**(places + 4)
    low, high = 0, k // 2
    while low <= high:
        l = (low + high) // 2
        u = scaled_root((k+41)**3 + l**3, scale)
        v = scaled_root(k**3 + (l+2)**3, scale)
        if u - v <= scale * y:
            high = l - 1
        elif u - v >= scale * (y + e):
            low = l + 1
        else:
            check(y <= Fraction(u-v-1, scale) < Fraction(u-v+1, scale) <= y + e,
                  (k, l, y, e))
            check(k >= 8 and 0 <= 2*l <= k, (k, l))
            return k, l
    raise ValueError((y, places))


def main():
    check(powers(82) == [2**3, 41**3], powers(82))
    check(Fraction(26, 25)**3 < Fraction(9, 8), "cube bound")
    check(38 * Fraction(26, 25)**2 > Fraction(81, 2), "endpoint")
    tested = 0
    for k in range(8, 513):
        for l in range(k // 2 + 1):
            x = 2*k + 41*(l+2)
            vals = powers(x)
            low = k**3 + (l+2)**3
            high = (k+41)**3 + l**3
            check(vals.index(high) == vals.index(low) + 1, (k, l, x))
            check(high-low == 123*k*k - 6*l*l + 5043*k - 12*l + 68913, (k, l))
            tested += 1
    print(f"Full fiber adjacency and cube expansion: {tested} pairs")
    for y in (Fraction(39), Fraction(79, 2)):
        examples = [brackets(y, p) for p in range(1, 13)]
        print(f"Strict intervals above {y} through width 10^-12: {len(examples)} witnesses")


if __name__ == "__main__":
    main()
