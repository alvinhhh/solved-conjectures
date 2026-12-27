"""Two eta-quotient identities checked through explicit Sturm bounds.

Use Euler's pentagonal formula for every positive product. Clear the only
negative exponent before comparing the two power series.
"""
from math import gcd, prod


def check(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def primes(n):
    d = 2
    while d * d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        yield n


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def check_form(level, factors, weight, order):
    """Check weight, the two congruences, cusp signs and character."""
    check(sum(factors.values()) == 2 * weight, "weight")
    check(sum(d*r for d, r in factors.items()) == 24 * order, "order at infinity")
    check(all(level % d == 0 for d in factors), "eta argument")
    check(sum((level//d)*r for d, r in factors.items()) % 24 == 0, "second eta condition")
    for c in divisors(level):
        val = sum((level//d)*gcd(c, d)**2*r for d, r in factors.items())
        check(val >= 0, ("cusp", c))
    # d^(-1) has the same square class as d.
    disc = prod(d**abs(r) for d, r in factors.items())
    for p in primes(level):
        while disc % (p*p) == 0:
            disc //= p*p
    check(weight % 2 == 1 and disc == 2, "character")


def bound(level, weight):
    index = level
    for p in primes(level):
        index = index // p * (p+1)
    return weight * index // 12


def euler(size, step):
    terms = [(0, 1)]
    k = 1
    while step*k*(3*k-1)//2 <= size:
        for j in (-k, k):
            power = step*j*(3*j-1)//2
            if power <= size:
                terms.append((power, (-1 if k % 2 else 1)))
        k += 1
    return terms


def multiply(a, step, prime):
    b = [0] * len(a)
    for shift, sign in euler(len(a)-1, step):
        for i in range(shift, len(a)):
            b[i] += sign*a[i-shift]
    return [v % prime for v in b]


def expand(size, factors, prime):
    a = [1] + [0] * size
    for d, r in factors:
        for _ in range(r):
            a = multiply(a, d, prime)
    return a


def first():
    level = 5760
    check_form(level, {12: 8, 24: 1, 48: 1, 96: 4}, 7, 23)
    check_form(level, {12: 4, 48: 3, 24: -1}, 3, 7)
    stop = bound(level, 7)
    # Only exponents 12*i+7 occur after U_5. Before U_5 these
    # correspond to exponents 23+12*(5*i+1).
    last = (stop - 7)//12
    a = expand(5*last+1, [(1, 8), (2, 1), (4, 1), (8, 4)], 5)
    left = multiply(a[1::5], 2, 5)
    right = expand(last, [(1, 4), (4, 3)], 5)
    check(len(left) == len(right), "first length")
    check(left == [2*x % 5 for x in right], "first identity")
    check(left != right, "factor two control")
    print("P(5,4) mod 5", "bound", stop, "indices", len(left))


def second():
    level = 4224
    check_form(level, {8: 1, 16: 1, 88: 8, 176: 8}, 9, 89)
    check_form(level, {264: 1, 528: 1}, 1, 33)
    stop = bound(level, 9)
    # At exponent 8*i+1, U_9 samples coefficient 9*i-10
    # of f_1 f_2 (f_11 f_22)^8. The first two values are zero.
    last = (stop - 1)//8
    a = expand(9*last-10, [(1, 1), (2, 1), (11, 8), (22, 8)], 3)
    left = [0, 0] + a[8::9]
    right = [0] * 4 + expand(last-4, [(33, 1), (66, 1)], 3)
    check(len(left) == len(right) == last+1, "second length")
    check(left == [2*x % 3 for x in right], "second identity")
    check(left != right, "factor two control")
    print("B(11,3) mod 3", "bound", stop, "indices", len(left))


if __name__ == "__main__":
    first()
    second()
