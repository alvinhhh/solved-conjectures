"""Check the integer shift formulas by subsets, binomial counts and polynomials."""

from math import comb, gcd


def require(ok, *witness):
    if not ok:
        raise ArithmeticError(witness)


def coefficients(p, q):
    """Return forward and reverse coefficient tuples in increasing shift order."""
    g = gcd(p, q)
    p, q = p // g, q // g
    b = next(j for j in range(1, q + 1) if (p * j - 1) % q == 0)
    a = (p * b - 1) // q
    forward = [1] + [0] * (p + q - 1)
    reverse = forward.copy()
    for j in range(b + 1):
        forward[a + j] -= (-1) ** (b - j) * comb(b, j)
    for r in range(1, q + 1):
        shift = (p * r + q - 1) // q
        for j in range(r):
            reverse[shift + j] += (-1) ** (r - 1 - j) * comb(r - 1, j)
    return tuple(forward), tuple(reverse)


def count_by_size(p, q, n):
    s = m = 0
    for k in range(1, n + 1):
        lo = (p * k + q - 1) // q
        if lo + k - 1 > n:
            break
        s += comb(n - lo, k - 1)
        if q * lo == p * k:
            m += int(n == lo) if k == 1 else comb(n - lo - 1, k - 2)
    return s, m


def enumerate_sets(p, q, n):
    # The low n-1 bits are arbitrary. The highest bit encodes the prescribed maximum.
    s = m = 0
    for mask in range(1 << (n - 1), 1 << n):
        smallest = (mask & -mask).bit_length()
        slack = q * smallest - p * mask.bit_count()
        s += slack >= 0
        m += slack == 0
    return s, m


def product_mod_recurrence(p, q, f, r):
    # Divide f(T)r(T) by the monic polynomial T^p(T-1)^q - 1.
    v = [0] * (len(f) + len(r) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(r):
            v[i+j] += a * b
    for top in range(len(v) - 1, p + q - 1, -1):
        c = v[top]
        k = top - p - q
        v[k] += c
        for j in range(q + 1):
            v[k+p+j] -= c * comb(q, j) * (-1) ** (q-j)
    return v


def main():
    checked = literal = subset_pairs = inverse_pairs = 0
    for p in range(1, 17):
        for q in range(1, 17):
            g = gcd(p, q)
            u, v = p // g, q // g
            f, r = coefficients(p, q)
            require(len(r) == u + v and r[-1] == 1, p, q, r)
            rem = product_mod_recurrence(u, v, f, r)
            require(rem[0] == 1 and not any(rem[1:]), p, q, rem)
            inverse_pairs += 1
            s, m = zip(*(count_by_size(p, q, n)
                         for n in range(max(3*p + 3*q, 28 + u + v - 1) + 1)))
            require(m[1] <= 1 < m[3*p + 3*q], p, q, m)
            literal += 1
            for n in range(1, 13):
                direct = enumerate_sets(p, q, n)
                require(direct == (s[n], m[n]), p, q, n, direct)
                subset_pairs += 1
            for n in range(1, 29):
                require(sum(c * s[n+j] for j, c in enumerate(f)) == m[n], p, q, n, f)
                require(sum(c * m[n+j] for j, c in enumerate(r)) == s[n], p, q, n, r)
                checked += 1

    print(f"Distinct values refuting a constant right side for {literal} parameter pairs")
    print(f"Binomial counts matched exhaustive subsets for {subset_pairs} triples")
    print(f"Both transforms verified for {checked} triples")
    print(f"Products reduced to 1 modulo the recurrence for {inverse_pairs} pairs")


if __name__ == "__main__":
    main()
