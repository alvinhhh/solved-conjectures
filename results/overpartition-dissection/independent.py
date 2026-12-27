"""Exact 3-sections for two restricted-overpartition families over F_3.

Run with python3 -IB independent.py or python3 -IBO independent.py.
The finite polynomial calculation has no series cutoff. Only the separate
coefficient checks use SAMPLE. All exponents are ordinary integer tuples.
"""

from functools import lru_cache
from math import comb
from operator import add


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def collect(poly, exponent, coefficient):
    """Add one term, keeping only nonzero coefficients in F_3."""
    value = (poly.get(exponent, 0) + coefficient) % 3
    if value:
        poly[exponent] = value
    else:
        poly.pop(exponent, None)


def equal_polynomials(left, right, label):
    """Report a reproducible coefficient witness if an equality fails."""
    if left != right:
        for e in sorted(left.keys() | right.keys()):
            a, b = left.get(e, 0), right.get(e, 0)
            require(a == b, f"{label} at {e} gave {a} versus {b}")
        raise ArithmeticError(f"{label} contains an explicit zero")


def weight(a):
    return sum(2**i * n for i, n in enumerate(a))


def x_power(i, n):
    """Exponent vector of X_i^n in E_0,...,E_6."""
    return (0,) * i + (-n, 2 * n) + (0,) * (5 - i)


def plus(a, b):
    require(len(a) == len(b), "incompatible exponent vectors")
    return tuple(map(add, a, b))


def cube_root(a):
    """Expand the cube root of E^a using X_i = X_i^9 (1 + Z_i/Z_{i+1})^3."""
    require(len(a) == 7 and weight(a) % 3 == 0, "invalid section input")
    # Weighted prefixes determine all six exponents b_i simultaneously.
    b = [(-1)**(i + 1) * weight(a[:i + 1]) % 3 for i in range(6)]
    x = tuple(2 * left - right for left, right in zip([0] + b, b + [0]))
    base = tuple(n + 8 * m for n, m in zip(a, x))
    require(all(n % 3 == 0 for n in base), "nonintegral cube root")
    result = {tuple(n // 3 for n in base): 1}
    for i, multiplicity in enumerate(b):
        for _ in range(multiplicity):
            expanded = result.copy()
            for e, c in result.items():
                shifted = e[:i] + (e[i] + 8, e[i + 1] - 8) + e[i + 2:]
                collect(expanded, shifted, c)
            result = expanded
    return result


def section(poly, digit):
    result = {}
    for a, c in poly.items():
        for e, d in cube_root(a).items():
            if weight(e) % 3 == digit:
                collect(result, e, c * d)
    return result


def progression(ell, digits):
    """Apply the definition of U_D to one complete period of input indices."""
    selected = []
    for n in range(3**len(digits)):
        power = 3 * (ell - 1) + 24 * n
        for digit in digits:
            if power % 9 != 3 * digit:
                break
            power //= 3
        else:
            selected.append((n, power))
    require(len(selected) == 1, "section failed to select exactly one residue")
    return selected[0]


@lru_cache(maxsize=None)
def one_minus(n):
    """Nonzero terms of (1 - x)^n over F_3."""
    terms = []
    for j in range(n + 1):
        c = (-1)**j * comb(n, j) % 3
        if c:
            terms.append((j, c))
    return tuple(terms)


def reduce_square(poly, i):
    """Write u_i^(2d+r) as u_i^r u_{i+1}^d (1-u_{i+1})^d."""
    result = {}
    for e, c in poly.items():
        d, r = divmod(e[i], 2)
        for j, value in one_minus(d):
            key = e[:i] + (r, e[i + 1] + d + j) + e[i + 2:]
            collect(result, key, c * value)
    return result


def substitute(poly):
    """Consume the Z variables from left to right, one quadratic at a time."""
    # Initially the coordinates are Z_0,...,Z_6. At step i > 0 they are
    # u_0,...,u_i,Z_{i+1},...,Z_6, with earlier u exponents at most one.
    for i in range(6):
        expanded = {}
        for e, c in poly.items():
            # Z_{i+1} = u_i^4 (1-u_i^2). Z_0 = u_0^2 (1-u_0^2)^2.
            a, b = 4 * e[i + 1], e[i + 1]
            if i == 0:
                a += 2 * e[0]
                b += 2 * e[0]
            else:
                a += e[i]
            for j, value in one_minus(b):
                key = e[:i] + (a + 2 * j, 0) + e[i + 2:]
                collect(expanded, key, c * value)
        poly = reduce_square(expanded, i) if i < 5 else expanded
    # The consumed Z_6 coordinate is zero. The exponent of u_5 is unrestricted.
    return {e[:6]: c for e, c in poly.items()}


def multiply(left, right):
    """Ordinary polynomial multiplication, without any quadratic relations."""
    raw = {}
    for a, c in left.items():
        for b, d in right.items():
            collect(raw, plus(a, b), c * d)
    return raw


def check_quadratic():
    """Factor w^2(1-w^2)^2 - v^2(1-v) in the free ring F_3[v,w]."""
    # Here v = u_i^2 and w = u_{i+1}. Compare the two expressions for Z_{i+1}.
    z = {(1, 0): 1, (0, 2): 1}  # v + w^2
    factors = multiply({**z, (0, 0): -1}, {**z, (0, 1): -1})
    factors = multiply(factors, {**z, (0, 1): 1})
    one_minus_w2 = {(0, 0): 1, (0, 2): -1}
    difference = multiply({(0, 2): 1}, multiply(one_minus_w2, one_minus_w2))
    collect(difference, (2, 0), -1)
    collect(difference, (3, 0), 1)
    equal_polynomials(factors, difference, "quadratic factorization")


def reduced_product(left, right):
    """Multiply, then apply five univariate reductions."""
    raw = multiply(left, right)
    for i in range(5):
        raw = reduce_square(raw, i)
    return raw


def clear_denominators(poly, v):
    """Extract E^m, where m is the coordinatewise minimum of the support."""
    m = tuple(map(min, zip(*poly)))

    def powers(a):
        delta = tuple(x - y for x, y in zip(a, m))
        require(all(n >= 0 and n % 8 == 0 for n in delta), "invalid Z exponent")
        return tuple(n // 8 for n in delta)

    return m, {powers(a): c for a, c in poly.items()}, powers(v)


def u(i, n):
    return (0,) * i + (n,) + (0,) * (5 - i)


def check_generators():
    """Check the formulas on each generator before composing sections."""
    for i in range(6):
        a = (0,) * i + (5, -2) + (0,) * (5 - i)
        equal_polynomials(cube_root(x_power(i, 1)), {a: 1, x_power(i, 3): 1},
                          f"cube root of X_{i}")
        z = (0,) * i + (1,) + (0,) * (6 - i)
        fourth = {u(i, 1): 1, u(i, 3): 2}
        equal_polynomials(substitute({z: 1}), reduced_product(fourth, fourth),
                          f"two formulas for Z_{i}")


def check_target(poly, m, p, h):
    """Verify the fourth power both directly and with the factor in (5)."""
    target = plus(x_power(1, 1), x_power(0, 3))
    low = [(weight(a), c) for a, c in poly.items() if weight(a) <= 15]
    require(weight(target) == 15 and low == [(15, 1)], "wrong leading term")

    cube = {tuple(3 * n for n in a): c for a, c in p.items()}
    p4 = reduced_product(p, cube)
    # (X_1 X_0^3 / E^m)^4 uses Z_i for pairs and E_i^4 for odd remainders.
    delta = tuple(x - y for x, y in zip(target, m))
    require(delta == (2, 11, 10, 8, 8, 11, 2), "invalid target exponents")
    direct = substitute({tuple(n // 2 for n in delta): 1})
    for i, n in enumerate(delta):
        if n % 2:
            direct = reduced_product(direct, {u(i, 1): 1, u(i, 3): 2})
    equal_polynomials(p4, direct, "direct fourth power")

    h4 = substitute({tuple(4 * n for n in h): 1})

    def scaled(i, sign):
        return reduced_product(p4, {u(5, 9): 1, plus(u(5, 9), u(i, 3)): sign})

    equal_polynomials(scaled(1, -1), h4, "identity (5)")
    require((len(p4), len(h4)) == (1419, 712), "unexpected fourth-power sizes")
    require(scaled(1, 1) != h4, "missed reversed sign in (5)")
    require(scaled(2, -1) != h4, "missed wrong subscript in (5)")
    print(f"Direct fourth power={len(p4)} terms  identity (5)={len(h4)} terms  "
          f"leading term=t^{low[0][0]}")


def verify(k):
    ell = 2**k
    digits = (0, 0, 2 if k == 4 else 0)
    residue = progression(ell, digits)
    require(residue == ((24, 23) if k == 4 else (13, 15)), "wrong progression")
    stages = [{plus(x_power(k, 1), x_power(0, -1)): 1}]
    for digit in digits:
        stages.append(section(stages[-1], digit))
    sizes = tuple(map(len, stages[1:]))
    require(sizes == (2, 37, 97 if k == 4 else 177), "wrong section sizes")
    v = (-5, 10, 0, 0, 21, -2, 0) if k == 4 else plus(x_power(0, 5), x_power(5, 3))
    m, powers, h = clear_denominators(stages[-1], v)
    p = substitute(powers)
    if k == 4:
        require(h == (0, 2, 1, 1, 4, 0, 0), "wrong H for ell=16")
        equal_polynomials(p, {}, "vanishing for ell=16")
    else:
        require(h == (0, 2, 1, 1, 1, 1, 1) and len(p) == 347, "wrong P or H")
    print(f"ell={ell}  n=27j+{residue[0]}  t-power=24j+{residue[1]}  "
          f"sections={sizes}  reduced P={len(p)}")
    if k == 5:
        check_target(stages[-1], m, p, h)
    return stages, digits


# Separate small-series checks. The exact calculation above uses none of these.
SAMPLE = 27


def overpartitions(ell, limit):
    """Integer counts from allowed ordinary and overlined copies of each part."""
    counts = [1] + [0] * limit
    for part in range(1, limit + 1):
        if part % ell == 0:
            continue
        if part % 3:
            for n in range(limit, part - 1, -1):
                counts[n] += counts[n - part]
        for n in range(part, limit + 1):
            counts[n] += counts[n - part]
    return counts


def euler(factors):
    """Coefficients of products of f_r^a, allowing negative a."""
    values = [1] + [0] * (SAMPLE - 1)
    for r, a in factors:
        for d in range(r, SAMPLE, r):
            for _ in range(abs(a)):
                if a > 0:
                    for n in range(SAMPLE - 1, d - 1, -1):
                        values[n] -= values[n - d]
                else:
                    for n in range(d, SAMPLE):
                        values[n] += values[n - d]
    return [x % 3 for x in values]


def expand(poly, origin):
    """Coefficients of t^(origin+24j) obtained directly from the Euler factors."""
    result = [0] * SAMPLE
    for a, c in poly.items():
        shift, remainder = divmod(weight(a) - origin, 24)
        require(shift >= 0 and remainder == 0, "unexpected exponent in section")
        if shift < SAMPLE:
            values = euler((2**i, n) for i, n in enumerate(a))
            for j in range(SAMPLE - shift):
                result[j + shift] += c * values[j]
    return [x % 3 for x in result]


def triangular(step, limit):
    n = 0
    while step * n * (n + 1) // 2 <= limit:
        yield step * n * (n + 1) // 2
        n += 1


def psi(*steps):
    """Multiply triangular-number series without using Euler products."""
    values = [1] + [0] * (SAMPLE - 1)
    for step in steps:
        expanded = [0] * SAMPLE
        for d in triangular(step, SAMPLE - 1):
            for n in range(SAMPLE - d):
                expanded[n + d] += values[n]
        values = expanded
    return [x % 3 for x in values]


def check_inputs():
    def shifted(a, b, sign):
        return [(x + sign * y) % 3 for x, y in zip(a, [0] + b[:-1])]

    def power(step, n):
        return psi(*([step] * n))

    require(psi(1) == shifted(euler([(1, 15), (2, -6)]), psi(9), 1), "dissection (1)")
    # In (4) take x=t^8 and cancel the lowest powers of t.
    require(power(1, 8) == shifted(power(2, 4), power(2, 8), -1), "quadratic in (4)")
    require(euler([(3, 4)]) == shifted(power(1, 4), power(1, 12), -1), "E_i^4 in (4)")
    require(euler([(6, 8)]) == shifted(power(1, 16), power(1, 24), -1), "Z_{i+1} in (4)")
    require(psi(2, 3) == euler([(12, 1), (18, 1), (2, -1), (3, -1),
                               (4, -1), (6, -1)]), "target Euler quotient")


def check_counts(ell, stages, digits):
    limit = 27 * (SAMPLE - 1) + progression(ell, digits)[0]
    counts = overpartitions(ell, limit)
    # Check G_ell(q) psi(q) = psi(q^ell) over the entire computed range.
    support = set(triangular(ell, limit))
    offsets = list(triangular(1, limit))
    for n in range(limit + 1):
        total = sum(counts[n - d] for d in offsets if d <= n)
        require(total % 3 == int(n in support), f"normalization ell={ell} n={n}")

    def compare(poly, selected):
        start, origin = progression(ell, selected)
        step = 3**len(selected)
        sample = [counts[start + step * j] % 3 for j in range(SAMPLE)]
        require(expand(poly, origin) == sample, f"series ell={ell} digits={selected}")
        return sample

    for i, poly in enumerate(stages):
        sample = compare(poly, digits[:i])
    if ell == 16:
        require(not any(sample), "27j+24 failed")
        wrong = compare(section(stages[2], 1), (0, 0, 1))
        require(progression(16, (0, 0, 1)) == (6, 7), "wrong control progression")
        require(wrong[0] == 2 and counts[6] == 32, "missed wrong final digit")
    else:
        require(sample == psi(2, 3), "27j+13 failed")
        require(not any(counts[n] % 3 for n in range(40, limit + 1, 81)), "81j+40 failed")
    print(f"ell={ell}  integer counts through {limit}  {SAMPLE} coefficients per stage")


def main():
    check_quadratic()
    check_generators()
    first = verify(4)
    second = verify(5)
    check_inputs()
    check_counts(16, *first)
    check_counts(32, *second)
    print("PASS  Exact algebra and series samples. Rejected sign, subscript and section errors.")


if __name__ == "__main__":
    main()
