"""Exact Bernstein certificate for the polynomial table in sibling PROOF.md.

Run with Python 3.9 or later: python3 -IB bernstein.py
Only the Python standard library is required.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, lcm, prod
from pathlib import Path

DEGREES = (4, 2, 5, 2)
PARTS = (3, 4, 3, 6)
SCALE = 125_000_000
E, M = Q(2, 5), Q(199, 500)
ZERO = (0, 0, 0, 0)

def require(ok, label):
    if not ok:
        raise RuntimeError(label)

def constant(value):
    return {ZERO: Q(value)} if value else {}

def monomial(axis, power=1):
    exponents = [0] * 4
    exponents[axis] = power
    return {tuple(exponents): Q(1)}

def add(*terms):
    result = {}
    for term in terms:
        for key, value in term.items():
            result[key] = result.get(key, Q(0)) + value
    return {key: value for key, value in result.items() if value}

def scale(poly, scalar):
    return {key: value * scalar for key, value in poly.items() if value * scalar}

def mul(*terms):
    result = constant(1)
    for term in terms:
        new = {}
        for left, a in result.items():
            for right, b in term.items():
                key = tuple(left[i] + right[i] for i in range(4))
                new[key] = new.get(key, Q(0)) + a * b
        result = {key: value for key, value in new.items() if value}
    return result

def deriv(poly, axis):
    result = {}
    for key, value in poly.items():
        if key[axis]:
            reduced = list(key)
            reduced[axis] -= 1
            result[tuple(reduced)] = value * key[axis]
    return result

def divide_by_one_minus_r(poly):
    """Exact synthetic division, with an independently checked zero remainder."""
    groups = {}
    for key, value in poly.items():
        require(key[0] >= 0, 'negative r power in synthetic division')
        groups.setdefault(key[1:], {})[key[0]] = value
    result = {}
    for tail, coefficients in groups.items():
        top = max(coefficients)
        cumulative = Q(0)
        for i in range(top):
            cumulative += coefficients.get(i, 0)
            if cumulative:
                result[(i,) + tail] = cumulative
        require(cumulative + coefficients.get(top, 0) == 0,
                'nonzero synthetic division remainder')
    return result

R, QVAR, Z, X = (monomial(axis) for axis in range(4))
ONE = constant(1)
U = add(ONE, scale(R, -1))
W = add(constant(E), Z)
EX = add(constant(E), X)
ZMX = add(Z, scale(X, -1))
Q_OVER_R = mul(QVAR, monomial(0, -1))


def make_y(rows):
    return {(i, j, k, 0): Q(value, 1_000_000)
            for (i, j), row in rows.items()
            for k, value in enumerate(row) if value}

def initial_ok(y):
    initial = {key: value for key, value in y.items() if key[0] == 0}
    return initial == scale(W, M)

def gap_from_v(y, c):
    """Chain rule on N/w, N=(1-r)(Y-Eq), including rational path speeds."""
    tau = add(scale(Q_OVER_R, 1-c),
              scale(add(ONE, scale(QVAR, -1)), -c))
    numerator = mul(U, add(y, scale(QVAR, -E)))
    nr, nq, nz = (deriv(numerator, axis) for axis in range(3))
    # w^2 dV/dr = w*N_r + tau*w*(N_q/u)
    #                 + (z-x)*((w*N_z-N)/u).
    dv = add(mul(W, nr),
             mul(tau, W, divide_by_one_minus_r(nq)),
             mul(ZMX, divide_by_one_minus_r(add(mul(W, nz), scale(numerator, -1)))))
    integrand = add(scale(mul(EX, Q_OVER_R, W), E*(1-c)),
                    scale(mul(add(X, constant(-c)), W, W), E))
    gap = add(scale(mul(EX, dv), -1), scale(integrand, -1))
    require(all(min(key) >= 0 for key in gap), 'uncancelled chain-rule pole')
    # Separate transcription of displayed (B), checked against chain-rule output.
    yr, yq, yz = (deriv(y, axis) for axis in range(3))
    middle = add(
        mul(W, add(y, scale(mul(U, yr), -1), scale(mul(tau, yq), -1))),
        scale(mul(ZMX, add(mul(W, yz), scale(y, -1))), -1),
        scale(mul(W, add(QVAR, scale(add(ONE, scale(QVAR, -1)), c))), -E),
        scale(mul(QVAR, ZMX), -E))
    displayed_b = add(mul(EX, middle),
                      scale(mul(add(X, constant(-c)), W, W), -E))
    require(gap == displayed_b, 'chain rule disagrees with displayed B')
    integers = {}
    for key, value in gap.items():
        scaled = value * SCALE
        require(scaled.denominator == 1, 'nonintegral scaled coefficient')
        integers[key] = scaled.numerator
    degrees = tuple(max(key[axis] for key in integers) for axis in range(4))
    require(degrees == DEGREES, 'unexpected coordinate degrees')
    return integers

def tensor_apply(data, matrix, axis, old_size):
    lines = {}
    for key, value in data.items():
        tail = key[:axis] + key[axis+1:]
        if tail not in lines:
            lines[tail] = [0] * old_size
        lines[tail][key[axis]] = value
    result = {}
    for tail, line in lines.items():
        for index, row in enumerate(matrix):
            key = tail[:axis] + (index,) + tail[axis:]
            result[key] = sum(a*b for a, b in zip(row, line))
    return result

def blossom_row(d, n, a, j):
    """de Casteljau with d-j copies of a/n and j copies of (a+1)/n.

    Every layer multiplies by n. The final binomial factor gives
    n^d * binom(d,j) times the child Bernstein coefficient.
    """
    level = [[int(i == k) for k in range(d+1)] for i in range(d+1)]
    for numerator in [a] * (d-j) + [a+1] * j:
        level = [[(n-numerator)*left[k] + numerator*right[k]
                  for k in range(d+1)]
                 for left, right in zip(level, level[1:])]
    return [comb(d, j) * value for value in level[0]]

def read_table():
    lines = Path(__file__).with_name("PROOF.md").read_text(encoding="utf-8").splitlines()
    header = ["$i$", "$j$", "$k=0$", "$k=1$", "$k=2$", "$k=3$", "$k=4$"]
    starts = [i for i, line in enumerate(lines)
              if [cell.strip() for cell in line.strip().strip("|").split("|")] == header]
    require(len(starts) == 1, "expected one polynomial table")
    table = {}
    for line in lines[starts[0] + 2:]:
        if not line.startswith("|"):
            break
        cells = [cell.strip() for cell in line.strip().strip("|").split("|")]
        require(len(cells) == 7, "incorrect table width")
        values = tuple(map(int, cells))
        key = values[:2]
        require(key not in table, "duplicate table row")
        table[key] = values[2:]
    expected = {(0, 0)} | {(i, j) for i in range(1, 5) for j in range(3)}
    require(set(table) == expected, "incorrect table indices")
    require(sum(v != 0 for row in table.values() for v in row) == 62,
            "incorrect nonzero coefficient count")
    return table


def transforms():
    conversions, subdivisions = [], []
    common = 1
    for d, n in zip(DEGREES, PARTS):
        denominator = lcm(*(comb(d, k) for k in range(d + 1)))
        common *= denominator
        conversions.append([[denominator * comb(j, k) // comb(d, k)
                             if k <= j else 0 for k in range(d + 1)]
                            for j in range(d + 1)])
        blocks = [[blossom_row(d, n, a, j) for j in range(d + 1)]
                  for a in range(n)]
        require(all(blocks[a - 1][d] == blocks[a][0] for a in range(1, n)),
                "shared endpoint mismatch")
        compact = [row for a, block in enumerate(blocks)
                   for j, row in enumerate(block) if a == 0 or j != 0]
        require(len(compact) == n * d + 1, "incorrect compact axis size")
        subdivisions.append(compact)
    require(common == 480, "incorrect Bernstein denominator")
    return conversions, subdivisions, common


def grid(polynomial, conversions, subdivisions, common):
    data = {key: polynomial.get(key, 0)
            for key in product(*(range(d + 1) for d in DEGREES))}
    for matrices in (conversions, subdivisions):
        for axis, matrix in enumerate(matrices):
            data = tensor_apply(data, matrix, axis, DEGREES[axis] + 1)
    require(len(data) == 24336, "incorrect grid size")
    require(all(value % common == 0 for value in data.values()),
            "nonintegral transformed coefficient")
    data = {key: value // common for key, value in data.items()}
    # Box corners also agree with direct evaluation of the power polynomial.
    for corner in product(*(range(n + 1) for n in PARTS)):
        key = tuple(a * d for a, d in zip(corner, DEGREES))
        value = sum(coefficient * prod(a**k * n**(d-k)
                    for a, n, d, k in zip(corner, PARTS, DEGREES, powers))
                    for powers, coefficient in polynomial.items())
        require(value == data[key], "corner evaluation mismatch")
    return data


def main():
    y = make_y(read_table())
    require(initial_ok(y), "incorrect initial value")
    require(all(i >= 1 for i, j, k, ell in y if j > 0),
            "q terms must be divisible by r")
    require(M + Q(1, 1000) == Q(399, 1000) < E, "incorrect strict margin")
    conversions, subdivisions, common = transforms()
    for c, name, expected in ((0, "score", 149880533760),
                              (1, "coverage", 362003437440)):
        coefficients = grid(gap_from_v(y, c), conversions, subdivisions, common)
        minimum = min(coefficients.values())
        require(minimum == expected, name + " minimum mismatch")
        require(minimum > 0, name + " has a nonpositive coefficient")
        print(f"{name}: {len(coefficients)} positive coefficients; minimum {minimum}")
    print("PASS")


if __name__ == "__main__":
    main()
