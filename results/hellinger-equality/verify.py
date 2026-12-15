"""Exact finite controls for the product-channel equality and stability argument."""

from itertools import combinations, product
from math import prod


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def rows(grid):
    # Rational posterior probabilities from squared, nonnegative integer amplitudes.
    points = list(range(1 << len(grid)))
    return [[prod(pair[x >> i & 1] for i, pair in enumerate(choice))
             for x in points] for choice in product(*grid)]


def gram(tables, positive, edges_only=False):
    masses = [sum(a[x]**2 for x in positive) for a in tables]
    rest = [sum(z*z for z in row) - m for row, m in zip(tables, masses)]
    for i in range(len(tables)):
        if masses[i] * rest[i] == 0:
            continue
        a = tables[i]
        for j in range(i):
            if masses[j] * rest[j] == 0:
                continue
            if edges_only and (i ^ j).bit_count() != 1:
                continue
            b = tables[j]
            aa = sum(a[x]*b[x] for x in positive)
            bb = sum(u*v for u, v in zip(a, b)) - aa
            if aa**2 * rest[i] * rest[j] != bb**2 * masses[i] * masses[j]:
                return False
    return True


def controls(n):
    cube = range(1 << n)
    N = len(cube)
    equal = [((2, 1), (1, 2))]*n
    unequal = [((i+2, 1), (1, i+2)) for i in range(n)]
    skew = [((i+2, 1), (1, i+3)) for i in range(n)]
    singular = [((i+2, 1), (0, 1)) for i in range(n)]
    mixed = [singular[i] if i % 2 == 0 else skew[i] for i in range(n)]
    erasures = [((1, 1), (1, 0), (0, 1))]*n
    grids = [rows(g) for g in (equal, unequal, skew, singular, mixed, erasures)]
    signed = {tuple(x for x in cube if (x >> i & 1) == s)
              for i in range(n) for s in (0, 1)}
    count = winners = roundings = edge_cases = 0
    for positive in combinations(cube, N//2):
        for table in grids:
            actual = gram(table, positive)
            count += 1
            check(actual == (positive in signed), ('Gram', n, positive))
            winners += int(actual)
        coeff = [2*sum(2*(x >> i & 1)-1 for x in positive) for i in range(n)]
        # Arbitrary nonempty choices of the candidate coordinates D.
        for D in range(1, N):
            values = [abs(a) for i, a in enumerate(coeff) if D >> i & 1]
            check((N-max(values))*N <= 14*(N*N-sum(a*a for a in values)),
                  ('round', n, positive, D))
            roundings += 1
        # Test the squared inner-product identity at equal BSC noise.
        # Each posterior is normalized by 5^n, with h_i^2 = 16/25.
        den = 5**n
        table = grids[0]
        u = [2*sum(a[x]**2 for x in positive)-den for a in table]
        for i in range(n):
            for s in cube:
                t = s ^ (1 << i)
                if s >= t:
                    continue
                left = sum(table[s][x]*table[t][x] for x in positive)
                right = 4*(den//5)-left
                v, w = u[s], u[t]
                diff = left**2*(den-v)*(den-w) - right**2*(den+v)*(den+w)
                check(200*diff == -16*den*(v-w)**2*(v+w), ('edge', n,s,t,v,w))
                edge_cases += 1
    if n == 2:
        # Parity passes each one-edge comparison but fails on the diagonals.
        check(gram(grids[0], (0,3), True) and not gram(grids[0], (0,3)),
              'missing diagonal control')
    return count, winners, roundings, edge_cases


def main():
    results = [controls(n) for n in range(1,5)]
    cases, winners, roundings, edges = map(sum, zip(*results))
    print(f'{cases} balanced-function/channel tests, {winners} equalities, all signed coordinates.')
    print(f'{roundings} Fourier rounding checks, {edges} exact edge identities, parity control passed.')


if __name__ == '__main__':
    main()
