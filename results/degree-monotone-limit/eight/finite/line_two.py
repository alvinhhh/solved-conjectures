"""Necessary integer counts for 7e - 10n = 2 through order 130. No graph search."""
from itertools import product

LIMIT = 12 * ((5 * 130 + 1436) // 7)


def exceptions():
    # Type, cost, cubic vertices, high and low incidences, six- and five-inputs.
    yield 'P5', 2852, 5, 5, 2, 2, 2
    yield 'C6', 3384, 6, 6, 0, 6, 0
    for a, t in product(range(3), repeat=2):
        if a + t <= 2:
            yield 'I'*a + 'T'*t, 1412*a + 1784*t, a+3*t, 2*a+3*t, a+2*t, 0, 0


def groups(name, E):
    """Stars, triangle groups and terminals, including all pair counts M."""
    for six, K, U, S in product(range(2), range(2), range(2), range(4)):
        if U and 'I' not in name:
            continue
        cost = E + 2460*six + 2688*K + 852*U + 384*S
        if cost + 624*(S+U) > LIMIT:
            continue
        for ys in range(2):
            for L in range(max(0, 3*(S+U)-ys), 6*S+4*U-ys+1):
                for W in range(2*name.count('I') + (name == 'P5') + 1):
                    subtotal = cost + 208*L + 1842*ys + 184*W
                    if subtotal > LIMIT:
                        continue
                    for M in range(26):
                        V = 2*M + 2*K + 4*S + 3*U + W
                        if (six and V != 6) or (not six and (not V or V % 5)):
                            continue
                        five = 0 if six else V//5
                        yield six, five, K, U, S, L, ys, W, M, subtotal


def pair_counts(name, M, L, K, subtotal):
    """Pair positions and direct low positions at all group peaks."""
    t = name.count('T')
    for h in range(min(4*M, 3)+1):
        for f in range(min(h, 2, 2*t+(name == 'P5'))+1):
            j0 = max(0, 3*M-(0, 1, 3)[f])
            for j in range(j0, min(3*M+3, 12*M-3*h)+1):
                for q in range(min(t, j)+1):
                    cost = subtotal + 1188*h + 1144*(j-3*M) + 1396*f + 252*q
                    if cost < subtotal:
                        raise ValueError('negative pair cost', h, f, M, j)
                    for yp in range(h-f+1):
                        for dp in range(min(12*M-3*h-j, (LIMIT-cost)//1218)+1):
                            left = LIMIT - cost - 1218*dp
                            for ds in range(min(3*L+10*K, left//520)+1):
                                yield h, f, j, q, yp, dp, ds, cost+1218*dp+520*ds


def patterns():
    for exc in exceptions():
        name, E = exc[:2]
        for group in groups(name, E):
            six, five, K, U, S, L, ys, W, M, subtotal = group
            for pair in pair_counts(name, M, L, K, subtotal):
                yield exc, group, pair


def solve():
    for exc, group, pair in patterns():
        name, E, N, H, I, c6, c5 = exc
        six, five, K, U, S, L, ys, W, M, subtotal = group
        h, f, j, q, yp, dp, ds, base = pair
        p5 = int(name == 'P5')
        P = 12*M - 2*h + 10*K + 6*S + 5*U + 2*L + W
        G = 6*M - h + 6*K + 4*S + 3*U + L
        for ya in range((LIMIT-base)//431+1):
            Y = ya + yp + ys + j - q
            if Y % 2:
                continue
            for X in range(dp+ds+p5*W, dp+ds+h+2*p5+1):
                if (I+X) % 2:
                    continue
                for B in range((LIMIT-base-431*ya)//1724+1):
                    delta = c6 - B
                    Z0 = 4*delta + P - H - X - Y
                    num = -5*Z0-2*Y+N-3*(I+X)+8*(delta+G)+15*five+22*six-4
                    J, rem = divmod(num, 7)
                    Z = Z0 + 3*J
                    if rem or J < 0 or J % 2 or Z < 0:
                        continue
                    R = max(0, J-c5//2, -delta)
                    n2 = 2*R + Z + (Y+I+X)//2
                    n3 = 4*R + Z + Y + N
                    n4 = R + delta + J + G
                    n = n2 + n3 + n4 + five + six
                    if n > 130:
                        continue
                    if n % 7 != 4 or -6*n2+n3+8*n4+15*five+22*six != 4:
                        raise ValueError('degree check', exc, group, pair)
                    fixed = (six, five, K, U, h, f, q, ys, yp, dp, B, J, R)
                    if fixed != (0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2):
                        raise ValueError('additional case', fixed, exc, group, pair)
                    used = base + 431*ya + 1724*B
                    yield n, name, M, S, L, j, ya, ds, X, W, Y, Z, used


if __name__ == '__main__':
    count = sum(1 for _ in patterns())
    results = sorted(solve())
    expected = [
        (123, 'I', 2, 1, 4, 6, 0, 1, 1, 2, 6, 37, 3516),
        (130, '', 1, 2, 8, 3, 1, 0, 0, 0, 4, 42, 2863),
        (130, '', 1, 2, 8, 4, 0, 0, 0, 0, 4, 42, 3576),
    ]
    if LIMIT != 3576 or count != 1111 or results != expected:
        raise ValueError(LIMIT, count, results)
    print(count, 'partial tuples,', len(results), 'survivors')
    for row in results:
        print(row)
