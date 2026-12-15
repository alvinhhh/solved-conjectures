"""Small exact checks of the inverse transfer and the power-of-two blocks."""
from fractions import Fraction
from itertools import product


def check(ok):
    if not ok:
        raise ArithmeticError("singleton ratio check failed")


def solve(matrix, right):
    n = len(matrix)
    a = [list(map(Fraction, row)) + [Fraction(b)] for row, b in zip(matrix, right)]
    for i in range(n):
        j = next((j for j in range(i, n) if a[j][i]), None)
        if j is None:
            return None
        a[i], a[j] = a[j], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for j in range(n):
            if i != j and a[j][i]:
                a[j] = [x - a[j][i] * y for x, y in zip(a[j], a[i])]
    return tuple(row[-1] for row in a)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def transfer(matrix, right, y):
    x = (-1,) + y
    w = tuple(map(abs, x))
    base = tuple(int(t < 0) for t in x)
    cap = dot(base, w)
    check(1 <= cap and max(w) <= cap)
    tight = [base]
    for row, b in zip(matrix, right):
        toggle = (b,) + row
        check(dot(toggle, x) == 0)
        tight.append(tuple(a ^ t for a, t in zip(base, toggle)))
    check(solve(tight, [cap] * len(w)) == w)
    return max(map(abs, y))


def small(d):
    rows = list(product([0, 1], repeat=d))
    count = best = 0
    for matrix in product(rows, repeat=d):
        for right in rows:
            x = solve(matrix, right)
            if x is None:
                break
            best = max(best, transfer(matrix, right, x))
            count += 1
    check(best == (1, 1, 2)[d-1])
    print(f"order {d}: {count} invertible systems, maximum {best}")


def block(m):
    # Column 1 is the reference. The data columns have labels 2 through m-1.
    def c(i, j):
        return (i & j).bit_count() % 2

    def unit(t, n):
        return tuple(int(i == t) for i in range(n))

    matrix = []
    for i in range(m):
        matrix.append((0,) + unit(i, m) + tuple(c(i, j) for j in range(2, m)))
    for j in range(1, m-1):
        matrix.append((1,) + tuple(c(i, j) for i in range(m)) + unit(j-1 if j > 1 else -1, m-2))
    matrix.append((0,) + (0,) * m + unit(0, m-2))
    right = unit(2*m-2, 2*m-1)
    z = solve(matrix, right)
    check(z is not None and len(z) == 2*m-1)
    check(z[-1] == (m//4)**(m-3))
    transfer(matrix, right, z)
    print(f"size {2*m}: terminal ratio {z[-1]}")


if __name__ == "__main__":
    for d in range(1, 4):
        small(d)
    for m in (4, 8, 16, 32):
        block(m)
