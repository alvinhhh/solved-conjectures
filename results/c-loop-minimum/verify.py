"""Exact checks for the affine and Klein constructions and the binary factors."""

from itertools import product
from math import gcd


def require(ok, message):
    if not ok:
        raise ValueError(message)


def affine(i, j):
    if i * j == 0:
        return i + j
    if i == j:
        return 0
    a, b = divmod(i - 1, 3)
    c, d = divmod(j - 1, 3)
    return 1 + 3 * ((-a-c) % 3) + ((-b-d) % 3)


def shifts():
    f = [[0] * 10 for _ in range(10)]
    p = 4
    f[p][p] = 1
    for v, w in [(1, 7), (9, 2), (6, 5), (3, 8)]:
        require(affine(p, v) == w, "invalid line through p")
        f[p][v] = f[w][p] = 1
        f[w][v] = -1
    for i, j in product(range(10), repeat=2):
        k = affine(i, j)
        require(f[i][j] + f[i][k] == f[i][i], "row sum")
        require(f[j][i] + f[k][i] == f[i][i], "column sum")
    return f


def extension(m, step, f):
    # Index (residue, base point) by m * point + residue.
    return [[m * step(i, j) + (a+b+f[i][j]) % m
             for j in range(len(f)) for b in range(m)]
            for i in range(len(f)) for a in range(m)]


def check_loop(t, triple, expected_order, flexible):
    size = len(t)
    all_indices = set(range(size))
    require(t[0] == list(range(size)), "left identity")
    inverse = []
    for x in range(size):
        require(t[x][0] == x, "right identity")
        require(set(t[x]) == all_indices, "row")
        require({t[y][x] for y in all_indices} == all_indices, "column")
        y = t[x].index(0)
        require(t[y][x] == 0, "two-sided inverse")
        inverse.append(y)
    for x, y, z in product(range(size), repeat=3):
        require(t[x][t[y][t[y][z]]] == t[t[t[x][y]][y]][z], "C-identity")
    flex = all(t[t[x][y]][x] == t[x][t[y][x]] for x, y in product(range(size), repeat=2))
    require(flex == flexible, "flexibility")
    x, y, z = triple
    left, right = t[t[x][y]][z], t[x][t[y][z]]
    a = t[inverse[left]][right]
    require(t[left][a] == right, "associator")
    powers, v = [], 0
    for _ in range(expected_order):
        powers.append(v)
        v = t[v][a]
    require(len(set(powers)) == expected_order and v == 0, "order")
    for i, j in product(range(expected_order), repeat=2):
        require(t[powers[i]][powers[j]] == powers[(i+j) % expected_order], "cyclic law")
    print(f"size={size} associator order={expected_order} flexible={flex} triples={size**3}")
    return a


def binary_factors():
    # Enumerate all binary functions on V4 x V4 with zero border, independently
    # of the parameterization in equation (9).
    count = 0
    for word in product(range(2), repeat=9):
        f = [[0] * 4 for _ in range(4)]
        for bit, (i, j) in zip(word, product(range(1, 4), repeat=2)):
            f[i][j] = bit
        if any((f[i][j] ^ f[i][i ^ j]) != f[i][i] or
               (f[j][i] ^ f[i ^ j][i]) != f[i][i]
               for i, j in product(range(4), repeat=2)):
            continue
        count += 1
        for i, j, k in product(range(4), repeat=3):
            require(f[i ^ j][k] == f[i][k] ^ f[j][k], "first variable")
            require(f[k][i ^ j] == f[k][i] ^ f[k][j], "second variable")
            require(f[i][j] ^ f[i ^ j][k] == f[j][k] ^ f[i][j ^ k], "cocycle")
    require(count == 16, "binary factor count")
    print(f"binary factors={count} out of 512")


def main():
    f = shifts()
    for m in (1, 2, 3, 4, 5, 6):
        t = extension(m, affine, f)
        a = check_loop(t, (m, 4*m, 2*m), 2*m, m <= 2)
        require(a == 4*m and t[a][a] == 1 % m, "two-layer generator")
    print("Klein construction from Proposition 5.11")
    block = [[0, 0, 0, 0], [0, 0, 0, 0], [0, -1, 0, 1], [0, 1, 0, 1]]
    for m in (3, 4, 5, 8):
        t = extension(m, lambda x, y: x ^ y, block)
        a = check_loop(t, (3*m, m, 3*m+1), m // gcd(2, m), False)
        require(a == (-2) % m, "Klein associator")
    binary_factors()
    print("All checks passed.")


if __name__ == "__main__":
    main()
