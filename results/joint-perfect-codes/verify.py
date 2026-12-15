"""Independent finite checks of joint correction, detection and equality."""
from itertools import combinations, product
from math import comb


def check(test):
    if not test:
        raise ArithmeticError("classification mismatch")


def cube(q, n):
    words = list(product(range(q), repeat=n))
    table = [[sum(a != b for a, b in zip(x, y)) for y in words] for x in words]
    balls = [[sum(1 << i for i, d in enumerate(row) if d <= r)
              for row in table] for r in range(n+1)]
    V = [sum(comb(n, j)*(q-1)**j for j in range(r+1)) for r in range(n+1)]
    for r, row in enumerate(balls):
        check(all(bin(mask).count("1") == V[r] for mask in row))
    return table, balls, V


def enumerate_codes(q, n):
    table, balls, V = cube(q, n)
    N = q**n
    total = valid = tight = 0
    for c in range(n):
        for s in range(1, n-c+1):
            # All pairs whose small and large balls intersect in either order.
            conflicts = [(1 << i) | (1 << j) for i, j in combinations(range(N), 2)
                         if balls[c][i] & balls[c+s][j] or balls[c][j] & balls[c+s][i]]
            for mask in range(1, 1 << N):
                if not mask & (mask-1):
                    continue
                total += 1
                if any(mask & pair == pair for pair in conflicts):
                    continue
                valid += 1
                C = [i for i in range(N) if mask >> i & 1]
                size = len(C)*V[c]+V[c+s]-V[c]
                check(size <= N)
                expected = q == 2 and len(C) == 2 and table[C[0]][C[1]] == n and 2*c+s+1 == n
                check((size == N) == expected)
                tight += size == N
    return total, valid, tight


def controls():
    # A Hamming code at zero detection width. The classification must exclude it.
    _, balls, V = cube(2, 7)
    C = []
    for w in range(128):
        syndrome = 0
        for j in range(7):
            if w >> j & 1:
                syndrome ^= j+1
        if syndrome == 0:
            C.append(w)
    check(len(C) == 16 and len(C)*V[1] == 128)
    check(all(balls[1][x] & balls[1][y] == 0 for x, y in combinations(C, 2)))
    # Nonconstant words giving a translated repetition code.
    check(all(balls[c][25] ^ balls[6-c][102] == (1 << 128)-1 for c in range(4)))


if __name__ == "__main__":
    for q, n in ((2, 1), (2, 2), (2, 3), (2, 4), (3, 2), (4, 2)):
        print("q, n, candidates, joint codes, perfect", q, n, *enumerate_codes(q, n))
    controls()
    print("width-zero and translation controls passed")
