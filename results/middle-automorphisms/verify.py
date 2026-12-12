"""Check the loop table and the affine identities in the proof. Python 3.10+."""
from hashlib import sha256
from itertools import product

# Each entry is (k, u, b, f) in row-major order.
RULES = (
    (0, 0, 0, 0),  (0, 0, 0, 0),   (0, 0, 0, 0),   (0, 0, 0, 0),
    (0, 0, 11, 0), (20, 1, 10, 0), (0, 3, 8, 0),   (4, 2, 9, 0),
    (0, 0, 20, 0), (10, 3, 23, 0), (3, 4, 16, 0),  (1, 7, 19, 0),
    (0, 0, 31, 0), (14, 2, 29, 1), (11, 7, 24, 1), (29, 5, 26, 1),
)
LABELS = range(256)


def multiply(x, y):
    k, u, b, f = RULES[4 * (x & 3) + (y & 3)]
    parity = f ^ (((x >> 2) & u).bit_count() & 1) ^ (((y >> 2) & b).bit_count() & 1)
    return x ^ y ^ (k << 2) ^ (parity << 7)


def main():
    table = [bytes(multiply(x, y) for y in LABELS) for x in LABELS]
    left = [[None] * 256 for _ in LABELS]
    right = [[None] * 256 for _ in LABELS]
    for x, y in product(LABELS, repeat=2):
        z = table[x][y]
        if left[x][z] is not None or right[y][z] is not None:
            raise ValueError(f"Nonunique division at {(x, y)}")
        left[x][z], right[y][z] = y, x
    for x in LABELS:
        if table[x][0] != x or table[0][x] != x or left[x][0] != right[x][0]:
            raise ValueError(f"Failed unit or two-sided inverse at {x}")
    print("Loop of order 256. Table SHA-256", sha256(b"".join(table)).hexdigest())
    inv = [row[0] for row in left]
    witness = table[1][2], inv[1], inv[2], inv[table[1][2]], table[inv[2]][inv[1]]
    if witness != (3, 81, 14, 247, 119):
        raise ValueError(f"Incorrect witness {witness}")
    failures = sum(inv[table[x][y]] != table[inv[y]][inv[x]] for x, y in product(LABELS, repeat=2))
    if failures != 24576:
        raise ValueError(f"Unexpected failure count {failures}")
    print(f"AAIP fails at (1, 2), 247 != 119. Failing ordered pairs: {failures}")

    def check(a, b, x, y, z):
        def isotope(v, w):
            return table[right[a][v]][left[b][w]]

        def middle(v):
            return table[b][left[right[a][x]][isotope(v, x)]]

        if middle(isotope(y, z)) != isotope(middle(y), middle(z)):
            raise ValueError(f"Identity failed at {(a, b, x, y, z)}")

    count = 0
    for base in product(range(4), repeat=5):
        check(*base)
        count += 1
        # One probe per free input bit. The proof establishes affine dependence.
        for index, bit in product(range(5), range(2, 8)):
            point = list(base)
            point[index] ^= 1 << bit
            check(*point)
            count += 1
    print(f"{count} affine comparisons passed.")


if __name__ == "__main__":
    main()
