"""Check all profiles, type witnesses, and optimality certificates for FIXED.md."""
from itertools import product
from fractions import Fraction
from math import comb


def require(test, data):
    if not test:
        raise AssertionError(data)


def verify(k):
    d = 2*k - 2
    z = k*d
    y, x = z + 1, 2*z - d
    q = 2*k*z
    low, high = 3*z - 2*d, 3*z - d - 1
    n = (k, d, 2*k, 1, 1)
    w = (x, y, z, low, q - low)
    total = k*x + d*y + 2*k*z + q
    require(high - low + 1 == d and q - high > high > x, "order")
    L = (1, d - 1, 1)
    winners = [(0, 0, 2*k), (1, d, 0), (k, 0, 1)]
    def light(row):
        return x*row[0] + y*row[1] + z*row[2]
    require(light(L) == q - 1 and all(light(r) == q for r in winners), "tightness")
    # Exact positive combinations of W-L inequalities certify each block mean.
    # Solve D^T c = e_i by rational elimination, independent of rearrangements in the proof.
    D = [[r[j] - L[j] for j in range(3)] for r in winners]
    for i in range(3):
        a = [[Fraction(D[t][j]) for t in range(3)] + [Fraction(i == j)]
             for j in range(3)]
        for j in range(3):
            pivot = next(t for t in range(j, 3) if a[t][j])
            a[j], a[pivot] = a[pivot], a[j]
            a[j] = [v / a[j][j] for v in a[j]]
            for t in range(3):
                if j != t:
                    a[t] = [a[t][s] - a[t][j]*a[j][s] for s in range(4)]
        coeffs = [row[3] for row in a]
        require(min(coeffs) >= 0 and sum(coeffs) == w[i], ("dual", k, i, coeffs))
    require(all(0 < L[j] < n[j] for j in range(3)), "exchange")
    # The allowed p interval is determined from the baseline outcomes, using
    # the equality constraints on the three groups, quota, and pair total.
    lower, upper, tested, winning, labelled = 0, q, 0, 0, 0
    missing = {(i, j) for i in range(5) for j in range(i)}
    for row in product(*(range(v + 1) for v in n)):
        a, b, c, i, j = row
        h = light(row)
        score = h + i*low + j*(q-low)
        win = (score >= q)
        if (i, j) == (1, 0):
            if win:
                lower = max(lower, q-h)
            else:
                upper = min(upper, q-h-1)
        if (i, j) == (0, 1):
            if win:
                upper = min(upper, h)
            else:
                lower = max(lower, h+1)
        require(all((h + i*p + j*(q-p) >= q) == win for p in range(low, high+1)),
                ("changed result", k, row))
        for u, v in tuple(missing):
            if (row[u] < n[u] and row[v] < n[v] and
                    (score + w[u] >= q) != (score + w[v] >= q)):
                missing.remove((u, v))
        tested += 1
        winning += win
        labelled += comb(k, a)*comb(d, b)*comb(2*k, c)
    require((lower, upper) == (low, high) and not missing, (lower, upper, missing))
    require(labelled == 2**sum(n), "profile coverage")
    print(f"k={k}, n={sum(n)}, types=5, q={q}, (x,y,z)={(x,y,z)}, "
          f"p={lower}..{upper}, optima={d}, sum={total}, "
          f"winning profiles={winning}/{tested}")


def check_extensions():
    # Independent labelled check for k=3. Each operation extends the
    # outcome table in the order with the added voter as most significant bit.
    expected = None
    for p in range(28, 32):
        weights = [20]*3 + [13]*4 + [12]*6 + [p, 72-p]
        quota = 72
        sums = [0]
        for w in weights:
            sums += [s + w for s in sums]
        scores = bytearray(s >= quota for s in sums)
        if expected is None:
            expected = scores
        require(scores == expected, ("labelled outcomes", p))
        # For each dual pair of operations, compare every profile of the
        # original five groups and every membership pattern of added voters.
        table = [(20*i + 13*j + 12*l + p*u + (72-p)*v)
                 for i, j, l, u, v in product(range(4), range(5), range(7), range(2), range(2))]
        outcomes = [s >= 72 for s in table]
        total = sum(weights)
        for t in range(6, 12):
            if t % 2 == 0:
                value = quota
                outcomes += [True]*len(outcomes)
            else:
                value = total - quota + 1
                quota += value
                outcomes = [False]*len(outcomes) + outcomes
            total += value
            table += [s + value for s in table]
            require(all((s >= quota) == ok for s, ok in zip(table, outcomes, strict=True)),
                    ("extension", p, t))
    print(f"k=3, labelled winning subsets={sum(expected)}/{len(expected)}, extensions t=6..11 OK")


def check_duplicate(k):
    d = 2*k - 2
    z = k*d
    x, y, q = 2*z - d, z + 1, 2*k*z
    p = 3*z - 2*d
    lights = {i*x + j*y + h*z for i, j, h in product(range(k+1), range(d+1), range(2*k+1))}
    for i, j in product(range(3), range(2)):
        for t in range(k-1):
            require(all((s + i*p + j*(q-p) >= q) ==
                        (s + i*(p+t) + j*(q-p-t) >= q) for s in lights),
                    ("duplicate", k, i, j, t))
    require(k*x + d*y + 2*k*z + q + p == 2*q + 2*x + d*y + (2*k-2)*z,
            "duplicate total")


if __name__ == "__main__":
    for k in range(3, 13):
        verify(k)
    check_extensions()
    for k in range(4, 13):
        check_duplicate(k)
    print("Duplicate-voter family k=4..12 OK")
    print("PASS")
