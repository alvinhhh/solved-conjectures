"""Integer checks for the two quotient digits and the two mod-div formulas."""

from itertools import product


def require(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def transfer():
    tested = accepted = 0
    for x in range(1, 29):
        for m in range((x - 1) // 4 + 1):
            k = 4 * m + 1
            for d in range(1, 5):
                for b in range((x - m) * d, (x + m) * d + 1):
                    for s in range(b):
                        tested += 1
                        # Both inputs and the conclusion depend only on u mod b.
                        u = s + b * (d + 3)
                        t = x * u // b % x
                        if k * x * u // b % x != k * t:
                            continue
                        accepted += 1
                        y = x + 2 * m
                        data = (x, m, d, b, s)
                        require(t * b <= x * s and k * x * s < (k * t + 1) * b, *data)
                        require((y * u) % (y * b) // (x * d) == t, *data)
    return tested, accepted


def examples():
    # These nonpositive q_j give nonnegative sequences for every starting vector.
    for d in range(1, 4):
        for q in product((0, -1, -2), repeat=d):
            for initial in product((0, 1), repeat=d):
                yield q, initial
    # Additional examples with signed contributions. The first gives n^2.
    yield (-3, 3, -1), (0, 1, 4)
    yield (-2, 1), (0, 1)
    yield (-3, 2), (2, 3)
    yield (1, -1, -1), (2, 0, 2)
    yield (-4, 6, -4, 1), (0, 1, 8, 27)


def check_sequence(q, initial):
    d = len(q)
    m = sum(map(abs, q))
    r = 1 + m + sum(initial)
    k = 4 * m + 1

    def threshold(scale):
        a = scale * r + 2 * scale * d * (m + 1) * r ** (d + 1)
        return (a + 1) * r + 2 * r + 2 * m + 1

    c0 = max(8, k, threshold(1), threshold(2), threshold(k), ((m * r + 1) * r) ** 2)
    t = list(initial)
    while len(t) <= 12:
        t.append(-sum(a * t[-j] for j, a in enumerate(q, 1)))
    require(min(t) >= 0, q, initial)

    # Form Q times the initial Taylor polynomial by coefficient convolution.
    den = (1,) + q
    num = [sum(den[j] * initial[i-j] for j in range(i + 1)) for i in range(d)]
    classical = samples = 0
    for c in (c0, c0 + 1):
        for n in range(1, 13):
            x = c ** n
            b = sum(v * x ** (d-i) for i, v in enumerate(den))
            h = sum(v * x ** (d-1-i) for i, v in enumerate(num))
            data = (q, initial, c, n)
            require(b > 0 and h >= 0, *data)
            for scale in (1, 2, k):
                require((scale * x ** (n+1) * h // b) % x == scale * t[n], *data)
            y = x + 2 * m
            digit = (pow(x, n, y * b) * y * h) % (y * b) // (x ** d)
            require(digit == t[n], *data)
            samples += 1
            if d >= 2 and n >= 2:
                offset = x ** (d-2) * c ** ((n+1) // 2)
                digit = (pow(x, n, b) * h + offset) % b // (x ** (d-1))
                require(digit == t[n], *data)
                classical += 1
    return samples, classical


def main():
    tested, accepted = transfer()
    print(f"Residues checked {tested}, satisfying both digit hypotheses {accepted}")
    counts = [check_sequence(q, v) for q, v in examples()]
    print(f"Recurrences with initial data {len(counts)}")
    print(f"Common factor checks {sum(x for x, _ in counts)}")
    print(f"Original polynomial checks {sum(y for _, y in counts)}")
    # For the even-position indicator P=1, Q=1-z^2, H=X.
    failures = 0
    for c in range(2, 18):
        for n in range(4, 33, 2):
            x = c ** n
            result = (pow(x, n+2, x*x-1) + c ** (n//2)) % (x*x-1) // x
            require(result == 0, c, n)
            failures += 1
    print(f"Printed extra-power mismatches on even positions {failures}")


if __name__ == "__main__":
    main()
