"""Check complete finite fibers against the component and occurrence formulas."""

from collections import defaultdict


def direct(b, z, limit):
    """Record all distinct lengths at all weights using ordinary factorization counts."""
    lengths = [0] * (limit + 1)
    for u in range(limit // b + 1):
        for v in range((limit - b * u) // z + 1):
            m = max(u, v)
            for i, x in enumerate(range(b * u + z * v, limit + 1, 3)):
                lengths[x] |= 1 << max(i, m)
    for x, bits in enumerate(lengths):
        prev = None
        gaps = set()
        while bits:
            bit = bits & -bits
            k = bit.bit_length() - 1
            if prev is not None:
                gaps.add(k - prev)
            prev = k
            bits ^= bit
        yield x, gaps


def check(b, p):
    z = 2 * b - 3 * p
    assert 3 <= p and 3 * p < b and b % 3
    limit = (p + 1) * z + b + 3 * p
    cut = max(p, b - p * p)
    expected = defaultdict(set)
    for h in range(1, p):
        for r in range(2):
            if r + 2 * h < 3:
                continue
            for t, x in enumerate(range(r * b + h * z, limit + 1, 3)):
                gap = b - p * h - max(0, h - t)
                if gap > cut:
                    expected[x].add(gap)
    union = set()
    for x, actual in direct(b, z, limit):
        assert {d for d in actual if d > cut} == expected.get(x, set()), (b, z, x, actual)
        union |= actual
    if b == p * p + 1:
        predicted = set(range(1, p + 2))
        for j in range(1, p - 1):
            predicted.update(range(2 + (p + 1) * j, p + 2 + p * j))
        assert union == predicted, (p, union ^ predicted)
        assert len([d for d in union if d - 1 not in union]) == p - 1
    return limit + 1, sum(map(len, expected.values()))


def main():
    assert set().union(*(v for _, v in direct(4, 5, 200))) == {1, 2, 3}
    tests = {(p * p + 1, p) for p in range(3, 14)}
    tests.update((b, p) for p in range(3, 9) for b in range(3 * p + 1, 7 * p + 1) if b % 3)
    fibers = occurrences = 0
    for pair in sorted(tests):
        n, m = check(*pair)
        fibers += n
        occurrences += m
    print(f"{len(tests)} parameter pairs, {fibers} complete fibers, "
          f"{occurrences} large gap occurrences")
    print("Component counts from 1 through 12 witnessed. All checks passed.")


if __name__ == "__main__":
    main()
