"""Count linear extensions of the physical window constraints for sharp examples."""
from functools import lru_cache
from itertools import zip_longest

EXCEPTIONAL = {
    8: ((2, 4, 6, 1, 11, 5, 7, 9, 3, 13, 8, 10, 12), (1, 4, 16, 80)),
    9: ((5, 1, 3, 10, 7, 2, 6, 12, 9, 4, 8, 13, 11), (1, 2, 4, 12)),
    12: ((3, 5, 1, 10, 14, 6, 7, 2, 13, 16, 8, 9, 4, 15, 17, 11, 12),
         (1, 3, 9, 27, 108)),
}


def cutoff(m):
    return {8: 4, 9: 4, 12: 5}.get(m, max(3, (m + 2) // 3))


def pattern(m):
    if m in EXCEPTIONAL:
        return EXCEPTIONAL[m][0]
    if m < 8:
        return (*range(2, m + 2), 1, *range(m + 2, 2 * m + 2))
    t = cutoff(m) - 2
    a = t + 3 if m == 3 * t + 6 else t + 2
    tracks = (
        (a, *range(a + 2, a + t + 3), a + t + 4),
        (a + t + 3, *range(a + t + 5, m + 4)),
        (*range(1, a), a + 1),
    )
    return tuple(x for row in zip_longest(*tracks) for x in row if x is not None)


def ascending_positions(ranks):
    return sorted(range(len(ranks)), key=ranks.__getitem__)


def count(m, ranks, j):
    """Choose the positions in order of their values, from smallest to largest."""
    stride = len(ranks) - m
    n = m + j * stride
    preceding = [0] * n
    order = ascending_positions(ranks)
    for start in range(0, j * stride, stride):
        for left, right in zip(order, order[1:]):
            preceding[start + right] |= 1 << (start + left)

    @lru_cache(maxsize=None)
    def ways(remaining):
        if not remaining:
            return 1
        answer = 0
        candidates = remaining
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            if not (preceding[bit.bit_length() - 1] & remaining):
                answer += ways(remaining ^ bit)
        return answer

    total = ways((1 << n) - 1)
    ways.cache_clear()
    return total


def check(m):
    ranks = pattern(m)
    if len(ranks) <= m or sorted(ranks) != list(range(1, len(ranks) + 1)):
        raise ValueError(("invalid pattern", m, ranks))
    if ascending_positions(ranks[:m]) != ascending_positions(ranks[-m:]):
        raise ValueError(("inadmissible", m))
    counts = tuple(count(m, ranks, j) for j in range(1, cutoff(m) + 1))
    k = counts[1]
    if k < 1 or counts[:-1] != tuple(k ** i for i in range(len(counts) - 1)):
        raise ValueError(("early failure", m, counts))
    if counts[-1] <= k ** (len(counts) - 1):
        raise ValueError(("missing failure", m, counts))
    if m in EXCEPTIONAL:
        if counts != EXCEPTIONAL[m][1]:
            raise ValueError(("unexpected count", m, counts))
        print(f"m = {m}, counts {counts}")
    return len(counts)


if __name__ == "__main__":
    total = sum(check(m) for m in range(1, 61))
    print(f"Verified {total} exact counts for all overlaps from 1 through 60.")
