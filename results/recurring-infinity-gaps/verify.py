"""Finite checks for maximum-coordinate lengths. Only integer arithmetic is used."""
from math import gcd, prod


def check(condition, details):
    if not condition:
        raise ValueError(details)


def generators(a, b):
    check(len(a) == len(b) > 0, (a, b))
    for i, u in enumerate(a):
        check(1 < u < b[i] and all(gcd(u, v) == 1 for v in b[:i+1]), (a, b, i))
    return tuple(prod(b[:i]) * prod(a[i:]) for i in range(len(a) + 1))


def direct(w, x, peak=0):
    """Choose each coordinate from the last one down to the first."""
    if len(w) == 1:
        n, r = divmod(x, w[0])
        if not r:
            yield max(n, peak)
        return
    for n in range(x // w[-1] + 1):
        yield from direct(w[:-1], x - w[-1]*n, max(n, peak))


def rows(w, limit):
    """Row x records all maxima obtainable at x using the processed weights."""
    old = [{0}] + [set() for _ in range(limit)]
    for a in w:
        new = [set() for _ in old]
        for y, lengths in enumerate(old):
            if lengths:
                for n in range((limit - y)//a + 1):
                    new[y + n*a].update(max(n, k) for k in lengths)
        old = new
    return old


def check_family(a, b, limit):
    w = generators(a, b)
    h = b[0]
    check(gcd(*w) == 1, w)
    check(all(list(direct(w, u)) == [1] for u in w), w)
    table = rows(w, limit)
    for x, lengths in enumerate(table):
        check(lengths == set(direct(w, x)), (w, x))
    for d in range(1, h + 1):
        first = (d + w[1] - w[0] - 1) // (w[1] - w[0])
        for t in (first, first + 2, first + 7):
            n = t*w[1] - d
            x = n*w[1]
            lengths = set(direct(w, x))
            check(n in lengths and n + d in lengths, (w, t, d))
            check(lengths.isdisjoint(range(n + 1, n + d)), (w, x, d))
    print(f"{w}: {limit+1} complete length sets, {3*h} adjacent witnesses")
    return table


def main():
    check_family((2,), (3,), 320)
    check_family((2, 2), (3, 3), 500)
    example = check_family((2, 2), (3, 7), 600)
    check(sorted(example[56]) == [2, 6, 8, 11, 14], example[56])
    # This also exercises a common factor of a_1 and b_2, which is permitted.
    extra = check_family((2, 5), (3, 16), 650)
    check(5 in extra[240] and min(n for n in extra[240] if n > 5) == 10, extra[240])
    check_family((2, 2, 2), (3, 3, 9), 700)
    check_family((3, 2), (5, 11), 550)
    print("At 56 in <4,6,21> the gap 4 lies above the recurring range 1..3.")


if __name__ == "__main__":
    main()
