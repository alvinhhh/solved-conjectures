"""Class and row certificates for the weighted examples, Python 3.10+."""

from itertools import accumulate, groupby, product
from math import prod


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def instance(r):
    lengths = list(range(r, 1, -1))
    n = sum(2*k+3 for k in lengths) + 6
    base = 100*(n+1)
    prices = [0]*n
    limit = 0

    def digit(coefficients, target):
        nonlocal limit
        for j in range(n):
            prices[j] = prices[j]*base + coefficients.get(j, 0)
        limit = limit*base + target

    cursor = 0
    lists = []
    for h, k in enumerate(lengths):
        digit({cursor: 1}, 0)
        row = list(range(cursor+1, cursor+2*k))
        lists.append(row)
        scale = {p: 11 for p in row}
        scale[row[0]] += 2
        scale[cursor+2*k] = 10
        scale[cursor+2*k+1] = scale[cursor+2*k+2] = 6
        digit(scale, 11*(k-1)+10)
        adjust = {}
        for j in range(h):
            adjust[lists[j][h-j]] = 1
            adjust[lists[j][j-h]] = -1
        digit(adjust, -h)
        cursor += 2*k+3
    digit(dict(enumerate((4, 2, 2, 1, 1, 0), cursor)), 3)

    rows = []
    for i in range(r):
        bits = []
        for j, k in enumerate(lengths):
            if j < i:
                f = i-j
                bits += ([0] + [0]*f + [1]*(k-f) + [0]*(k-f)
                         + [1]*(f-1) + [1, 0, 0])
            elif j == i:
                bits += [0] + [1]*(k-1) + [0]*k + [0, 1, 0]
            else:
                bits += [1]*(2*k+3)
        bits += [1]*6 if i+1 < r else [0, 1, 0, 1, 0, 1]
        check(len(bits) == n, "row length")
        rows.append(bits)
    return prices, limit, rows


def verify(r, exhaustive):
    prices, limit, rows = instance(r)
    check(prices == sorted(prices, reverse=True) and prices[-1] == 0,
          "price order")
    check(0 < limit < sum(prices), "trivial outcome")
    groups = [(p, len(list(g))) for p, g in groupby(prices)]
    w, caps = zip(*groups)
    ends = tuple(accumulate(caps))
    t = len(caps)
    check(t == (r+1)**2, "unexpected number of price classes")
    prefix_rows = []
    seen = set()
    for row in rows:
        score = sum(a*b for a, b in zip(row, prices))
        check(score <= limit, "generator loses")
        prefixes = tuple(sum(row[:j]) for j in ends)
        prefix_rows.append(prefixes)
        profile = [b-a for a, b in zip((0,)+prefixes, prefixes)]
        for j in range(t-1):
            if (profile[j] < caps[j] and profile[j+1] > 0
                    and score + w[j] - w[j+1] > limit):
                seen.add(j)
    check(seen == set(range(t-1)), "unwitnessed class boundary")
    for i, row in enumerate(prefix_rows):
        for j, other in enumerate(prefix_rows):
            if i != j:
                check(any(a > b for a, b in zip(row, other)), "comparable rows")

    count = 0
    if exhaustive:
        # Compare the weighted rule with prefix domination on the entire box.
        for p in product(*(range(c+1) for c in caps)):
            count += 1
            cost = sum(x*y for x, y in zip(w, p))
            prefixes = tuple(accumulate(p))
            covered = any(all(a <= b for a, b in zip(prefixes, row))
                          for row in prefix_rows)
            check(covered == (cost <= limit), "profile decision")
        check(count == prod(v+1 for v in caps), "incomplete enumeration")
    print("rows", r, "voters", len(prices), "strict boundaries", len(seen),
          "classes", t, "box profiles checked", count)


if __name__ == "__main__":
    for row_count in (1, 2, 3, 4, 5, 10, 20):
        verify(row_count, row_count <= 3)
