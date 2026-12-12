"""Recompute the Lean literals by direct play on trees. Python 3.10+."""
from functools import cache
from itertools import product
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[2] / "lean"


# None is the empty graph. A vertex is represented by its sorted child trees.
@cache
def size(tree):
    return 0 if tree is None else 1 + sum(map(size, tree))


@cache
def splits(tree):
    """All pairs of components from cutting one edge."""
    pairs = set()
    for i, child in enumerate(tree):
        others = tree[:i] + tree[i + 1:]
        pairs.add((child, others))
        for detached, remnant in splits(child):
            pairs.add((detached, tuple(sorted(others + (remnant,)))))
    return pairs


@cache
def value(n, tree):
    if tree is None:
        return 0
    colors = {0} if size(tree) <= n else set()
    for a, b in splits(tree):
        if size(a) <= n:
            colors.add(value(n, b))
        if size(b) <= n:
            colors.add(value(n, a))
    return next(i for i in range(len(colors) + 1) if i not in colors)


def path(length):
    return () if length == 1 else (path(length - 1),)


def star(arms):
    return tuple(sorted(path(a) for a in arms if a))


def tails(bound):
    yield ()
    for a in range(1, bound + 1):
        for rest in tails(bound - a):
            yield (a,) + rest


def offset(tail):
    return sum(1 << (sum(tail[:i]) - 1) for i in range(1, len(tail) + 1))


def reduced(n, arms):
    return tuple(a % (n + 1) for a in arms if a % (n + 1))


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    boxes = [(2*n+1, 2*n+1, n-1) for n in range(1, 6)]
    boxes.extend([(8, 5, 3), (8, 7, 4), (2, 5, 1)])
    rows = entries = compared = 0
    for n, (a, b, s) in enumerate(boxes, 1):
        src = (LEAN / ("StarLarge.lean" if n == 8 else "StarFinite.lean")).read_text()
        raw = src.split(f"private def data{n} :")[1].split("| _ =>")[0]
        digits = {int(i): int(h, 16) for i, h in re.findall(r"\| (\d+) => 0x([0-9a-f]+)", raw)}
        assert set(digits) == set(range(a + 1))
        stride = 2**s
        assert f"allRows {n} {a} {b} {s} {stride} data{n} = true" in src
        ts = list(tails(s))
        assert sorted(map(offset, ts)) == list(range(stride))
        for x in range(a + 1):
            row = 0
            for y, tail in product(range(b + 1), ts):
                arms = (x, y) + tail
                g = value(n, star(arms))
                assert g < 16
                row += g << (4 * (y * stride + offset(tail)))
                entries += 1
                if n <= 5:
                    assert g == value(n, star(reduced(n, arms))), (n, arms)
                    compared += 1
            assert row == digits[x], (n, x, hex(row), hex(digits[x]))
            rows += 1
        print(f"N={n}  {(a+1)*(b+1)*stride} entries")
    assert (entries, rows, compared) == (5068, 61, 3448)
    print(f"{entries} entries in {rows} rows agree, {compared} reduction checks passed")
    for n, arms, expected in [(6, (8, 5, 1, 1, 1), (4, 7)),
                              (7, (8, 7, 2, 2), (6, 8)),
                              (8, (11, 8, 1), (6, 10))]:
        short = reduced(n, arms)
        got = value(n, star(arms)), value(n, star(short))
        assert got == expected
        print(f"N={n}  {arms} gives {got[0]}, {short} gives {got[1]}")


if __name__ == "__main__":
    main()
