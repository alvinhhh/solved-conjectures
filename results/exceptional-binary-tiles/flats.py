"""Count flats directly in the nine-bit representatives on standard input."""
from ast import literal_eval
from collections import Counter
from itertools import combinations
import sys


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def span(cols):
    values = [0]
    for x in cols:
        values += [a ^ x for a in values]
    return values


def flats(points, rank, low=1):
    """Choose the least nonzero direction and pass to its quotient.

    low bounds the first allowed leading bit. Points in the quotient
    use the representative with the chosen leading bit clear.
    """
    if not rank:
        return len(points)
    pairs = {}
    for x, y in combinations(points, 2):
        v = x ^ y
        if v >= low:
            pairs.setdefault(v, []).append(min(x, y))
    total = 0
    for v, section in pairs.items():
        if len(section) < 1 << (rank-1):
            continue
        next_low = 1 << v.bit_length()
        if next_low << (rank-1) <= 512:
            total += flats(section, rank-1, next_low)
    return total


# Generator indices in the order of Ferguson and Iosevich (2.3)
# and Goyal's example as given in Appendix A.2.
EXAMPLES = {
    274: ((5, 10, 26, 19, 29, 12, 5, 19), (2, 63, 16, 1, 8, 32), (4, 3, 2), 1, 16),
    208: ((8, 3, 22, 15, 3, 7, 25, 11), (2, 16, 63, 32, 4, 1), (7, 2, 6), 7, 32),
}


def main():
    classes, spaces = {}, {}
    for line in sys.stdin:
        if line.startswith("class "):
            _, n, data = line.split(" ", 2)
            raw, order = data.split(" stabilizer ")
            d, a = literal_eval(raw.replace(") (", "), ("))
            check(int(n) not in classes)
            classes[int(n)] = (d, a, int(order))
        elif line.strip() and line.split()[0].isdigit() and " (" in line:
            i, row = line.split(" ", 1)
            spaces[int(i)] = span(literal_eval(row))
    check(set(classes) == set(range(1, 724)) and set(spaces) == set(range(30)))
    sizes, sections = Counter(), Counter()
    for n, (d, a, stab) in classes.items():
        points = {(i << 6) ^ a[i] ^ x for i in range(8) for x in spaces[d[i]]}
        check(len(points) == 64 and all(0 <= x < 512 for x in points))
        four = flats(points, 4)
        check(four == sum(t * (t-1) // 2 for t in Counter(d).values()), n)
        sizes[four] += 1
        graphs = flats(points, 3, 64)
        check(bool(graphs) == (not any(a)), n)
        sections[graphs] += 1
        if n in EXAMPLES:
            word, p, b, t, expected = EXAMPLES[n]
            h, v = span(p), span(b)
            check(len(set(h)) == 64 and len(set(v)) == 8 and expected == stab)
            image = {((t ^ v[i]) << 6) ^ h[x] for i in range(8) for x in spaces[word[i]]}
            check(image == points, n)
            print("example", n, "stabilizer", stab, "four-flats", four)
    check(sizes == {0: 437, 1: 242, 2: 30, 3: 14})
    check(sections == {0: 536, 1: 23, 2: 47, 4: 56, 8: 32, 16: 20, 32: 7, 64: 1, 128: 1})
    print("four-flats / classes", sorted(sizes.items()))
    print("affine sections / classes", sorted(sections.items()))


if __name__ == "__main__":
    main()
