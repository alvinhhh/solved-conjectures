"""Exact finite checks for the Toeplitz construction. Requires only Python 3."""
from collections import Counter
from itertools import product


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def width(h):
    # Exact floor of h log_2 h.
    return pow(h, h).bit_length() - 1


def allowed(r, q):
    return (r // q) % 2 == 0


def diagonals(h):
    """Binary tape indexed by i - c + W - 1, stored with bit zero on the right."""
    w = width(h)
    sizes = []
    q = 1
    while 2 * q <= h:
        sizes.append(q)
        q *= 4
    tape = 0
    selected = []
    check(len(sizes) * h <= w, ('width', h))
    for block, q in enumerate(reversed(sizes)):
        first = block * h
        for d in range(q):
            # Base-four description, independent of the product recurrence.
            k = d
            while k and k % 4 != 1:
                k //= 4
            if k == 0:
                bit = w - 1 + d - first
                check(0 <= bit < w + h - 1, ('tape', h, bit))
                check(tape >> bit & 1 == 0, ('overlap', h, bit))
                tape |= 1 << bit
        selected.extend((first + r, q, r) for r in range(h - q + 1) if allowed(r, q))
    return w, tape, selected


def column(h, w, tape, c):
    check(0 <= c < w, ('column', h, w, c))
    return (tape >> (w - 1 - c)) & ((1 << h) - 1)


def filters(h):
    # Multiplication by 1 + z^(2q) + z^(3q) with explicit disjointness checks.
    terms = {1: 1}
    q = 1
    while 8 * q <= h:
        p = terms[q]
        a, b = p << (2 * q), p << (3 * q)
        check(not ((p & a) | (p & b) | (a & b)), ('nonbinary', q))
        q *= 4
        terms[q] = p | a | b
        check(terms[q].bit_length() == q, ('degree', q))
    return terms


def encode(mask, h, bits):
    # Each base-2^bits digit is one row. More capacity than the entire row sum.
    return sum(((mask >> i) & 1) << (bits * i) for i in range(h))


def all_sums(columns):
    sums = [0]
    for c in columns:
        sums.extend([x + c for x in sums])
    return sums


def test(h):
    w, tape, selected = diagonals(h)
    k = len(selected)
    check(len({c for c, _, _ in selected}) == k, ('duplicate', h))
    check(1 << (12 * k) >= h**h, ('uniform size', h))
    check(1 << (12 * k + 7 * h) > h**(3 * h), ('leading term', h))
    expected = filters(h)
    for c, q, r in selected:
        actual = column(h, w, tape, c)
        check(actual == expected[q] << r, ('filter', h, c, q, r))
    cases = inputs = 0
    if h <= 18:
        bits = max(1, w.bit_length())
        cols = [encode(column(h, w, tape, c), h, bits) for c, _, _ in selected]
        outputs = all_sums(cols)
        cases = len(outputs)
        check(len(set(outputs)) == cases == 1 << k, ('subset collision', h))
        if h <= 6:
            # Include even the unselected bits. A largest-fiber bound proves
            # the same lower bound on min-entropy without numerical logarithms.
            hist = Counter(all_sums([encode(column(h, w, tape, c), h, bits) for c in range(w)]))
            inputs = sum(hist.values())
            check(inputs == 1 << w and max(hist.values()) <= 1 << (w - k),
                  ('largest fiber', h))
    return k, cases, inputs


def controls():
    # The even-block restriction is essential for the polynomial argument.
    # Without it, 1 + z^2 + z^3 in block 0 duplicates one column in block 1.
    h = 8
    w, tape, chosen = diagonals(h)
    get = lambda c: encode(column(h, w, tape, c), h, w.bit_length())
    check(get(h) + get(h + 2) + get(h + 3) == get(0), 'missing unrestricted collision')
    check(h + 3 not in {c for c, _, _ in chosen}, 'unrestricted column was selected')
    # Powers of z^2 modulo z^3 + z^2 + 1, with negative coefficients allowed.
    v = (1, 0, 0)
    remainders = []
    for _ in range(9):
        remainders.append(v)
        for _ in range(2):
            a, b, c = v
            v = (-c, a, b - c)
    for signs in product((-1, 0, 1), repeat=len(remainders)):
        if any(signs):
            check(any(sum(s * v[i] for s, v in zip(signs, remainders)) for i in range(3)),
                  ('zero remainder', signs))


def main():
    heights = set(range(1, 257))
    for k in range(8, 13):
        heights.update([2**k - 1, 2**k, 2**k + 1])
    total = [0, 0, 0]
    for h in sorted(heights):
        for i, count in enumerate(test(h)):
            total[i] += count
    controls()
    print('Heights checked:', len(heights), 'through', max(heights))
    print('Selected columns matched to filters:', total[0])
    print('Distinct selected-input tests through height 18:', total[1])
    print('All-input tests through height 6:', total[2])
    print('Nonzero signed remainder tests:', 3**9 - 1)
    print('Unrestricted-column collision confirmed at height 8.')


if __name__ == '__main__':
    main()
