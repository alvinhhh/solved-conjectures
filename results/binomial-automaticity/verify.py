"""Finite checks for binomial equivalence and truncated residual counts.

Run with Python 3.10 or later. All arithmetic is exact. The displayed tables
come from Lejeune, Rigo and Rosenfeld, arXiv:2001.11732v1, Section 6, p. 20.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def words(alphabet, length):
    return map(''.join, product(alphabet, repeat=length))


def binary(word):
    """All nonempty scattered counts through order three, in shortlex order."""
    a = b = aa = ab = ba = bb = 0
    aaa = aab = aba = abb = baa = bab = bba = bbb = 0
    for x in word:
        if x == '0':
            aaa += aa
            aba += ab
            baa += ba
            bba += bb
            aa += a
            ba += b
            a += 1
        else:
            aab += aa
            abb += ab
            bab += ba
            bbb += bb
            ab += a
            bb += b
            b += 1
    return a, b, aa, ab, ba, bb, aaa, aab, aba, abb, baa, bab, bba, bbb


C, B, A = '123'


def ternary(word):
    """All nonempty scattered counts through order two in A, B, C order."""
    a = b = c = 0
    aa = ab = ac = ba = bb = bc = ca = cb = cc = 0
    for x in word:
        if x == A:
            aa += a
            ba += b
            ca += c
            a += 1
        elif x == B:
            ab += a
            bb += b
            cb += c
            b += 1
        else:
            ac += a
            bc += b
            cc += c
            c += 1
    return a, b, c, aa, ab, ac, ba, bb, bc, ca, cb, cc


def check_scattered_counts():
    for alphabet, k, signature in [('01', 3, binary), ('321', 2, ternary)]:
        patterns = [p for j in range(1, k+1) for p in product(alphabet, repeat=j)]
        for n in range(7):
            for w in words(alphabet, n):
                counts = dict.fromkeys(patterns, 0)
                for j in range(1, k+1):
                    for subsequence in combinations(w, j):
                        counts[subsequence] += 1
                check(signature(w) == tuple(counts.values()), ('counts', w))


def ranks(word):
    """The index of one number j minus j (both zero-based) counts preceding zeros."""
    positions = (i for i, x in enumerate(word) if x == '1')
    return [pos-j for j, pos in enumerate(positions)]


def moments(p):
    return len(p), sum(p), sum(i*x for i, x in enumerate(p)), sum(x*x for x in p)


def dominant(p, zeros):
    """Each successive count of zeros to the right exceeds twice the squared tail sum."""
    tail = 0
    for x in reversed(p):
        if zeros-x <= 2*tail*tail:
            return False
        tail += zeros-x
    return True


def binary_minima(cap):
    language = set()
    dominated = 0
    for n in range(cap+1):
        least, by_moments, repeated = {}, {}, set()
        certificates = []
        for w in words('01', n):
            sig = binary(w)
            p = ranks(w)
            # At fixed length, the number of ones fixes the number of zeros.
            key = moments(p)
            if sig in least:
                repeated.add(sig)
            check(least.setdefault(sig, w) == by_moments.setdefault(key, w),
                  ('mixed moments', w))
            if dominant(p, n-len(p)):
                certificates.append(sig)
        check(repeated.isdisjoint(certificates), ('dominance', n))
        dominated += len(certificates)
        language.update(least.values())
    print(f'Binary words through length {cap}: {2**(cap+1)-1} moment tests, '
          f'{dominated} dominant singletons')
    check(dominated > cap+1, 'no non-unary dominant examples')
    return language


def reduced(sig):
    a, b, c, _, _, _, ba, _, _, ca, cb, _ = sig
    return a, b, c, ba, ca, cb


@lru_cache(maxsize=60000)
def minimum(a, b, c, ba, ca, cb):
    """Try each feasible first letter in order, subtracting the pairs it starts."""
    if not (0 <= ba <= a*b and 0 <= ca <= c*a and 0 <= cb <= c*b):
        return None
    if not a+b+c:
        return ''
    if c == 1:
        # CA and CB determine how many of each letter follow the sole C.
        across = (b-cb)*ca
        if not across <= ba <= across + (a-ca)*(b-cb) + ca*cb:
            return None
    if c:
        tail = minimum(a, b, c-1, ba, ca-a, cb-b)
        if tail is not None:
            return C + tail
    if b:
        tail = minimum(a, b-1, c, ba-a, ca, cb)
        if tail is not None:
            return B + tail
    if a:
        tail = minimum(a-1, b, c, ba, ca, cb)
        if tail is not None:
            return A + tail
    return None


def ternary_minima(cap):
    language = set()
    tested = 0
    for n in range(cap+1):
        least = {}
        for w in words('123', n):
            sig = ternary(w)
            check(least.setdefault(sig, w) == minimum(*reduced(sig)), ('minimum', w))
            tested += 1
        language.update(least.values())
    print(f'Ternary words through length {cap}: {tested} class minimum tests')
    return language


def trie_counts(alphabet, cap, language):
    """Label every node by its acceptance bit and its truncated child labels."""
    labels = {w: w in language for n in range(cap+1) for w in words(alphabet, n)}
    counts = [len(set(labels.values()))]
    for t in range(cap-1, -1, -1):
        ids, new = {}, {}
        for w in labels:
            if len(w) <= t:
                key = (w in language, *(labels[w+x] for x in alphabet))
                new[w] = ids.setdefault(key, len(ids))
        labels = new
        counts.append(len(ids))
    return counts[::-1]


def direct_counts(alphabet, cap, language, t):
    """Form the residual sets explicitly by splitting accepted words."""
    rows = {w: set() for n in range(t+1) for w in words(alphabet, n)}
    for w in language:
        for j in range(max(0, len(w)-(cap-t)), min(len(w), t)+1):
            rows[w[:j]].add(w[j:])
    return len(set(map(frozenset, rows.values())))


def check_table(alphabet, cap, language, printed, expected):
    counts = trie_counts(alphabet, cap, language)
    last = len(printed)
    actual = tuple(counts[1:last+1])
    for t, value in enumerate(actual, 1):
        check(value == direct_counts(alphabet, cap, language, t),
              ('residual sets', alphabet, cap, t))
    check(actual == expected, ('residual counts', alphabet, cap, actual))
    # Test the alternative convention by truncating to the largest possible word
    # length, then deleting epsilon from the language, keeping the empty prefix.
    positive = {w for w in language if 0 < len(w) < cap}
    shorter = {w for w in language if len(w) < cap}
    alternate = trie_counts(alphabet, cap-1, positive)
    shifted = trie_counts(alphabet, cap-1, shorter)
    check(tuple(alternate[:last]) == printed, ('alternative cuts', alphabet))
    for t in range(1, cap):
        value = direct_counts(alphabet, cap-1, positive, t-1)
        check(value == alternate[t-1], ('alternative direct', alphabet, cap, t))
        check(value == (1 if t == 1 else 1+shifted[t-1]), ('shift', alphabet, t))
    print(f'Alphabet {alphabet}, C={cap}, t=1..{last}')
    print('  Section 6 table:  ', *printed)
    print('  Section 6 formula:', *actual)
    print('  Strict prefixes, positive words:', *alternate[:last])


def check_tables():
    binary_ll = binary_minima(15)
    check_table('01', 15, binary_ll, (1, 3, 5, 9, 16, 27, 49, 88, 154),
                (2, 4, 8, 15, 29, 52, 97, 179, 308))
    ternary_ll = ternary_minima(9)
    check_table('123', 9, ternary_ll, (1, 4, 8, 19, 42, 62), (3, 9, 22, 50, 89, 107))
    # Already at t=1 the suffix 000110 separates the two binary letters.
    check('0000110' in binary_ll and '1000110' not in binary_ll, 'binary t=1')
    # The two ternary suffixes distinguish all three single-letter prefixes.
    vectors = {tuple(x+z in ternary_ll for z in ('112', '113')) for x in '123'}
    check(len(vectors) == 3, 'ternary t=1')


def front(q, a, b, h):
    return B*q + A*(a-h) + B + A*h + B*(b-1)


def threshold(a, b, h, j):
    """Largest rejected total D=d+f, with j=min(e,b+q)."""
    if 2*j < b-1:
        return -1
    if 2*j == b-1:
        return h
    return 3*a - (a*b-h+j-1)//j


def small_thresholds():
    tested = 0
    for q, a, b in product((1, 2), (3, 4), (3, 5)):
        for h in range(2, a):
            for d in range(1, h):
                prefix = front(q, a, b, h) + C*2 + A*d
                for e in range(b+q+2):
                    last = -1
                    for f in range(3*a+2):
                        w = prefix + A*f + B*e
                        least = minimum(*reduced(ternary(w)))
                        check(least is not None and least <= w, ('class', w))
                        if least != w:
                            last = d+f
                        tested += 1
                    check(last == threshold(a, b, h, min(b+q, e)),
                          ('small threshold', prefix, e, last))
    minimum.cache_clear()
    print(f'Ternary threshold checks by exact class minimization: {tested} tests')


def zone(x, y, count):
    """An arrangement of x copies of A and y of B with the specified BA count."""
    check(x > 0 and 0 <= count <= x*y, ('zone', x, y, count))
    full, rest = divmod(count, x)
    if not rest:
        return B*full + A*x + B*(y-full)
    return B*full + A*(x-rest) + B + A*rest + B*(y-full-1)


def allocation_bounds(a, b, h, limit):
    """Enumerate all positive zone changes i,j satisfying the necessary budget.

    For each fixed j, D ranges from i up to the upper bound below. Accumulate
    over all j up to the cap so no assumption about the maximizing pair is used.
    """
    bounds = [-1]
    for j in range(1, limit+1):
        best = bounds[-1]
        for i in range(1, a+1):
            upper = (3*i*j + min(i, h) - b*i)//j
            if upper >= i:
                best = max(best, upper)
        check(best == threshold(a, b, h, j), ('allocation', a, b, h, j, best))
        bounds.append(best)
    return bounds


def verify_threshold_witness(q, a, b, h, j, total):
    # At a capped exponent e>j, both words simply acquire the same final B's.
    original = front(q, a, b, h) + C*2 + A*total + B*j
    if 2*j == b-1:
        other = B*q + A*(a-h) + B*(b-j) + C + A*(2*h) + B*(2*j) + C
    else:
        budget = (3*a-total)*j - (a*b-h)
        other = B*(b+q-j) + C + zone(2*a, 2*j, budget) + C + A*(total-a)
    check(other < original and ternary(other) == ternary(original),
          ('quintic witness', q, a, b, h, j, total))


def quintic_grid(n):
    rows = set()
    vectors = product(range(24*n, 32*n+1, 8), range(2*n+1, 4*n, 2), range(3*n+1, 4*n+1))
    for a, b, h in vectors:
        upper = allocation_bounds(a, b, h, b+n)
        for q in range(1, n+1):
            for j in range((b-1)//2, b+q+1):
                verify_threshold_witness(q, a, b, h, j, upper[j])
            for d in range(2, 2*n+1, 2):
                # Threshold vector indexed by all e from 0 through 6n.
                row = tuple(max(-1, upper[min(b+q, e)]-d) for e in range(6*n+1))
                check(max(row) < 96*n and row not in rows, ('quintic', n, q, a, b, h, d))
                rows.add(row)
    check(len(rows) == (n+1)*n**4, ('grid size', n))
    print(f'Ternary quintic family N={n}: {len(rows)} distinct threshold vectors')


def check_ternary_extrema(word, expected):
    # Reversing the alphabet order converts class maxima to minima.
    reverse = str.maketrans('123', '321')
    lo = minimum(*reduced(ternary(word)))
    hi = minimum(*reduced(ternary(word.translate(reverse))))
    check(lo is not None and hi is not None, ('empty class', word))
    check((lo == word) == expected and (lo == hi.translate(reverse)) == expected,
          ('ternary extrema', word, expected))


def ternary_singletons():
    tests = 0
    for a, b in product(range(1, 5), (2, 4)):
        for d in range(1, a+1):
            prefix = A*a + B*b + C*2 + A*d
            for f, e in product(range(2*a+2), range(b+2)):
                total = d+f
                i, j = min(a, total), min(b, e)
                check_ternary_extrema(prefix + A*f + B*e, b*i+total*j > 3*i*j)
                tests += 1
    print(f'Ternary singleton family: {tests} minimum and maximum tests')
    tests = 0
    for n in range(13, 29):
        k = (n-1)//3
        for i in range(1, k-1):
            if (n-1-i) % 2:
                continue
            d = (n-2*k-i-1)//2
            a = d+k-i-1
            prefix = A*a + B*(2*i) + C*2 + A*d
            for j in range(i, k-1, 2):
                word = prefix + A*(k-j) + B*j
                check(len(word) == n, ('splice length', word))
                check_ternary_extrema(word, i == j)
                tests += 1
    print(f'Ternary fixed-length splices: {tests} diagonal and cross tests')
    minimum.cache_clear()


def from_ranks(p, zeros):
    check(0 <= p[0] and p[-1] <= zeros and all(x <= y for x, y in zip(p, p[1:])),
          ('rank bounds', p))
    parts = []
    previous = 0
    for x in p:
        parts.append('0'*(x-previous) + '1')
        previous = x
    return ''.join(parts) + '0'*(zeros-previous)


def smaller_ranks(p, bound):
    """Find two disjoint equal-length intervals with increments differing by two."""
    for d in range(1, 2*bound+1):
        left = {}
        for j in range(d+1, len(p)-d):
            i = j-d-1
            left[p[i+d]-p[i]] = i
            i = left.get(p[j+d]-p[j]+2)
            if i is not None:
                q = p.copy()
                q[i] += 1
                q[i+d] -= 1
                q[j] -= 1
                q[j+d] += 1
                return q
    raise ValueError(('no four-coordinate exchange', p))


def binary_fooling_set(bound):
    m = 8*bound
    zeros = 8*m+2
    height = 4*m+1
    cut = height+m+1
    params = sorted((Fraction(u, h), v) for h in range(2, bound+1)
                    for u in range(1, h) if gcd(u, h) == 1 for v in range(0, h, 2))
    splits = []
    for slope, v in params:
        u, h = slope.numerator, slope.denominator
        p = []
        for i in range(-m, m+1):
            numerator = h*(height+3*i) + u*i + v
            x = numerator//h
            # Twice h times the support line, with the half-step correction.
            line = 2*numerator - h + 1
            check(abs(2*h*x-line) < h, ('strict nearest integer', slope, v, i))
            p.append(x)
        word = from_ranks(p, zeros)
        check(p[m] == height and word[cut-1] == '1', ('cut', slope, v))
        splits.append((word[:cut], word[cut:]))
    check(len(params) >= 2, 'empty binary comparison family')
    for column in zip(*splits):
        check(len(set(column)) == len(params), 'repeated fooling-set block')
    crosses = 0
    for (_, right), (left, _) in combinations(splits, 2):
        mixed = left + right
        p = ranks(mixed)
        q = smaller_ranks(p, bound)
        other = from_ranks(q, zeros)
        check(moments(q) == moments(p) and other < mixed and binary(other) == binary(mixed),
              ('binary exchange', mixed, other))
        crosses += 1
    check(2*crosses == len(params)*(len(params)-1), 'incomplete cross comparisons')
    print(f'Binary cubic family B={bound}: {len(params)} diagonal certificates, '
          f'{crosses} strict cross comparisons')


def check_machines():
    """Direct index-subset counts check padded states and ordered subalphabets."""
    from collections import Counter
    from math import comb, prod

    words_checked = steps = restrictions = 0
    for alphabet, cap in [('0', 7), ('01', 9), ('012', 6), ('0123', 5)]:
        q = len(alphabet)
        for k in range(1, 5):
            minimum_by_length = []
            for n in range(cap + 1):
                first, compressed = {}, {}
                for w in words(alphabet, n):
                    counts = Counter(''.join(p) for j in range(1, k + 1)
                                     for p in combinations(w, j))
                    profile = frozenset(counts.items())
                    first.setdefault(profile, w)
                    if (q, k) == (2, 3):
                        key = tuple(counts[p] for p in ('0', '01', '001', '011'))
                        check(compressed.setdefault(key, profile) == profile, ('binary key', w))
                    words_checked += 1
                minima = set(first.values())
                minimum_by_length.append(minima)
                bound = prod((1 + comb(n, j)) ** (q ** j) for j in range(1, k + 1))
                check(len(minima) <= bound, ('capacity', q, k, n))
                if (q, k) == (2, 3):
                    check(len(minima) <= (n+1)*(n*n+1)*(n**3+1)**2, ('binary', n))
                if (q, k) == (3, 2):
                    check(len(minima) <= (n+1)**2*(n*n+1)**3, ('ternary', n))
                for size in range(1, q):
                    base = alphabet[:size]
                    selected = {v for v in minima if set(v) <= set(base)}
                    for letters in combinations(alphabet, size):
                        target = ''.join(letters)
                        table = str.maketrans(base, target)
                        check({v.translate(table) for v in selected} ==
                              {v for v in minima if set(v) <= set(target)},
                              ('restriction', alphabet, k, n, target))
                        restrictions += 1
            for horizon, states in enumerate(minimum_by_length):
                current = {'': alphabet[0] * horizon}
                check(current[''] in states, ('initial state', alphabet, k, horizon))
                for n in range(1, horizon + 1):
                    following = {}
                    for w, s in current.items():
                        for a in alphabet:
                            candidate = None if s is None else s[1:] + a
                            new = candidate if candidate in states else None
                            u = w + a
                            expected = (alphabet[0] * (horizon - n) + u
                                        if u in minimum_by_length[n] else None)
                            check(new == expected, ('state', alphabet, k, horizon, u))
                            following[u] = new
                            steps += 1
                    current = following
    print(f'Padded automata: {words_checked} profiles, {steps} steps, '
          f'{restrictions} ordered subalphabet tests')


def main():
    check_machines()
    check_scattered_counts()
    check_tables()
    small_thresholds()
    for n in (3, 4, 5):
        quintic_grid(n)
    ternary_singletons()
    binary_fooling_set(6)


if __name__ == '__main__':
    main()
