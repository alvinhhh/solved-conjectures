"""Primitive partitions. Run with no arguments for the finite verifications.

Use 'python3 verify.py N' for the exact maximum length at N. The algorithm
uses only integer arithmetic. No data files or third-party modules are needed.
"""

from collections import Counter
from itertools import combinations
from math import gcd
import sys


def require(test, detail):
    if not test:
        raise ValueError(detail)


def columns(limit):
    j, x, y = 0, 1, 1
    while 2*y - x <= limit:
        yield j, 2*y - x
        j, x, y = j+1, x*2, y*3


def slots(limit):
    return sorted((c*m, j, m)
                  for j, c in columns(limit)
                  for m in range(1, limit//c+1, 2) if m % 3)


def totals(t):
    """Number and sum of slots of weight at most t, counting multiplicity."""
    nr = value = 0
    for _, c in columns(t):
        z = t//c
        for r in (1, 5):
            n = (z + 6 - r)//6
            nr += n
            value += c*n*(r + 3*(n-1))
    return nr, value


def cut(n):
    """Return K, b, d and how many copies of b are in the initial segment."""
    lo, hi = 0, 1
    while totals(hi)[1] <= n:
        lo, hi = hi, 2*hi
    while lo + 1 < hi:
        t = (lo + hi)//2
        if totals(t)[1] <= n:
            lo = t
        else:
            hi = t
    k, cost = totals(lo)
    extra, rest = divmod(n-cost, hi)
    if extra:
        return k+extra, hi, rest, extra
    upper = hi
    lo = 0
    while lo + 1 < upper:
        t = (lo + upper)//2
        if totals(t)[0] < k:
            lo = t
        else:
            upper = t
    return k, upper, n-cost, k-totals(upper-1)[0]


def local_test(b, d, taken):
    """Upper length test for b >= 121."""
    if d == 0 or d >= 12:
        return True
    states = {(0, 0, 0)}
    initial_count = initial_weight = base_row = 0
    for j, c in columns(b+11):
        if c < b-11:
            base_row += 1
        for m in range((b-12)//c+1, (b+11)//c+1):
            if gcd(m, 6) != 1:
                continue
            off = m*c - b
            states |= {(i+1, s+off, r+int(m == 1)) for i, s, r in states}
            if off < 0:
                initial_count += 1
                initial_weight += off
    target = initial_weight + d
    return any(i == initial_count+taken and
               (s == target or (d >= 8 and r+base_row == 4 and s == target-8))
               for i, s, r in states)


# Missing positive excesses for 2 <= K <= 54. Independently recomputed below.
SMALL = (
    (1,), (1, 3), (1, 3), (1,), (),
    (1, 2), (1,), (2,), (1, 2, 5), (1, 3),
    (1, 2), (2,), (1, 5), (1, 2, 3, 5, 7), (1, 3, 5, 7),
    (1, 2, 3, 5), (1,), (2,), (1,), (2,),
    (1, 4), (1, 2), (2, 5), (1, 4, 5), (1, 2, 3, 5, 11),
    (1, 3, 4, 5, 7), (1, 2, 3, 5), (1, 4), (2,), (1, 7),
    (2,), (1, 4), (1, 2), (2, 5), (1, 4, 5),
    (1, 2, 3, 5, 11), (1, 3, 4, 5, 7, 11), (1, 2, 3, 5, 11), (1, 4, 5), (2, 5),
    (1, 2), (1, 4), (2,), (1, 7), (2,),
    (1, 4), (1, 2, 3, 5), (1, 3, 4, 5, 7), (1, 2, 3, 5, 11), (1, 4, 5),
    (2, 5), (1, 2, 7), (1, 3, 4, 7),
)


def height(n):
    if n < 5 or n == 6:
        return 0
    k, b, d, taken = cut(n)
    ok = d not in SMALL[k-2] if b < 121 else local_test(b, d, taken)
    return k if ok else k-1


def primitive(a):
    return all(x % y and y % x for x, y in combinations(a, 2))


def minimum(prefix):
    sizes = Counter(m for _, _, m in prefix)
    return tuple(m*2**(r-1-i)*3**i for m, r in sizes.items() for i in range(r))


def insertable(x, a, removed):
    return all(y in removed or (x % y and y % x) for y in a)


def direct_start(seq):
    cases = hits = 0
    for k in range(2, 56):
        a = minimum(seq[:k])
        require(primitive(a) and sum(a) == sum(t[0] for t in seq[:k]), k)
        for d in range(1, seq[k][0]):
            cases += 1
            if any(insertable(x+d, a, (x,)) for x in a):
                hits += 1
                continue
            require(any(insertable(x+y+d, a, (x, y)) for x, y in combinations(a, 2)),
                    ("finite start", k, d))
    require((cases, hits) == (3414, 2709), (cases, hits))
    print("finite start", cases, "single replacements", hits, "double", cases-hits)


def residue_test():
    present = {1, 4, 5, 7, 11, 13, 17, 19, 20, 23}
    want = [(1, 3, 4, 7)] + [(1, 2, 7)]*3 + [(2, 5)] + [(1, 4, 5)]*2
    want += [(1, 2, 3, 5, 11)]*4 + [(1, 3, 4, 5, 7, 11)]
    for q, expected in enumerate(want + want[::-1]):
        v = [x for x in range(-24, 25) if (q+x) % 24 in present]
        neg = [x for x in v if x <= 0]
        states = {(0, 0)}
        for x in v:
            states |= {(i+1, t+x) for i, t in states}
        missing = tuple(d for d in range(1, 25) if (len(neg), sum(neg)+d) not in states)
        require(missing == expected, ("residues", q, missing))
    print("residue patterns", 2*len(want))


def try_pair(a, d, conflicts):
    # Replace two old parts by two new parts at the specified extra cost.
    for x, y in combinations(a, 2):
        s = x+y+d
        for z in range(2, (s+1)//2):
            if s % z and conflicts[z] <= {x, y} and conflicts[s-z] <= {x, y}:
                return True
    return False


def row_choices(m, r, left):
    """Exponent deviations from the cheapest row of size r."""
    def extend(i, amax, bmin, slack, values):
        if i == r:
            yield left-slack, values
            return
        base = m*2**(r-i-1)*3**i
        u = 0
        while u <= amax and base*(2**u-1) <= slack:
            v = bmin
            while base*(2**u*3**v-1) <= slack:
                x = base*2**u*3**v
                yield from extend(i+1, u, v, slack-(x-base), values+(x,))
                v += 1
            u += 1
    yield from extend(0, left+1, 0, left, ())


def small_exact(prefix, d):
    """Exhaust the small excess budget after charging b per chosen slot."""
    k, b = len(prefix), prefix[-1][0]
    sizes = Counter(m for _, _, m in prefix)
    rows = []
    for m in range(1, b+d+1, 2):
        if m % 3 == 0:
            continue
        z = sizes[m]
        options = []
        r = 0
        while r == 0 or m*(2*3**(r-1)-2**(r-1)) <= b+d:
            debt = m*(3**r-2**r-3**z+2**z) - (r-z)*b
            require(debt >= 0, ("negative debt", m, r))
            if debt <= d:
                for cost, parts in row_choices(m, r, d-debt):
                    options.append((debt+cost, parts))
            r += 1
        rows.append(options)
    rows.sort(key=len)

    def search(i, slack, used):
        if i == len(rows):
            return len(used) == k and not slack
        for cost, parts in rows[i]:
            if cost > slack or len(used)+len(parts) > k:
                continue
            if all(x % y and y % x for x in parts for y in used):
                if search(i+1, slack-cost, used+parts):
                    return True
        return False
    return search(0, d, ())


def check_small(seq):
    unresolved = failures = tests = 0
    for k in range(2, 55):
        a = minimum(seq[:k])
        gap = seq[k][0]
        cap = 2*max(a)+gap
        conflicts = [{x for x in a if not (x % z and z % x)}
                     for z in range(1, cap+1)]
        conflicts.insert(0, set())
        missing = []
        for d in range(gap):
            tests += 1
            if any(insertable(x+d, a, (x,)) for x in a):
                continue
            if try_pair(a, d, conflicts):
                continue
            unresolved += 1
            if not small_exact(seq[:k], d):
                missing.append(d)
                failures += 1
        require(tuple(missing) == SMALL[k-2], ("excess", k, missing))
    require((tests, unresolved, failures) == (3344, 185, 132), "small totals")
    print("exact small totals", tests, "exhaustive residuals", unresolved, "misses", failures)


def finite_counts(limit):
    """Return the polynomials by exact sum and length, including the empty set."""
    a = [Counter() for _ in range(limit+1)]

    def visit(start, total, used):
        a[total][len(used)] += 1
        for x in range(start, limit-total+1):
            if all(x % y for y in used):
                visit(x+1, total+x, used+(x,))
    visit(1, 0, ())
    return a


def main():
    seq = slots(600)
    direct_start(seq)
    residue_test()
    check_small(seq)
    partial = 0
    ties = 0
    for k, (w, _, _) in enumerate(seq[:-1], 1):
        partial += w
        ties = ties+1 if k > 1 and w == seq[k-2][0] else 1
        for d in (0, 1, seq[k][0]-1):
            require(cut(partial+d) == (k, w, d, ties), ("cut", k, w, d))
        if w in (121, 127, 146, 154, 322, 454, 599):
            for d in range(12):
                require(local_test(w, d, ties) == small_exact(seq[:k], d),
                        ("local", k, w, d))
    print("tested cuts", len(seq)-1)
    a = finite_counts(50)
    first = [1, 1, 1, 1, 2, 1, 3, 2, 3, 4, 5, 4, 6, 7, 7, 9, 11, 12, 13, 15]
    require([sum(p.values()) for p in a[1:21]] == first, "A303362")
    for n, p in enumerate(a[1:], 1):
        require(height(n) == max([j for j in p if j >= 2] or [0]), ("h", n))
    print("direct partition checks", len(a)-1)
    print("N=19", "g", sum(a[19].values())-1, "h", height(19))


if __name__ == "__main__":
    if len(sys.argv) == 1:
        main()
    elif len(sys.argv) == 2 and sys.argv[1].isdigit() and int(sys.argv[1]) > 0:
        print(height(int(sys.argv[1])))
    else:
        raise SystemExit("usage: verify.py [positive-integer]")
