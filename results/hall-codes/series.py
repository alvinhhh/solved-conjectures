"""Check the cyclic example directly in Z/72 and enumerate its perfect codes."""
from collections import Counter
from math import gcd


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def projected(A, d):
    return frozenset(x % d for x in A)


def periods(A, d):
    X = projected(A, d)
    return frozenset(h for h in range(d) if projected((x+h for x in X), d) == X)


def chains(A, n, exact):
    """List all aperiodic series by subgroup indices, testing T1--T3.

    At index d the quotient is Z/d. Test final equality too.
    """
    check(periods(A, n) == {0} and 0 in A, "aperiodic case required")
    divisors = [d for d in range(1, n+1) if n % d == 0]
    images = {d: projected(A, d) for d in divisors}
    stabilizers = {d: periods(A, d) for d in divisors}

    def visit(d):
        for e in divisors:
            if d <= e or d % e:
                continue
            out = images[d]
            diffs = projected((x-y for x in out for y in out), d)
            if diffs.intersection(range(0, d, e)) != {0}:
                continue
            check(len(out) == len(images[e]), "T1 and T3 disagree")
            for f in divisors:
                if e % f or (e == f and f != 1):
                    continue
                H = frozenset(range(0, e, f))
                K = stabilizers[e]
                if not H <= K or (exact and H != K):
                    continue
                if f == 1:
                    if len(images[e]) == e:
                        yield d, e, 1
                else:
                    for tail in visit(f):
                        yield (d, e) + tail

    return sorted(visit(n))


def covers(A, n):
    """Search for each partition of the group by A-translates containing A."""
    masks = [sum(1 << ((x+c) % n) for x in A) for c in range(n)]
    containing = [[c for c in range(n) if masks[c] >> i & 1] for i in range(n)]

    def visit(free, centers):
        if not free:
            yield frozenset(centers)
            return
        i = (free & -free).bit_length()-1
        for c in containing[i]:
            if masks[c] & free == masks[c]:
                yield from visit(free ^ masks[c], centers+[c])

    yield from visit(((1 << n)-1) ^ masks[0], [0])


def main():
    n = 72
    f = [0, 1, 7, 4, 1, 7, 4, 1, 7]
    A = frozenset(x for x in range(n) if x % 8 == f[x % 9])
    check(len(A) == 9 and A == projected((-x for x in A), n), "wrong directions")
    check(0 in A and 1 in A and gcd(n, *A) == 1, "not connected")
    print("A =", sorted(A))
    expected = [(72, 9, 1), (72, 18, 6, 3, 1), (72, 36, 12, 3, 1)]
    for exact in (False, True):
        found = chains(A, n, exact)
        check(found == expected, "chain mismatch")
        print("full stabilizers required" if exact else "invariance required", found)
    codes = list(covers(A, n))
    check(len(codes) == len(set(codes)) == 27, "exact cover count")
    counts = Counter()
    for B in codes:
        check({(x+b) % n for x in A for b in B} == set(range(n))
              and len(B) == 8 and 0 in B, "failed cover")
        H = periods(B, n)
        d = n // len(H)
        check(H == frozenset(range(0, n, d)), "code stabilizer")
        counts[d] += 1
    check(counts == {9: 1, 18: 2, 36: 24}, "wrong period distribution")
    print("normalized codes by index of stabilizer", sorted(counts.items()))
    for d in sorted(counts):
        B = min(sorted(b) for b in codes if len(periods(b, n))*d == n)
        print("index", d, "example", B)
    check(not list(covers(A-{1}, n)), "negative control")
    print("PASS")


if __name__ == "__main__":
    main()
