"""Exact, finite tests of the search and rounding lemmas. Python 3.9+."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import prod


def check(ok):
    if not ok:
        raise ArithmeticError("failed check")


def subsets(pool, r):
    return map(frozenset, combinations(pool, r))


def prefixes():
    tested = heavy = multiple = 0
    for n in range(1, 8):
        for w in combinations_with_replacement(range(5, 0, -1), n):
            for j in range(1, n + 1):
                for s in combinations(range(n), j):
                    for q in (2, 4, 6):
                        tested += 1
                        if q * sum(w[i] for i in s) <= sum(w):
                            continue
                        heavy += 1
                        first = next(t for t in range(1, j + 1) if s[t-1] < q*t)
                        multiple += first > 1
                        check(set(s[:first]) <= set(range(min(n, q*first))))
    check(multiple > 0)
    return tested, heavy, multiple


def binary_bases(columns):
    # Columns are bit vectors. Build spans by doubling under XOR.
    lists = [frozenset()]
    for r in range(1, len(columns)+1):
        new = []
        for B in subsets(range(len(columns)), r):
            span = {0}
            for e in B:
                span |= {v ^ columns[e] for v in span}
            if len(span) == 2**r:
                new.append(B)
        if not new:
            break
        lists = new
    return lists


def distance(n, bases):
    tested = passed = 0
    for A in bases:
        for O in bases:
            R = len(O-A)
            for C in bases:
                if len(O-C) < R:
                    continue
                d = len(A-C)
                for B in bases:
                    X = B ^ A
                    check(len(B-C) == len(B-A) + d - len(X & (C ^ A)))
                    # The largest shared forced set gives the fewest residual hits.
                    F = X & (O ^ A)
                    check(len(F & (C ^ A)) <= min(d, 2*R))
                    for b in (2, 3):
                        t = max(2*R, d) // (4*b) + 1
                        z = 2 * (4*(n+1))
                        score = sum(Q(z**len(X & (T-F)), z**t) for T in (A-C, C-A))
                        tested += 1
                        if R-len(B-A)+(n+1)*score <= Q(1, 2):
                            passed += 1
                            check(len(B-A) >= R and b*len(B-C)+R >= b*R)
    return tested, passed


def merges(n, bases):
    # Try every two-basis merge, with unequal masses and both kinds of factors.
    family = set(bases)
    steps = 0
    for A in bases:
        T = set(range(n)) - A
        for U, V in combinations(bases, 2):
            def potential(X, Y):
                counts = [2*(e in X)+3*(e in Y) for e in range(n)]
                return (prod(5 + 6*counts[e] for e in T)
                        + prod(5 + 6*(5-counts[e]) for e in A)
                        + prod(40 - counts[e] for e in T)
                        - sum(counts[e] for e in T))
            common, allowed = U & V, U | V
            while U != V:
                before = potential(U, V)
                e = min(U-V)
                f = next(i for i in sorted(V-U)
                         if (U-{e}) | {i} in family and (V-{i}) | {e} in family)
                L, H = (U-{e}) | {f}, (V-{f}) | {e}
                check(5*before >= 3*potential(L, V) + 2*potential(U, H))
                U, V = min(((L, V), (U, H)), key=lambda p: potential(*p))
                check(common <= U <= allowed and common <= V <= allowed)
                check(potential(U, V) <= before)
                steps += 1
    return steps


def doubling():
    cases = steps = 0
    for q in (2, 4, 6, 10, 18):
        for n in range(q, 5*q+1):
            L = (2*n-1).bit_length()
            weights = [1]*n
            for _ in range(q*L):
                W = sum(weights)
                # Take a maximum-cardinality light prefix in increasing weight.
                used = 0
                for i in sorted(range(n), key=weights.__getitem__):
                    if (used+weights[i])*q > W:
                        break
                    used += weights[i]
                    weights[i] *= 2
                check(q*(sum(weights)-W) <= W)
                steps += 1
            check(max(weights) < 2**(3*L))
            cases += 1
    return cases, steps


if __name__ == "__main__":
    print("prefix tests, heavy, nonsingleton first batch", *prefixes())
    families = [(0, [frozenset()]), (4, list(subsets(range(4), 2))),
                (6, binary_bases([1, 2, 3, 4, 5, 6])),
                (7, binary_bases([0, 1, 1, 2, 3, 4, 4]))]
    for n, bases in families:
        print("size, bases, distance tests, certificates, merges",
              n, len(bases), *distance(n, bases), merges(n, bases))
    print("doubling cases, light rounds", *doubling())
