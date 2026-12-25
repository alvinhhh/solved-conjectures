#!/usr/bin/env python3
"""Exact checks for the cost of local monotonicity of (Bz^r, PGI^r).

Source: Freixas and Kurz, "The cost of getting local monotonicity",
arXiv:1411.0944, Conjecture 1 (weighted games), its stated weakening for
strong weighted games, and sharpness of Lemmas 11 and 13 (proper and constant-sum games).

For a simple game and players i, j with i dominating j put
    d   = #{T in N\\{i,j} : T+i wins, T+j loses}         (so Bz_i - Bz_j = 2d)
    D_P = PGI_j - PGI_i.
Theorem A:  D_P <= sum over such T of (n-2-|T|) - [empty set is such a T]
                <= (n-3) d.
Theorem B ({i} losing, n >= 4):    D_P <= that sum - #{such T of size 1}
                                       <= (n-4) d.
           (proper and {i} winning: D_P <= 0, so proper games obey (n-4) d.)
Theorem C (constant-sum, n >= 5):  2 D_P <= (n-5) d.
The cost of the pair (i, j) is D_P/(D_P + 2d) if D_P > 0, else 0.

All comparisons are exact. Larger examples include a deterministic sample.
Run:  python3 -I verify.py
"""
from fractions import Fraction
from itertools import combinations_with_replacement
import sys


def require(condition, detail="inconsistent count"):
    if not condition:
        raise AssertionError(detail)


def tables(n, win):
    """Raw Banzhaf and PGI scores and the list of minimal winning coalitions."""
    full = 1 << n
    bz = [0] * n
    pgi = [0] * n
    for S in range(full):
        if not win[S]:
            continue
        minimal = True
        for x in range(n):
            if S >> x & 1 and win[S ^ (1 << x)] == 0:
                bz[x] += 1
            elif S >> x & 1:
                minimal = False
        if minimal:
            for x in range(n):
                if S >> x & 1:
                    pgi[x] += 1
    return bz, pgi


def dominates(n, win, i, j):
    bi, bj = 1 << i, 1 << j
    for T in range(1 << n):
        if T & (bi | bj):
            continue
        if win[T | bj] and not win[T | bi]:
            return False
    return True


def dsets(n, win, i, j):
    bi, bj = 1 << i, 1 << j
    return [T for T in range(1 << n)
            if not T & (bi | bj) and win[T | bi] and not win[T | bj]]


def is_proper(n, win):
    full = (1 << n) - 1
    return all(not (win[S] and win[full ^ S]) for S in range(1 << n))


def is_strong(n, win):
    full = (1 << n) - 1
    return all(win[S] or win[full ^ S] for S in range(1 << n))


def is_mwc(n, win, S):
    return bool(win[S]) and all(not (S >> x & 1) or not win[S ^ (1 << x)] for x in range(n))


def check_accounting(n, win, i, j, D):
    """Internal steps of the proof of Theorem C (constant-sum, {i} losing)."""
    bi, bj = 1 << i, 1 << j
    rest = ((1 << n) - 1) ^ bi ^ bj
    m = n - 2
    Dset = set(D)
    A = {T for T in range(1 << n) if not T & (bi | bj)
         and is_mwc(n, win, T | bj) and not is_mwc(n, win, T | bi)}
    B = {T for T in range(1 << n) if not T & (bi | bj)
         and is_mwc(n, win, T | bi) and not is_mwc(n, win, T | bj)}
    bits = [1 << x for x in range(n) if rest >> x & 1]
    r = {T: sum(1 for k in bits if T & k and (T ^ k) in Dset) for T in A}
    require(all(v >= 1 for v in r.values()))
    a = {T: [k for k in bits if not T & k and (T | k) in A] for T in D}
    X = {T: [x for x in bits if T & x and not win[(T ^ x) | bi]] for T in D}
    total = Fraction(0)
    for T in D:
        U = rest ^ T
        s = bin(T).count("1")
        require(U in Dset and 1 <= s <= m - 1)
        require(set(a[T]) <= set(X[U]) and len(a[U]) <= len(X[T]))
        for k in a[T]:
            require(r[T | k] >= 1 + len(a[U]))
        fullT = len(X[T]) == s
        if fullT:
            require(T in B)
        if s == 1:
            require(fullT)
        if len(a[U]) == s:
            require(fullT)
        if T < U:
            sigma = int(fullT) + int(len(X[U]) == m - s)
            c = (Fraction(len(a[T]), 1 + len(a[U])) + Fraction(len(a[U]), 1 + len(a[T])) - sigma)
            require(c <= m - 3, (n, i, j, T, c))
            total += c
    require(len(A) - len(B) <= total <= Fraction((m - 3) * len(D), 2))
    return 1


ACCOUNTED = [0]


def check_game(n, win, stats, weighted):
    """Check Theorems A and B for every ordered pair i dominating j."""
    bz, pgi = tables(n, win)
    proper = is_proper(n, win)
    strong = is_strong(n, win)
    for i in range(n):
        for j in range(n):
            if i == j or not dominates(n, win, i, j):
                continue
            D = dsets(n, win, i, j)
            d = len(D)
            require(bz[i] - bz[j] == 2 * d)
            DP = pgi[j] - pgi[i]
            refined = sum(n - 2 - bin(T).count("1") for T in D) - (1 if 0 in D else 0)
            require(DP <= refined, (n, i, j, "refined bound"))
            require(refined <= (n - 3) * d or n < 3, (n, i, j))
            require(DP <= max(0, (n - 3) * d), (n, i, j, "Theorem A"))
            if not win[1 << i] and n >= 4:
                r2 = sum(n - 2 - bin(T).count("1") for T in D) - sum(1 for T in D if bin(T).count("1") == 1)
                require(DP <= r2 <= (n - 4) * d, (n, i, j, "Theorem B, {i} losing"))
            if proper and win[1 << i]:
                require(DP <= 0, (n, i, j, "proper, {i} winning"))
            if proper and n >= 4:
                require(DP <= (n - 4) * d, (n, i, j, "Theorem B"))
            if proper and strong and n >= 5:
                require(2 * DP <= (n - 5) * d, (n, i, j, "Theorem C"))
                if not win[1 << i]:
                    ACCOUNTED[0] += check_accounting(n, win, i, j, D)
            cost = Fraction(DP, DP + 2 * d) if DP > 0 else Fraction(0)
            keys = ["all"]
            if proper:
                keys.append("proper")
            if strong:
                keys.append("strong")
            if proper and strong:
                keys.append("constant-sum")
            for k in keys:
                key = (n, k, weighted)
                if cost > stats.get(key, Fraction(-1)):
                    stats[key] = cost
    return bz, pgi


def weighted_game(q, w):
    n = len(w)
    win = bytearray(1 << n)
    tot = [0] * (1 << n)
    for S in range(1, 1 << n):
        low = S & -S
        tot[S] = tot[S ^ low] + w[low.bit_length() - 1]
        win[S] = tot[S] >= q
    return win


def monotone_functions(n):
    """All monotone Boolean functions on n variables as win tables."""
    if n == 0:
        return [bytes([0]), bytes([1])]
    prev = monotone_functions(n - 1)
    out = []
    for f0 in prev:
        for f1 in prev:
            if all(a <= b for a, b in zip(f0, f1)):
                out.append(f0 + f1)
    return out


def main():
    stats = {}

    # 1. Every simple game on n <= 5 players, every pair with i dominating j.
    counts = {}
    for n in range(1, 6):
        games = [f for f in monotone_functions(n) if f[0] == 0 and f[-1] == 1]
        counts[n] = len(games)
        for f in games:
            check_game(n, f, stats, False)
    require(counts == {1: 1, 2: 4, 3: 18, 4: 166, 5: 7579}, counts)
    print("simple games checked, n = 1..5:", counts)

    # 2. Weighted games with bounded integer weights, every quota.
    bounds = {2: 9, 3: 9, 4: 9, 5: 8, 6: 6, 7: 4, 8: 3, 9: 2}
    wcount = {}
    for n, B in bounds.items():
        seen = set()
        for w in combinations_with_replacement(range(B, 0, -1), n):
            for q in range(1, sum(w) + 1):
                win = weighted_game(q, w)
                key = bytes(win)
                if key in seen:
                    continue
                seen.add(key)
                check_game(n, win, stats, True)
        wcount[n] = len(seen)
    print("distinct weighted games checked (weights <= bound):", wcount)

    # 2b. Constant-sum weighted games: odd total weight, strict majority quota.
    cbounds = {5: 9, 6: 8, 7: 7, 8: 5, 9: 4}
    ccount = {}
    for n, B in cbounds.items():
        seen = set()
        for w in combinations_with_replacement(range(B, 0, -1), n):
            if sum(w) % 2 == 0:
                continue
            win = weighted_game((sum(w) + 1) // 2, w)
            key = bytes(win)
            if key in seen:
                continue
            seen.add(key)
            require(is_proper(n, win) and is_strong(n, win))
            check_game(n, win, stats, True)
        ccount[n] = len(seen)
    print("distinct constant-sum weighted games checked:", ccount)

    # 2c. Larger constant-sum weighted games from a fixed linear congruential
    #     sequence (deterministic; each game is still checked exactly).
    state = 20261225
    extra = 0
    for n, reps in ((6, 300), (7, 300), (8, 200), (9, 120), (10, 60)):
        for _ in range(reps):
            w = []
            for _x in range(n):
                state = (state * 6364136223846793005 + 1442695040888963407) % (1 << 64)
                w.append(1 + (state >> 33) % 15)
            if sum(w) % 2 == 0:
                w[0] += 1
            w.sort(reverse=True)
            win = weighted_game((sum(w) + 1) // 2, w)
            check_game(n, win, stats, True)
            extra += 1
    print("extra constant-sum weighted games (weights <= 16):", extra)
    print("ordered pairs on which the Theorem C accounting was checked:", ACCOUNTED[0])

    # 3. Extremal families and the examples printed in the paper.
    for n in range(4, 13):
        win = weighted_game(2, [2] + [1] * (n - 1))
        bz, pgi = tables(n, win)
        require((bz[0], bz[1], pgi[0], pgi[1]) == (n, n - 2, 1, n - 2))
        require(Fraction(pgi[1] - pgi[0], pgi[1] - pgi[0] + bz[0] - bz[1]) == Fraction(n - 3, n - 1))
        require(is_strong(n, win))
    for n in range(5, 13):
        win = weighted_game(2 * n - 3, [n - 1, n - 2, n - 2] + [1] * (n - 3))
        bz, pgi = tables(n, win)
        require(is_proper(n, win))
        require((bz[0], bz[1], pgi[0], pgi[1]) == (2 ** (n - 2) + 1, 2 ** (n - 2) - 1, 2, n - 2))
        require(Fraction(pgi[1] - pgi[0], pgi[1] - pgi[0] + bz[0] - bz[1]) == Fraction(n - 4, n - 2))
    for n in range(6, 13):
        win = weighted_game(2 * n - 5, [n - 2, n - 3, n - 3] + [1] * (n - 3))
        bz, pgi = tables(n, win)
        require(is_proper(n, win) and is_strong(n, win))
        require((bz[0], bz[1], pgi[0], pgi[1]) == (2 ** (n - 2) + 2, 2 ** (n - 2) - 2, 3, n - 2))
        require(Fraction(pgi[1] - pgi[0], pgi[1] - pgi[0] + bz[0] - bz[1]) == Fraction(n - 5, n - 1))
    paper = [
        (4, [4, 3, 2, 2, 1, 1], [11, 9, 5, 5, 3, 3], [1, 4, 3, 3, 3, 3]),
        (10, [10, 8, 5, 4, 4, 3, 3, 2], [28, 26, 16, 12, 12, 10, 10, 6], [1, 6, 11, 9, 9, 8, 8, 6]),
        (7, [7, 6, 6, 6, 5, 3, 3, 3, 2, 1], [24, 22, 22, 22, 20, 12, 12, 12, 8, 6], [1, 8, 8, 8, 7, 9, 9, 9, 7, 6]),
    ]
    for q, w, bz0, pgi0 in paper:
        n = len(w)
        win = weighted_game(q, w)
        bz, pgi = check_game(n, win, {}, True)
        require(bz == bz0 and pgi == pgi0, (q, w, bz, pgi))
    print("extremal families n <= 12 and the three printed examples reproduce")

    # 4. Report maxima.
    print("\nmaximum pair cost found (class, n): value   [predicted value]")
    for weighted in (False, True):
        print("  weighted games (bounded weights)" if weighted else "  all simple games")
        for cls in ("all", "strong", "proper", "constant-sum"):
            row = []
            for n in range(2, 10):
                v = stats.get((n, cls, weighted))
                if v is not None:
                    row.append(f"n={n}:{v}")
            print(f"    {cls:13s}", "  ".join(row))
    for n in range(2, 10):
        target = max(Fraction(0), Fraction(n - 3, n - 1))
        if (n, "all", True) in stats:
            require(stats[(n, "all", True)] <= target)
            if n <= 8:
                require(stats[(n, "all", True)] == target, n)
                require(stats[(n, "strong", True)] == target, n)
        if n >= 3 and (n, "proper", True) in stats:
            tp = max(Fraction(0), Fraction(n - 4, n - 2))
            require(stats[(n, "proper", True)] <= tp)
            if n <= 6:  # the extremal proper game needs weight n-1 <= bound
                require(stats[(n, "proper", True)] == tp, n)
        if (n, "constant-sum", True) in stats:
            tc = max(Fraction(0), Fraction(n - 5, n - 1))
            require(stats[(n, "constant-sum", True)] <= tc)
            if n <= 8:  # equality is reached inside the weight bounds only up to here
                require(stats[(n, "constant-sum", True)] == tc, n)
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    sys.exit(main())
