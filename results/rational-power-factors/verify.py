#!/usr/bin/env python3
"""Finite checks for the rational-power bounds, with exact arithmetic.

Run with Python 3.8 or later. The checks sample the proofs and do not
establish the universal statements.
"""

from collections import Counter
from itertools import product
from math import isqrt


def check(ok, label, *data):
    if not ok:
        raise ValueError(label, *data)


def nonneg(a, b):
    """Sign test for a + b*phi, using twice its value, 2a + b + b*sqrt(5)."""
    t = 2 * a + b
    if t >= 0:
        return b >= 0 or t * t >= 5 * b * b
    return b > 0 and t * t <= 5 * b * b


def cost2(p, v):
    """Twice the cost F(p,v) from the upper bound."""
    return (v - p) ** 2 - max(0, v - 2 * p) ** 2


def upper(w, count):
    n = len(w)
    check(nonneg(7 * (n - len(set(w))) - 14 * count, (n + 1) ** 2),
          "upper bound", w, count)


def lower(n, count):
    check(nonneg(14 * (count + n), -n * n), "lower bound", n, count)


def segment(block, shift, n):
    return (block * ((n + shift) // len(block) + 1))[shift:shift + n]


def powers(w):
    """Map each distinct rational power to its least period.

    For every matching adjacent pair of equal blocks, extend by one letter
    at a time. The first period recorded for any string is the smallest.
    """
    n = len(w)
    found = {}
    for p in range(1, n // 2 + 1):
        for i in range(n - 2 * p + 1):
            k = i + 2 * p
            if w[i:i + p] != w[i + p:k]:
                continue
            found.setdefault(w[i:k], p)
            while k < n and w[k] == w[k - p]:
                k += 1
                found.setdefault(w[i:k], p)
    return found


def small_word(w):
    n = len(w)
    N = n + 1
    factors = [{w[i:i + j] for i in range(N - j)} for j in range(N + 1)]
    C = list(map(len, factors))
    direct = {}
    for level in factors:
        for v in level:
            for p in range(1, len(v) // 2 + 1):
                if v[p:] == v[:-p]:
                    direct[v] = p
                    break
    check(direct == powers(w), "period scans disagree", w)
    upper(w, len(direct))

    # Group by the least rotation of each root. Find visibility endpoints
    # by testing every phase against the sets of distinct factors.
    groups = Counter(min(v[i:i + p] for i in range(p)) for v, p in direct.items())
    classes = []
    for root, count in groups.items():
        p = len(root)
        cycle = segment(root, 0, N + p)
        e = next(j for j in range(N)
                 if any(cycle[i:i + j + 1] not in factors[j + 1] for i in range(p)))
        check(p < e <= n and 2 * count <= cost2(p, e) + min(p, e - p),
              "class count", w, root, count, e)
        classes.append((p, e))  # Do not merge equal periods.

    b = [C[j + 1] - C[j] for j in range(N)]
    k, charges = [], []
    H = None
    for j, change in enumerate(b):
        visible = [p for p, e in classes if j < e]
        active = [p for p in visible if p <= j]
        k.append(len(active))
        charges.append(sum(min(2 * p, 2 * j + 1 - 2 * p) for p in active))
        check(k[j] <= change + 1, "cycle rank", w, j)
        if change <= 0:
            check(len(visible) <= change + 1 and all(p <= C[j] for p in visible),
                  "visibility at nonpositive change", w, j)
        pair = change == 1 and k[j] == 2
        if pair:
            s = sum(active)
            other = [p for p in visible if p > j]
            check(all(p >= s for p in other)
                  and sum(p < s + min(active) for p in other) <= 1
                  and (j < s or not other), "pair restriction", w, j)
        if H is None and (change <= 0 or (pair and sum(active) <= j)):
            H = j

    total = sum(charges)
    check(total == sum(cost2(p, e) for p, e in classes), "cost identity", w)
    check(2 * len(direct) <= total + n - C[1], "rounding allowance", w)
    check(nonneg(-7 * total, N * N), "quadratic cost", w)
    D, A = C[H], N - C[H]
    for j in range(H, N):
        check(sum(k[j:]) <= max(0, A - j), "remaining active orders", w, j)
    # The prefix allocation is 2*c times weight in doubled cost units.
    weight = sum((2 * j + 1) * b[j] for j in range(H))
    check(weight <= D * D and nonneg(12 * weight - sum(charges[:H]), -7 * weight),
          "prefix allocation", w)
    if 3 * D >= N:
        moment = sum((2 * j + 1) * k[j] for j in range(N))
        check(nonneg(2 * moment - total, -moment)
              and moment <= 2 * H * (N - H) + (A - H) ** 2, "large D", w)
    if 3 * D <= N:
        tail = sorted((e, p) for p, e in classes if H < e)
        t = tail[-1][1] if tail else 0
        if len(tail) == 2 and 2 * t <= H:
            t = H
        check(t <= D and sum(charges[H:]) <= cost2(t, A), "tail cost", w, H, t)


def patterns(w="", used=0):
    """All equality patterns through length eight, one per letter renaming."""
    yield w
    if len(w) < 8:
        for c in range(used + 1):
            yield from patterns(w + chr(97 + c), max(used, c + 1))


def envelopes():
    # Stage inequality (17), multiplied by 1000. Pairs encode a+b*phi.
    def reserve(u, v):
        a, b = 26 * u * u - 10 * u * v, 6 * u * v - 16 * u * u
        return (1000 * a, 1000 * b) if nonneg(a, b) else (0, 0)

    for x in range(1, 101):
        for y in range(1, x + 1):
            s = x + y
            a, b = reserve(x, y)
            ja = 1000 * (10 * x * y + 16 * x * x)
            jb = -1000 * (6 * x * y + 10 * x * x)
            cap = 26 * x * x
            if nonneg(ja - cap, jb):
                ja, jb = cap, 0
            if nonneg(ja - a, jb - b):
                a, b = ja, jb
            ra, rb = reserve(s, y)
            area = s * s - x * x
            G2 = cost2(x, s) + cost2(y, s) - cost2(y, x)
            check(nonneg(a + 6000 * area - 500 * G2 - ra, b - 3500 * area - rb),
                  "full stage", x, y)

    # Cumulative gap comparison (18), multiplied by 2000.
    for p in range(1, 201):
        charge = 0
        for j in range(p, 4 * p):
            z2 = 2 * j + 1
            charge += min(397 * z2, 1000 * z2 - 1650 * p, 2000 * p)
            check(charge >= 1000 * cost2(p, j + 1), "gap charge", p, j)

    # Last comparison (25), multiplied by 14.
    for N in range(1, 151):
        for D in range(N // 3 + 1):
            for t in range(D + 1):
                check(nonneg(-84 * D * D - 7 * cost2(t, N - D), N * N + 49 * D * D),
                      "final bound", N, D, t)


def parameters(n):
    # F=F_K, H=F_(K-1). Floor of (phi*n/7-H)/F + 1/2, exactly.
    K, F, H = 3, 2, 1
    while 4 * (F + H) ** 2 <= n:
        K, F, H = K + 1, F + H, F
    m = (n + isqrt(5 * n * n) - 14 * H + 7 * F) // (14 * F)
    L, P = m * F + H, m * H + F - H
    check(m >= 2 and m * m < n and 3 * L <= n and 4 * F * F <= n
          and nonneg(7 * F - 14 * L, 2 * n) and nonneg(7 * F + 14 * L, -2 * n),
          "rounded parameters", n, m, K)
    twice = 2 * n * L - 3 * L * L - 4 * L * P + 3 * P * P + L + P + m - m * m
    check(twice % 2 == 0, "integral contribution", n)
    lower(n, twice // 2)
    return K, m, twice // 2


def rotations(n):
    if n <= 8:
        block, required = "a", {}
    elif n <= 24:
        block, required = "aab", {3: 3 * n - 18}
    else:
        K, m, target = parameters(n)
        blocks = ["a", "a" * (m - 1) + "b"]
        while len(blocks) <= K:
            blocks.append(blocks[-1] + blocks[-2])
        block = blocks[-1]
        lengths = list(map(len, blocks))
        P, L = lengths[-2:]
        required = {}
        for j in range(1, K - 1):
            x, y = lengths[j:j + 2]
            required[x] = x * y - x * (x + 1) // 2
        required[P] = (L - P) * (L - P - 1) // 2
        required[L] = n * L - (5 * L * L - 3 * L) // 2
        check(sum(required.values()) == target, "construction sum", n)
        required[1] = m - 1

    shifts = range(len(block)) if n <= 100 else (0, len(block) // 2, len(block) - 1)
    for shift in shifts:
        w = segment(block, shift, n)
        if shift == 0 and n in (25, 35, 36, 99, 100):
            small_word(w)
        counts = Counter(powers(w).values())
        for p, minimum in required.items():
            check(counts[p] >= minimum, "construction period", n, shift, p, counts[p])
        total = sum(counts.values())
        lower(n, total)
        upper(w, total)
    return len(shifts)


def main():
    count = 0
    for w in patterns():
        small_word(w)
        count += 1
    for n in range(9, 13):
        for letters in product("ab", repeat=n):
            small_word("".join(letters))
            count += 1
    print("Small words and graph bounds: all equality patterns through 8 and binary lengths 9-12,", count, "cases")
    envelopes()
    print("Upper estimates: stages x <= 100, gaps p <= 200 through 4p, final comparison N <= 150")
    for n in range(25, 100001):
        parameters(n)
    print("Rounded construction parameters and lower estimate: lengths 25-100000")
    tested = sum(rotations(n) for n in range(101))
    print("Direct counts and both bounds: all construction rotations at lengths 0-100,", tested, "cases")
    for n in (255, 256, 675, 676):
        rotations(n)
    print("Three shifts each side of the depth changes at 256 and 676 passed.")
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
