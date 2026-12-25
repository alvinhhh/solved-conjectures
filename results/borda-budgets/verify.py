"""Finite checks of the two Borda removal-budget constructions.

Python 3.10+, standard library only. Vertices are numbered from zero.
The parameter q is the size of the independent set in a complete split
graph. We use q = 0 for the separate construction on complete graphs.
The exact defect is evaluated on the entire picking word before its terms
are compared with the prefix and suffix estimates. All comparisons are exact.
"""

from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations, product
from math import floor, isqrt

Word = tuple[int, ...]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def defect_terms(word: Word, i: int, j: int, h: int) -> tuple[list[int], list[int]]:
    """Walk and summands of arXiv:2612.02800v2, Theorem 2.1, equation (2.1)."""
    remaining = word.count(j)
    height = 0
    walk = []
    for v in word:
        if v == i:
            height -= 1
        elif v == j:
            if remaining > h:
                height += 1
            remaining -= 1
        walk.append(height)

    # Deleted target turns remain endpoint turns. Only third parties get
    # the future maximum, which can itself be strictly negative.
    terms = walk.copy()
    peak = walk[-1]
    for t in range(len(word) - 1, -1, -1):
        if walk[t] > peak:
            peak = walk[t]
        if word[t] != i and word[t] != j:
            terms[t] = peak
    return walk, terms


def check_small_words():
    """Independently maximize over all sincere source rankings on short words."""
    checks = 0
    for m in range(1, 6):
        for word in product(range(3), repeat=m):
            own = [t for t, v in enumerate(word) if v == 0]
            target = [t for t, v in enumerate(word) if v == 1]
            if not target:
                continue
            # Goods are named by pick time. Everyone else can rank them
            # chronologically, so these are the only sincerity constraints.
            best = [-m * m - 1] * (len(target) + 2)
            for scores in permutations(range(1, m + 1)):
                if any(scores[t] != max(scores[t:]) for t in own):
                    continue
                cost = sum(scores[t] for t in own)
                values = sorted(scores[t] for t in target)
                for h in range(len(best)):
                    best[h] = max(best[h], sum(values[h:]) - cost)
            for h, expected in enumerate(best):
                actual = sum(defect_terms(word, 0, 1, h)[1])
                require(actual == expected, (word, h, actual, expected))
                checks += 1
    print(f"Direct Borda enumeration: {checks} word-budget pairs passed")


def round_root(value: Fraction, step: int) -> int:
    """Least multiple of step whose square is at least value, for value > 0."""
    return step * (1 + isqrt((value.numerator - 1) // (value.denominator * step**2)))


@dataclass(frozen=True)
class PickingOrder:
    prefix: Word
    suffix: Word
    K: int
    h: int
    a: int
    b: int
    d: Fraction


def complete(n: int, m: int) -> PickingOrder:
    """Complete graph, with z = 0 and P = (1, ..., n-1)."""
    beta = Fraction((n - 2) * (n + 1), n + 2)
    d = 4 * beta / (2 * n + 1)
    h = round_root(d * m / n, 4)
    k = h // 2
    K = (m - (2 * n + 1) * k) // n
    a = floor((1 + beta / 4) * K / n)
    b = n * K // (n + 2)
    z, P = (0,), tuple(range(1, n))
    prefix = (z + P) * a + (P + z) * (b - a) + (P[::-1] + z) * (K - b)
    R = (P + P[::-1]) * (k // 2)
    return PickingOrder(prefix, R + z * (3 * k) + R, K, h, a, b, d)


def split(n: int, q: int, m: int) -> PickingOrder:
    """Complete split graph, with the last q vertices independent."""
    T = m // n
    d = Fraction(2 * (n - 2) * (n + 1), n * n + (n + 2) * q)
    h = round_root(d * T, 2)
    K = T - h
    a = floor((1 + q * d / 2) * K / n)
    P, Q = tuple(range(n - q)), tuple(range(n - q, n))
    prefix = (P + Q) * a + (Q[::-1] + P[::-1]) * (K - a)
    suffix = (P + P[::-1]) * (h // 2) + (Q + Q[::-1]) * (h // 2)
    return PickingOrder(prefix, suffix, K, h, a, a, d)


def check_parameters(n, q, m, picking_order, padding):
    K, h, a, b, d = picking_order.K, picking_order.h, picking_order.a, picking_order.b, picking_order.d
    beta = Fraction((n - 2) * (n + 1), n + 2)
    step = 2 if q else 4
    square = d * (m // n) if q else d * m / n
    require(0 < d < 2 * beta / n, "strict gap")
    require(h >= 4 and h % step == 0 and (h - step)**2 < square <= h**2, "root")
    require(0 <= a <= b < K and K * d <= h**2, "round counts")
    require(len(picking_order.prefix) == n * K and 0 <= padding < n, "length")
    budget = h + (padding > 0)
    require(max(0, budget - step - 1)**2 < d * m / n, "additive bound")
    if q:
        require(K == m // n - h and padding == m % n, "balanced totals")
        x = Fraction(n - 1) / 2 - (n + q) * d / 4
        require(n * x - 1 == q * d / 2 and a <= K * x < a + 1, "split cut")
    else:
        require((2 * n + 1) * d == 4 * beta, "complete constant")
        require(n * a <= (1 + beta / 4) * K < n * (a + 1), "first cut")
        require(n * b <= (1 + beta) * K < n * (b + 1), "second cut")
    require(len(picking_order.suffix) == n * h + (0 if q else h // 2), "suffix length")
    vertices = list(range(n))
    for start in range(0, n * K, n):
        require(sorted(picking_order.prefix[start:start + n]) == vertices, "permutation round")
    for v in range(n):
        expected = 3 * h // 2 if not q and v == 0 else h
        require(picking_order.suffix.count(v) == expected, "suffix multiplicity")


def bounds(n, q, picking_order, i, j):
    """Predicted suffix loss D and the rounded upper bound on the defect."""
    K, h, d = picking_order.K, picking_order.h, picking_order.d
    if q:
        weight = n + q if i < n - q else q
        D = (weight * h**2 + h) // 2
        # In the reverse direction the proof uses only the smaller loss,
        # including when both endpoints lie in the clique.
        coefficient = n + q if i < j else q
        error = 2 if i < j else 0
        return D, coefficient * (d * K - h**2) / 2 + error - h // 2

    beta = Fraction((n - 2) * (n + 1), n + 2)
    if i == 0:
        D = 3 * (2 * n + 1) * h**2 // 8 + 3 * h // 4
        return D, (1 + Fraction(3, 2 * n)) * beta * K + 2 - D
    if j == 0:
        D = (n + 1) * h**2 // 8 + h // 4
        return D, beta * K / 4 - D
    D = (2 * n + 1) * h**2 // 4 + h // 2
    return D, beta * K + 2 - D


def check_case(n, q, m):
    picking_order = split(n, q, m) if q else complete(n, m)
    base = picking_order.prefix + picking_order.suffix
    padding = m - len(base)
    check_parameters(n, q, m, picking_order, padding)
    word = base + tuple(range(padding))
    h, K, cut = picking_order.h, picking_order.K, len(picking_order.prefix)
    defects = []
    for i, j in permutations(range(n), 2):
        if min(i, j) >= n - q:
            continue
        walk, terms = defect_terms(base, i, j, h)
        require(walk[cut - 1] == 0 and max(walk[cut:]) <= 0, ("suffix walk", i, j))
        D, upper = bounds(n, q, picking_order, i, j)
        u = picking_order.a if q or min(i, j) == 0 else picking_order.b
        cap = (n - 1) * K - 2 * u if i < j else n * u - K
        prefix = sum(terms[:cut])
        suffix = sum(terms[cut:])
        require(suffix == -D, ("suffix", i, j, suffix, -D))
        # In the last round with j before i, third parties after i
        # contribute zero. These are the only missing units in the cap.
        last = K if i < j else u
        last_round = picking_order.prefix[(last - 1) * n:last * n]
        missing = n - 1 - last_round.index(i) if last else 0
        require(prefix == cap - missing, ("prefix", i, j, prefix, cap, missing))
        delta = prefix + suffix
        require(delta <= cap - D <= upper <= 0, ("defect", i, j, delta, cap - D, upper))

        if padding:
            new_walk, new_terms = defect_terms(word, i, j, h + 1)
            require(all(x <= y for x, y in zip(new_walk, walk)), ("padded walk", i, j))
            require(all(x <= y for x, y in zip(new_terms, terms)), ("old terms", i, j))
            require(max(new_terms[len(base):]) <= 0, ("new terms", i, j))
            padded = sum(new_terms)
            require(padded <= delta, ("padding", i, j, padded, delta))
            delta = padded
        defects.append(delta)
    require(len(defects) == n * (n - 1) - q * (q - 1), "arc count")
    return len(defects), max(defects)


def check_controls():
    """Each altered claim has a specified positive defect on a single arc."""
    path = split(3, 2, 114)
    triangle = complete(3, 104)
    F = path.prefix + path.suffix
    W = triangle.prefix + triangle.suffix
    controls = (
        ("split, one fewer removal", F, 1, 0, 3, 26),
        ("split, add an edge inside the independent set", F, 1, 2, 4, 17),
        ("complete, one fewer removal", W, 1, 0, 3, 25),
        ("complete, pad without increasing the budget", W + (0,), 1, 0, 4, 24),
    )
    for label, word, i, j, h, expected in controls:
        delta = sum(defect_terms(word, i, j, h)[1])
        require(delta == expected > 0, (label, delta, expected))
        print(f"Negative control ({label}): {i}->{j} defect {delta:+d}")


def main():
    check_small_words()
    check_controls()
    # The grid includes exact square thresholds (n=3, T=35 and T=38),
    # empty initial phases, and every residue of m modulo n.
    print("Grid: n=3..7, m=nT+r, 0<=r<n, split q=2..n-1")
    for family in ("complete", "split"):
        rounds = (10 if family == "split" else 6, 19, 34, 35, 38, 39, 127)
        totals = []
        for n in range(3, 8):
            for q in (range(2, n) if family == "split" else (0,)):
                for T in rounds:
                    for r in range(n):
                        try:
                            totals.append(check_case(n, q, n * T + r))
                        except ValueError as exc:
                            raise ValueError(f"{family} n={n} q={q} T={T} r={r}: {exc}") from exc
        print(f"{family}: T={rounds}, {len(totals)} cases, "
              f"{sum(count for count, _ in totals)} directed arcs, "
              f"largest final defect {max(delta for _, delta in totals)}")
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
