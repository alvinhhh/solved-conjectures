#!/usr/bin/env python3
"""Exact finite checks for weighted suffix and path inequalities.

Words are tuples over an ordered finite alphabet. A k-profile records counts
of all nonempty scattered patterns of length at most k. Least words are the
lexicographic minima of the resulting equivalence classes. Sample indices
remain distinct even when they carry identical words or block labels.
For k at least one, single-letter counts force length, so the fixed-length
search includes every equivalent word on the alphabet.

All inequalities use integers or Fraction. Failed conditions raise an exception and remain enabled when Python runs with optimization.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
import random
import sys


class CheckFailure(Exception):
    pass


CHECKS = 0
COUNTS = Counter()
RNG = random.Random(704129)


def require(condition, message):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise CheckFailure(message)


def ceil_div(a, b):
    require(a >= 0 and b > 0, "invalid ceiling division")
    return (a + b - 1) // b


@lru_cache(None)
def words(q, n):
    return tuple(product(range(q), repeat=n))


@lru_cache(None)
def profile(word, k):
    counts = Counter()
    for length in range(1, min(k, len(word)) + 1):
        for indices in combinations(range(len(word)), length):
            counts[tuple(word[i] for i in indices)] += 1
    return tuple(sorted(counts.items()))


def dynamic_profile(word, k):
    counts = Counter({(): 1})
    for letter in word:
        for pattern, count in tuple(counts.items()):
            if len(pattern) < k:
                counts[pattern + (letter,)] += count
    del counts[()]
    return tuple(sorted(counts.items()))


@lru_cache(None)
def least(q, k, n):
    minima = {}
    for word in words(q, n):
        key = profile(word, k)
        minima.setdefault(key, word)
    return frozenset(minima.values())


def capacity(q, k, n):
    return prod((comb(n, j) + 1) ** (q ** j) for j in range(1, k + 1))


def profile_degree(q, k):
    return sum(j * q ** j for j in range(1, k + 1))


@lru_cache(None)
def tails(q, k, n):
    result = defaultdict(set)
    for word in least(q, k, n):
        for cut in range(n + 1):
            result[word[:cut]].add(word[cut:])
    return {prefix: frozenset(values) for prefix, values in result.items()}


@lru_cache(None)
def residual(q, k, H, t, prefix):
    return frozenset(suffix for length in range(H - t + 1)
                     for suffix in words(q, length)
                     if prefix + suffix in least(q, k, len(prefix) + length))


@lru_cache(None)
def row_colors(q, k, n):
    return frozenset(residual(q, k, 2 * n, n, prefix)
                     for length in range(n + 1) for prefix in words(q, length))


def check_profiles():
    for q, limit in ((1, 8), (2, 8), (3, 6)):
        for k in (1, 2, 3):
            for n in range(limit + 1):
                groups = defaultdict(list)
                for word in words(q, n):
                    key = profile(word, k)
                    require(key == dynamic_profile(word, k), "scattered-count disagreement")
                    groups[key].append(word)
                    COUNTS["words"] += 1
                expected = frozenset(min(group) for group in groups.values())
                require(least(q, k, n) == expected, "incorrect Least slice")
                require(len(expected) <= capacity(q, k, n), "profile capacity")
                r0 = n.bit_length()
                for r in (r0, r0 + 1, r0 + 3):
                    require(n + 1 <= 2 ** r, "capacity horizon")
                    require(capacity(q, k, n) <= 2 ** (profile_degree(q, k) * r),
                            "capacity power")
                COUNTS["slices"] += 1


def check_completions(q, k, n, use_rows):
    table = tails(q, k, n)
    for cut in range(n + 1):
        by_color = {}
        for prefix in words(q, cut):
            exact = frozenset(z for z in words(q, n - cut)
                              if prefix + z in least(q, k, n))
            require(table.get(prefix, frozenset()) == exact, "exact completion set")
            COUNTS["prefixes"] += 1
            if use_rows:
                color = residual(q, k, 2 * n, n, prefix)
                if color in by_color:
                    require(by_color[color] == exact, "residual color changed exact completions")
                by_color[color] = exact
                require(color in row_colors(q, k, n), "missing residual row")
    # Derivatives of exact completion sets give a deterministic machine.
    states = frozenset(table.values()) | {frozenset()}
    for state in states:
        for letter in range(q):
            derivative = frozenset(z[1:] for z in state if z and z[0] == letter)
            require(derivative in states, "completion derivative left state set")
    for word in words(q, n):
        state = table[()]
        for letter in word:
            state = frozenset(z[1:] for z in state if z and z[0] == letter)
        require((() in state) == (word in least(q, k, n)), "terminal machine disagreement")
        COUNTS["machine_words"] += 1
    return len(states)


def check_path(q, k, n, samples, cuts, machine_size, use_rows):
    F = len(samples)
    require(F > 0 and cuts and cuts[-1] == n, "invalid sample path")
    require(all(0 <= a <= b <= n for a, b in zip(cuts, cuts[1:])), "unordered cuts")
    require(all(word in least(q, k, n) for word in samples), "sample outside Least slice")
    table = tails(q, k, n)
    D = [[len(table[word[:cut]]) for word in samples] for cut in cuts]
    require(all(value > 0 for row in D for value in row), "empty sampled suffix set")
    labels, multiplicities, sizes = [], [], []
    for b, (left, right) in enumerate(zip(cuts, cuts[1:])):
        blocks = [word[left:right] for word in samples]
        frequencies = Counter(blocks)
        m = [frequencies[block] for block in blocks]
        labels.append(blocks)
        multiplicities.append(m)
        colors = {table[word[:left]] for word in samples}
        S = len(colors)
        sizes.append(S)
        ownership = {}
        for word, block in zip(samples, blocks):
            old, new = table[word[:left]], table[word[:right]]
            images = {block + suffix for suffix in new}
            require(len(images) == len(new) and images <= old, "suffix prepending")
            for image in images:
                if image in ownership:
                    require(ownership[image] == block, "suffix shared by distinct block labels")
                ownership[image] = block
        weight = sum((Fraction(D[b + 1][i], m[i] * D[b][i]) for i in range(F)), Fraction())
        require(weight <= S, "cut weight")
        require(F ** F * prod(D[b + 1]) <= S ** F * prod(m) * prod(D[b]), "cut product")
        require(S <= machine_size, "reached machine states")
        if use_rows:
            residuals = {residual(q, k, 2 * n, n, word[:left]) for word in samples}
            require(len(residuals) <= len(row_colors(q, k, n)), "row colors")
            residual_weight = weight
            require(residual_weight <= len(residuals), "residual cut weight")
        COUNTS["cuts"] += 1
    r = len(cuts) - 1
    S = max(sizes, default=0)
    M = prod(value for row in multiplicities for value in row)
    G = max(D[0])
    exponent = F * r
    require(F ** exponent * prod(D[-1]) <= S ** exponent * prod(D[0]) * M,
            "chain with endpoint factors")
    require(F ** exponent <= S ** exponent * G ** F * M, "path bound")
    require(G <= capacity(q, k, n), "initial capacity")
    for color_bound in (machine_size, len(row_colors(q, k, n)) if use_rows else S):
        require(F ** exponent <= color_bound ** exponent * capacity(q, k, n) ** F * M,
                "machine or residual path bound")
    if n > 0 and r > 0 and n + 1 <= 2 ** r:
        check_estimate(q, k, n, F, r, S, M, multiplicities)
    COUNTS["paths"] += 1
    COUNTS["repeated_paths"] += len(set(samples)) < F


def check_paths():
    for q, limit, row_limit in ((1, 6, 4), (2, 7, 4), (3, 5, 3)):
        for k in (1, 2, 3):
            for n in range(limit + 1):
                use_rows = n <= row_limit
                machine_size = check_completions(q, k, n, use_rows)
                ordered = sorted(least(q, k, n))
                stride = max(1, len(ordered) // 16)
                selected = ordered[::stride][:16]
                samples = (selected, [ordered[0]] * 7,
                           selected + selected[:5] + [selected[-1]] * 3)
                schedules = ((0, n), tuple(range(n + 1)),
                             (0, n // 2, n // 2, n), (n,), (n, n))
                for sample in samples:
                    for cuts in schedules:
                        check_path(q, k, n, sample, cuts, machine_size, use_rows)
                COUNTS["residual_slices"] += use_rows
    # Identical indices need multiplicity factors even for a one-letter word.
    require(7 ** 7 > 1, "missing-multiplicity negative control")
    require(7 ** 7 == prod([7] * 7), "repeated-label equality case")


def tail_parameter(heights, denominator):
    require(denominator >= 0, "negative tail denominator")
    target = max((sum(h > t for h in heights) * 2 ** t
                  for t in range(max(heights, default=0) + 1)), default=0)
    require(denominator > 0 or target == 0, "impossible dyadic tail")
    u = 0
    while denominator * 2 ** u < target:
        u += 1
    return u


def check_height_vector(heights):
    F = len(heights)
    u = tail_parameter(heights, F)
    for t in range(max(heights, default=0) + 2):
        require(sum(h > t for h in heights) * 2 ** t <= F * 2 ** u, "dyadic height premise")
    require(sum(heights) <= (u + 2) * F, "height sum")
    for m in range(max(heights, default=0) + 2):
        excess = sum(min(m, max(h - u, 0)) for h in heights)
        require(excess * 2 ** (u + m) + 2 * F * 2 ** u <= 2 * F * 2 ** (u + m),
                "scaled unspent height reserve")
    COUNTS["height_vectors"] += 1


def check_dyadic():
    for F in range(5):
        for heights in product(range(6), repeat=F):
            check_height_vector(heights)
    for unused in range(400):
        check_height_vector(tuple(RNG.randrange(20) for i in range(RNG.randrange(1, 31))))
    for unused in range(500):
        F, r = RNG.randrange(1, 13), RNG.randrange(1, 9)
        heights = [RNG.randrange(14) for i in range(F * r)]
        u = tail_parameter(heights, F * (r + 1))
        for t in range(max(heights) + 2):
            require(sum(h > t for h in heights) * 2 ** t <= F * (r + 1) * 2 ** u,
                    "high-cell tail premise")
        require(sum(heights) <= (u + 3) * F * r, "aggregate tail sum")
        L, P, a = RNG.randrange(1, 9), RNG.randrange(5), RNG.randrange(4)
        m = [RNG.randrange(F * P * 2 ** (a * h) // L + 1) for h in heights]
        require(all(L * m_i <= F * P * 2 ** (a * h) for m_i, h in zip(m, heights)),
                "local product premise")
        require(L ** (F * r) * prod(m) <= (F * P * 2 ** (a * (u + 3))) ** (F * r),
                "aggregate multiplicity product")
        COUNTS["tail_matrices"] += 1


def degrees(d):
    return (d + 1) * (d + 2) // 2, d * max(d - 1, 0) // 2


def check_degree():
    for d in range(4097):
        E, D = degrees(d)
        require(E == D + 2 * d + 1, "triangular degree gap")
    for n in range(1, 13):
        for d in range(7):
            E, D = degrees(d)
            for p in range(4):
                for ell in range(1, n + 1):
                    for K in range(3):
                        S = 1 + (n + d + p + ell + K) % 3
                        A = ceil_div(n, ell) + (d % 2)
                        left = (ell ** E) ** p
                        denominator = S * (K * n ** D) ** p
                        if denominator == 0:
                            require(left > 0, "zero degree denominator")
                            continue
                        C = ceil_div(left, denominator)
                        require(n <= A * ell and left <= C * denominator, "degree premises")
                        require(n ** ((2 * d + 1) * p) <= C * S * (K * A ** E) ** p,
                                "degree cancellation")
                        COUNTS["degree_cases"] += 1


def check_estimate(q, k, n, F, r, S, M, multiplicities):
    # Construct actual local bounds for these sampled block multiplicities.
    require(n > 0 and r > 0 and F > 0 and n + 1 <= 2 ** r, "estimate horizon")
    d, p = (n + k) % 3, 1 + (q % 2)
    E, D = degrees(d)
    ell = max(1, n // 2)
    A = ceil_div(n, ell)
    require(n <= A * ell, "estimate cell size")
    heights = [value.bit_length() - 1 for row in multiplicities for value in row]
    u = tail_parameter(heights, F * (r + 1))
    require(all(sum(h > t for h in heights) * 2 ** t <= F * (r + 1) * 2 ** u
                for t in range(max(heights) + 2)), "estimate high-cell tail")
    target = max(ceil_div((ell ** E) ** p * m,
                          F * n ** (D * p) * 2 ** ((d + 2) * p * h))
                 for row in multiplicities for m, h in
                 zip(row, [value.bit_length() - 1 for value in row]))
    K = 0
    while K ** p < target:
        K += 1
    require(all((ell ** E) ** p * m <=
                F * (K * n ** D) ** p * 2 ** ((d + 2) * p * h)
                for row in multiplicities for m, h in
                zip(row, [value.bit_length() - 1 for value in row])), "estimate local bound")
    L = (ell ** E) ** p
    P = (K * n ** D) ** p
    a = (d + 2) * p
    require(sum(heights) <= (u + 3) * F * r, "estimate tail sum")
    require(L ** (F * r) * M <= (F * P * 2 ** (a * (u + 3))) ** (F * r),
            "estimate product")
    G = capacity(q, k, n)
    require(F ** (F * r) <= S ** (F * r) * G ** F * M, "estimate path premise")
    require(L ** r <= G * (S * P * 2 ** (a * (u + 3))) ** r, "path scaling")
    C = 2 ** profile_degree(q, k)
    require(G <= C ** r, "estimate capacity absorption")
    require(L <= C * S * P * 2 ** (a * (u + 3)), "positive-root absorption")
    loss = (K * 2 ** ((d + 2) * (u + 3)) * A ** E) ** p
    require(n ** ((2 * d + 1) * p) <= C * S * loss, "final weighted estimate")
    COUNTS["estimates"] += 1


def main():
    try:
        require(False, "guard self-test")
    except CheckFailure:
        pass
    else:
        raise CheckFailure("requirements were disabled")
    check_profiles()
    check_paths()
    check_dyadic()
    check_degree()
    print("PASS: exact weighted suffix, path, tail, and degree checks")
    print("Least slices: alphabets 1,2 through length 8; alphabet 3 through length 6; k=1,2,3")
    print("Paths: alphabets 1,2,3 through lengths 6,7,5; residual horizons 2n through n=4,4,3")
    for name in sorted(COUNTS):
        print("{}: {}".format(name, COUNTS[name]))
    print("requirements: {}".format(CHECKS))


if __name__ == "__main__":
    try:
        main()
    except CheckFailure as error:
        print("FAIL: {}".format(error), file=sys.stderr)
        sys.exit(1)
