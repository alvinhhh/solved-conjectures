"""Exact finite checks of the ascent/descent flip inequalities.

A word in A,D,* prescribes adjacent ascents, descents, or free comparisons.
Its kth coefficient counts permutations with k descents at free positions.
For each D-to-A flip from g to h, check h[k+1]*g[k] > h[k]*g[k+1]
for 0 <= k < the number of free positions.  For A,* words also check
h[i]/h[r-i] is strictly increasing when both fixed and free positions
exist, and constant when all positions are free (r is the free count).
Rank insertion checks every word through n=10; independent enumeration of
all permutations verifies every coefficient through n=7.  Every single
D-to-A flip and every all-A reciprocal-ratio inequality is checked exactly.
These finite checks do not prove the assertion for arbitrary n.

Run with python3 -IBO verify.py.  Only the Python standard library is used.
"""

from itertools import permutations
from time import perf_counter


MAX_N = 10
BRUTE_MAX_N = 7


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def append_rank(rows, letter):
    """Append one value, indexed by its rank among the enlarged permutation.

    rows[i][k] counts prefixes whose last value has zero-based rank i.
    If the new value has rank j, an ascent occurs exactly when i < j;
    otherwise a descent occurs.  Summing prefix/suffix rows implements the
    recurrence, adding one to k only for a descent at a free position.
    """
    old_width = len(rows[0])
    totals = [sum(row[k] for row in rows) for k in range(old_width)]
    prefix = [0] * old_width
    result = []
    for j in range(len(rows) + 1):
        if letter == "A":
            new_row = tuple(prefix)
        elif letter == "D":
            new_row = tuple(totals[k] - prefix[k] for k in range(old_width))
        elif letter == "*":
            new_row = tuple(
                (prefix[k] if k < old_width else 0)
                + (totals[k - 1] - prefix[k - 1] if k else 0)
                for k in range(old_width + 1)
            )
        else:
            raise ValueError("Unknown comparison letter")
        result.append(new_row)
        if j < len(rows):
            for k in range(old_width):
                prefix[k] += rows[j][k]
    return tuple(result)


def coefficients(rows):
    return tuple(sum(row[k] for row in rows) for k in range(len(rows[0])))


def brute_counts(n, words):
    """Independently inspect adjacent entries of every permutation."""
    masks = []
    for permutation in permutations(range(n)):
        masks.append(sum(
            1 << j for j in range(n - 1)
            if permutation[j] > permutation[j + 1]
        ))
    for (word, expected) in words.items():
        forced = sum(1 << j for j, letter in enumerate(word) if letter != "*")
        descents = sum(1 << j for j, letter in enumerate(word) if letter == "D")
        free = sum(1 << j for j, letter in enumerate(word) if letter == "*")
        actual = [0] * (free.bit_count() + 1)
        for mask in masks:
            if mask & forced == descents:
                actual[(mask & free).bit_count()] += 1
        require(tuple(actual) == expected,
                f"Brute mismatch at n={n}, word={word!r}: {actual} != {expected}")
    return len(masks)


def check_inequalities(n, words):
    flips = flip_inequalities = ratio_inequalities = 0
    for (word, g) in words.items():
        require(all(value > 0 for value in g),
                f"Nonpositive coefficient at n={n}, word={word!r}")
        r = word.count("*")
        require(len(g) == r + 1, f"Wrong coefficient count: {word!r}")
        for position, letter in enumerate(word):
            if letter != "D":
                continue
            changed = word[:position] + "A" + word[position + 1:]
            h = words[changed]
            flips += 1
            for k in range(r):
                left, right = h[k + 1] * g[k], h[k] * g[k + 1]
                require(left > right,
                        f"Flip failed at n={n}, word={word!r}, "
                        f"position={position}, k={k}: {left} <= {right}")
                flip_inequalities += 1
        if "D" not in word:
            # h[i]/h[r-i] < h[i+1]/h[r-i-1], without division.
            # With no forced comparisons, complementation gives equality.
            for i in range(r):
                left = g[i + 1] * g[r - i]
                right = g[i] * g[r - i - 1]
                strict = "A" in word
                require(left > right if strict else left == right,
                        f"Reciprocal ratio failed at n={n}, "
                        f"word={word!r}, i={i}: {left}, {right}")
                ratio_inequalities += 1
    return flips, flip_inequalities, ratio_inequalities


def main():
    started = perf_counter()
    layer = {"": ((1,),)}
    total_words = total_brute_words = total_permutations = 0
    total_flips = total_flip_inequalities = total_ratio_inequalities = 0
    for n in range(1, MAX_N + 1):
        words = {word: coefficients(rows) for word, rows in layer.items()}
        require(len(words) == 3 ** (n - 1), f"Missing words at n={n}")
        total_words += len(words)
        if n <= BRUTE_MAX_N:
            total_permutations += brute_counts(n, words)
            total_brute_words += len(words)
        flips, flip_inequalities, ratio_inequalities = check_inequalities(n, words)
        total_flips += flips
        total_flip_inequalities += flip_inequalities
        total_ratio_inequalities += ratio_inequalities
        print(f"n={n}: words={len(words)}, flips={flips}, "
              f"strict_flip_inequalities={flip_inequalities}, "
              f"ratio_checks={ratio_inequalities}, "
              f"brute={'yes' if n <= BRUTE_MAX_N else 'no'}, "
              f"elapsed={perf_counter() - started:.3f}s", flush=True)
        if n < MAX_N:
            next_layer = {}
            for (word, rows) in layer.items():
                for letter in "AD*":
                    next_layer[word + letter] = append_rank(rows, letter)
            layer = next_layer
    print(f"PASS: dp_words={total_words}, brute_words={total_brute_words}, "
          f"enumerated_permutations={total_permutations}, "
          f"flips={total_flips}, strict_flip_inequalities={total_flip_inequalities}, "
          f"ratio_checks={total_ratio_inequalities}, "
          f"runtime={perf_counter() - started:.3f}s", flush=True)


if __name__ == "__main__":
    main()
