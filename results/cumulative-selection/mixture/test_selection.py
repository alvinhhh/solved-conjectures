"""Exhaustive small-instance checks for the two exact greedy rules."""
from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from random import Random

import selection


def valid_paths(rows, windows):
    """Generate every greedy tie path by direct summation, without prefix sums."""
    n = len(rows)
    scores = []
    for t in range(1, n + 1):
        column_weights = [
            sum(w * min(200, max(0, length * t - 200 * (j - t)))
                for length, w in windows)
            for j in range(t, n + 1)
        ]
        scores.append([sum(x * w for x, w in zip(row[t - 1:], column_weights)) for row in rows])

    def visit(path, unused):
        if not unused:
            yield path
            return
        step = scores[len(path)]
        best = max(step[i] for i in unused)
        for i in unused:
            if step[i] == best:
                yield from visit(path + (i,), unused - {i})

    yield from visit((), set(range(n)))


def check_matrix(rows):
    """Check all competitors via the best permutation for each horizon."""
    n = len(rows)
    values = {order: selection.rewards(rows, order) for order in permutations(range(n))}
    optimum = list(map(max, zip(*values.values())))
    counts = []
    for rule, num, den in ((selection.TWELVE, 11, 5), (selection.FOUR, 9, 4)):
        paths = list(valid_paths(rows, rule))
        if not (tuple(selection.select(rows, windows=rule)) == min(paths)):
            raise AssertionError('test_selection.py failed at check 42')
        for order in paths:
            for target, obtained in zip(optimum, values[order]):
                if not (den * target <= num * obtained):
                    raise AssertionError((rows, order))
        counts.append(len(paths))
    return counts


def main():
    for rule in (selection.FOUR, selection.TWELVE):
        # Naive scaled floating-point scores overflow into a spurious tie.
        rows = [[float(2**1015), 0], [float(2**1018), 0]]
        if not (selection.select(rows, windows=rule) == [1, 0]):
            raise AssertionError('test_selection.py failed at check 54')
        if not (selection.rewards(rows, [1, 0]) == [2**1018, 2**1018]):
            raise AssertionError('test_selection.py failed at check 55')
        # A finite sum can exceed the binary64 range even with finite entries.
        v = float(2**1023)
        if not (selection.rewards([[v, v], [v, 0]], [0, 1])[-1] == 2**1024):
            raise AssertionError('test_selection.py failed at check 58')
        for invalid in (float("inf"), float("-inf"), float("nan")):
            try:
                selection.select([[invalid]], windows=rule)
            except ValueError:
                continue
            raise AssertionError("Nonfinite input accepted")
    print("Finite-float comparison and invalid-input regressions passed.")
    count = paths = 0
    for n in range(1, 5):
        types = [row[::-1] for row in combinations_with_replacement(range(3), n)]
        for rows in combinations_with_replacement(types, n):
            paths += sum(check_matrix(rows))
            count += 1
    print("Exhaustive multisets", count, "greedy paths across both rules", paths)
    rng = Random(1137)
    for n in range(5, 8):
        for _ in range(4):
            rows = [sorted((rng.randrange(16) for _ in range(n)), reverse=True)
                    for _ in range(n)]
            check_matrix(rows)
    rows = [[Fraction(7, 3), Fraction(2, 5)], [Fraction(4, 3), Fraction(1)]]
    check_matrix(rows)
    print("Passed 12 larger integer matrices and one rational matrix.")


if __name__ == "__main__":
    main()
