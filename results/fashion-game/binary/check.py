"""Small exact checks for the binary fashion-game reductions. No dependencies."""

from itertools import product
from math import prod


def partition(weights):
    return any(
        sum(sign * weight for sign, weight in zip(signs, weights)) == 0
        for signs in product((-1, 1), repeat=len(weights))
    )


def mixed(p):
    """Make the less numerous type a singleton."""
    return 1 + max(p, 0), 1 + max(-p, 0)


def positive(weights, target, equal):
    h = len(weights)
    d = 2 * target * (sum(weights) + 1)
    b = d + target
    ps = [d - target, target] + [-b] * (h + 2)
    ps.extend(-b - 2 * target * w for w in weights)
    if not equal:
        return list(map(mixed, ps)), d
    size = max(map(abs, ps)) + 2
    return [((size + p) // 2, (size - p) // 2) for p in ps], d


def zero(weights):
    k = 2 * sum(weights) + 1
    rows = [mixed(-k - 2 * w) for w in weights] + [mixed(-k)] * len(weights)
    rows.append((sum(map(sum, rows)) + 3, 1))
    return rows


def last(weights, even):
    h, w = len(weights), sum(weights)
    q = 1 << (4 * h + 8).bit_length()
    mult = prod(range(3, 2 * q, 2))
    d = 1 + 2 * q * mult * (w + 2)
    c, low, high = mult + 1, d - q - 2, d + q
    k = d - 1 + pow(mult, -1, 2 * q) * mult
    ordinary = [k + 2 * q * mult * a for a in weights] + [k] * h
    special = q * d + c + low
    rows = [mixed(-b) for b in ordinary + [special]]
    rows += list(map(mixed, (1, c - 1, low, high)))
    big = 2 * sum(map(sum, rows)) + 1
    rows += [mixed(big)] * (q - 1 - even) + [mixed(big + 1)] * even
    rows.append(mixed(-2 * sum(map(sum, rows)) - 1))
    if not (all(min(row) == 1 for row in rows)):
        raise AssertionError('check.py failed at check 52')
    if not (sum(sum(row) % 2 == 0 for row in rows) == even):
        raise AssertionError('check.py failed at check 53')
    return rows, d


def two_color_ranges(rows, threshold):
    """Find every feasible nonnegative global difference, without scanning n.

    Keep a partial excess a*D+b = sum(delta_i) - D, and the interval
    [lo, hi] where the choices used so far are possible. D has n's parity.
    Use only the individual payoff inequalities from the two-color game.
    """
    n = sum(map(sum, rows))
    remaining = n
    states = {(-1, 0, n % 2, n)}
    for c, r in sorted(rows, key=lambda row: (row[1] > row[0], -sum(row))):
        size, p = c + r, c - r
        remaining -= size
        options = [(0, p, p + threshold, n), (0, -p, 0, -p - threshold)]
        for offset in range(threshold, 1 - threshold):
            if (n + offset - size) % 2 == 0:
                options.append((1, offset, -size - offset, size - offset))
        following = set()
        for slope, base, lower, upper in states:
            for add, value, left, right in options:
                a, b = slope + add, base + value
                lo, hi = max(lower, left), min(upper, right)
                if lo > hi:
                    continue
                # The remaining rows can contribute at most their total size.
                if a != 0:
                    step, bias = (a, b) if a > 0 else (-a, -b)
                    lo = max(lo, -((remaining + bias) // step))
                    hi = min(hi, (remaining - bias) // step)
                elif abs(b) > remaining:
                    continue
                lo += (n - lo) % 2
                hi -= (hi - n) % 2
                if lo <= hi:
                    if lo == hi:
                        a, b = 0, a * lo + b
                    following.add((a, b, lo, hi))
        states = following
    return {(lo, hi) for a, b, lo, hi in states if a == b == 0}


def direct_ranges(rows, threshold):
    """Literal vertex payoffs, used only on tiny examples."""
    players = [(i, sign) for i, (c, r) in enumerate(rows)
               for sign in [1] * c + [-1] * r]
    found = set()
    for colors in product((-1, 1), repeat=len(players)):
        if sum(colors) < 0:
            continue
        for (part, sign), color in zip(players, colors):
            payoff = sum(sign * color * other for (j, _), other
                         in zip(players, colors) if part != j)
            if payoff < threshold:
                break
        else:
            found.add(sum(colors))
    return found


def affine_max(forms):
    """Compress a pointwise maximum of ax + by + c by its slope pair."""
    best = {}
    for a, b, c in forms:
        best[a, b] = max(c, best.get((a, b), c))
    return [(a, b, c) for (a, b), c in best.items()]


def affine_sum(*families):
    terms = [(0, 0, 0)]
    for group in families:
        terms = affine_max(
            (a + u, b + v, c + w)
            for a, b, c in terms for u, v, w in group
        )
    return terms


def choose_totals(inequalities, n):
    """Solve ax + by + c <= 0 with x,y >= 0 and x+y <= n included."""
    for a, b, c in inequalities:
        if b >= 0:
            continue
        d = -b
        for r in range(d):
            # x = r + d*z, y = w + a*z
            w = -((-a * r - c) // d)
            lo, hi = 0, n
            for u, v, k in inequalities:
                slope = u * d + v * a
                base = u * r + v * w + k
                if slope < 0:
                    lo = max(lo, -(base // slope))
                elif slope > 0:
                    hi = min(hi, (-base) // slope)
                elif base > 0:
                    break
                if lo > hi:
                    break
            else:
                x, y = r + d * lo, w + a * lo
                return x, y, n - x - y
    return None


def label_totals(rows, labels, t):
    """Find column totals for prescribed 0,C,R,F labels on three colors."""
    if not (len(rows) == len(labels) and all(len(row) == 3 for row in labels)):
        raise AssertionError('check.py failed at check 163')
    n = sum(map(sum, rows))
    totals = [(1, 0, 0), (0, 1, 0), (-1, -1, n)]
    negative = [(-a, -b, -c) for a, b, c in totals]
    inequalities = negative.copy()
    lower, minus_upper = [[] for _ in totals], [[] for _ in totals]
    for (c, r), pattern in zip(rows, labels):
        s = c + r
        conformist = (n - s + t + 1) // 2
        rebel = (n - s - t) // 2
        left, right = [], []
        for label, (a, b, e) in zip(pattern, totals):
            left.append([(0, 0, int(label != "0"))])
            right.append([(0, 0, -s if label != "0" else 0)])
            if label in "RF":
                left[-1].append((a, b, e - rebel))
            if label in "CF":
                right[-1].append((-a, -b, conformist - e))
        for kind, cap in (("C", c), ("R", r)):
            indices = [i for i in range(3) if pattern[i] == kind]
            if len(indices) == 3 and s > cap:
                return None
            if len(indices) == 2:
                left[3 - sum(indices)].append((0, 0, s - cap))
            if len(indices) == 1:
                right[indices[0]].append((0, 0, -cap))
        inequalities.extend(affine_sum(*left, [(0, 0, -s)]))
        inequalities.extend(affine_sum(*right, [(0, 0, s)]))
        for j in range(3):
            k, l = (j + 1) % 3, (j + 2) % 3
            inequalities.extend(affine_sum(left[j], right[j]))
            lower[j].append(left[j] + affine_sum(right[k], right[l], [(0, 0, s)]))
            minus_upper[j].append(right[j] + affine_sum(left[k], left[l], [(0, 0, -s)]))
    for j in range(3):
        inequalities.extend(affine_sum(*lower[j], [negative[j]]))
        inequalities.extend(affine_sum(*minus_upper[j], [totals[j]]))
    return choose_totals(affine_max(inequalities), n)


def literal_label_totals(rows, labels, t):
    """Enumerate vertex colors and check the prescribed labels directly."""
    players = [(i, kind) for i, (c, r) in enumerate(rows)
               for kind in "C" * c + "R" * r]
    choices = [[j for j, label in enumerate(labels[i]) if label in (kind, "F")]
               for i, kind in players]
    required = {(i, j) for i, row in enumerate(labels)
                for j, label in enumerate(row) if label != "0"}
    solutions = set()
    for colors in product(*choices):
        if {(i, color) for (i, _), color in zip(players, colors)} != required:
            continue
        for (i, kind), color in zip(players, colors):
            score = sum(1 if color == other else -1
                        for (j, _), other in zip(players, colors) if i != j)
            if labels[i][color] == "F":
                valid = min(score, -score) >= t
            else:
                valid = (score if kind == "C" else -score) >= t
            if not valid:
                break
        else:
            solutions.add(tuple(colors.count(j) for j in range(3)))
    return solutions


def check_labels():
    samples = [
        ([(1, 1)] * 3, ["CR0", "0CR", "R0C"]),
        ([(1, 1)] * 3, ["FF0", "FF0", "FF0"]),
        ([(2, 1), (1, 1), (1, 0)], ["CFR", "FR0", "C00"]),
        ([(2, 0), (2, 0), (1, 1)], ["C00", "C00", "CR0"]),
        ([(2, 1), (0, 2), (1, 0)], ["CCF", "0RR", "0C0"]),
        ([(1, 2), (2, 0), (1, 1)], ["FFF", "CC0", "F0R"]),
        ([(2, 1), (0, 2), (1, 1)], ["CCC", "0RR", "CR0"]),
    ]
    passed = 0
    for rows, labels in samples:
        for t in (-3, -1, 0, 2):
            feasible = literal_label_totals(rows, labels, t)
            totals = label_totals(rows, labels, t)
            if not (totals in feasible if feasible else totals is None):
                raise AssertionError((rows, labels, t, feasible, totals))
            passed += bool(feasible)
    # All parts can use the same two colors on equal halves.
    large = 10 ** 70
    if not (label_totals([(large, large)] * 3, ["CR0"] * 3, 0) == (
        3 * large, 3 * large, 0
    )):
        raise AssertionError('check.py failed at check 249')
    print("Passed 28 labeled three-color checks (%d feasible) and a large binary case" % passed)


def check():
    tiny = [
        [(0, 1), (1, 2), (1, 0)],
        [(1, 1), (2, 1), (1, 2)],
        [(2, 0), (1, 1), (1, 0), (0, 2)],
        [(1, 0), (0, 1), (2, 1), (1, 1), (1, 0)],
    ]
    for rows in tiny:
        for t in (-2, -1, 0, 1, 2):
            actual = {x for lo, hi in two_color_ranges(rows, t)
                      for x in range(lo, hi + 1, 2)}
            if not (actual == direct_ranges(rows, t)):
                raise AssertionError((rows, t, actual))

    cases = [(1,), (1, 1), (1, 2), (1, 2, 3), (1, 2, 5), (2, 3, 3)]
    counts = [0, 0, 0, 0]
    for weights in cases:
        yes = partition(weights)
        for equal, t in product((False, True), (1, 2, 5)):
            rows, d = positive(weights, t, equal)
            if not (all(c > 0 and r > 0 for c, r in rows)):
                raise AssertionError('check.py failed at check 274')
            if not (not equal or len(set(map(sum, rows))) == 1):
                raise AssertionError('check.py failed at check 275')
            expect = {(d, d)} if yes else set()
            if not (two_color_ranges(rows, 1) == expect):
                raise AssertionError('check.py failed at check 277')
            if not (two_color_ranges(rows, t) == expect):
                raise AssertionError('check.py failed at check 278')
            if not (not two_color_ranges(rows, t + 1)):
                raise AssertionError('check.py failed at check 279')
            if t % 2:
                if not (two_color_ranges(rows, 0) == expect):
                    raise AssertionError('check.py failed at check 281')
            counts[0] += 1
        h = len(weights)
        b = 4 * (2 * h + 2) * (sum(weights) + 1)
        params = [b] * (h + 2) + [b + 2 * x for x in weights]
        for single in (False, True):
            rows = [(0, x) if single and i else mixed(-x)
                    for i, x in enumerate(params)]
            if not (two_color_ranges(rows, b) == ({(0, 0)} if yes else set())):
                raise AssertionError('check.py failed at check 289')
            counts[1] += 1
        rows = zero(weights)
        # The large part may have a nonzero difference even at threshold zero.
        feasible = two_color_ranges(rows, 0)
        if not (bool(feasible) == yes):
            raise AssertionError('check.py failed at check 294')
        if not (any(lo == 0 for lo, hi in feasible) == yes):
            raise AssertionError('check.py failed at check 295')
        if not (not two_color_ranges(rows, 1)):
            raise AssertionError('check.py failed at check 296')
        counts[2] += 1
        for even in (0, 2):
            rows, d = last(weights, even)
            expect = {(d, d)} if yes else set()
            if not (two_color_ranges(rows, -1) == expect):
                raise AssertionError((weights, even))
            if not (two_color_ranges(rows, 0) == (set() if even else expect)):
                raise AssertionError('check.py failed at check 302')
            if not (not two_color_ranges(rows, 1)):
                raise AssertionError('check.py failed at check 303')
            counts[3] += 1
    print("Passed 20 vertex-level comparisons and reductions by theorem", counts)


if __name__ == "__main__":
    check()
    check_labels()
