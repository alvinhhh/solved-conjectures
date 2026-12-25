#!/usr/bin/env python3
"""Exact finite checks for raw Johnston and Deegan–Packel costs (Python 3.10+).

Run with python3 -IB verify.py. No packages or data files are required.

For n <= 5 we enumerate every labelled simple game and certify weightedness
or its failure. For n <= 12 we also construct both families of sharp games
directly from their weights. All comparisons use integers or fractions.
"""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, lcm


Vector = tuple[int, int, int, int]  # Banzhaf, Johnston, Public Good, Deegan–Packel
Game = list[bool]  # indexed by coalition bit mask
LABELLED_LIMIT = 5
FAMILY_LIMIT = 12


def require(condition, context):
    if not condition:
        raise ValueError(context)


def row(n, k) -> Vector:
    """The right side minus the left side of (1), multiplied by k(k+1)."""
    r = n - k - 1
    d = k * (k + 1)
    return 2 * d, 2 * (k + 1) + r, (1 - r) * d, k + 1 - r * k


def bound(n, k):
    return 1 - Fraction(n + k + 1, (k + 1) * (n - k))


def formula(n, proper=False):
    """Theorem 1, including the zero bound for an empty range."""
    values = [bound(n, k) for k in range(2 if proper else 1, n)]
    return max([Fraction(0)] + values)


def cost(gaps):
    """Solve alpha * J_gap + (1 - alpha) * D_gap >= 0 for every pair."""
    lower = Fraction(0)
    for _, j, _, d in gaps:
        require(j >= 0, ("negative Johnston gap", j, d))
        if d < 0:
            lower = max(lower, Fraction(-d, j - d))
    return lower


def check_costs(n, weighted, proper, strong):
    observed = tuple(map(cost, (weighted, proper, strong)))
    expected = (formula(n), formula(n, True), formula(n))
    require(observed == expected, ("Theorem 1", n, observed, expected))
    return observed


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]


def minor(rows, omit):
    (a, b, c), (d, e, f), (g, h, i) = (
        v[:omit] + v[omit + 1:] for v in rows
    )
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def vertices(n, proper):
    """Enumerate the vertices of the proposed region up to positive scale.

    In the simplex sum(x) = 1, each vertex has three independent active
    homogeneous constraints. Their signed minors give the common null
    direction. Orient it toward the simplex and retain feasible directions.
    """
    planes = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    planes.extend(row(n, k) for k in range(2 if proper else 1, n))
    result = set()
    for triple in combinations(planes, 3):
        x = tuple((-1)**i * minor(triple, i) for i in range(4))
        if sum(x) == 0:
            continue
        divisor = gcd(*x) * (1 if sum(x) > 0 else -1)
        x = tuple(value // divisor for value in x)
        require(all(dot(x, p) == 0 for p in triple), ("minors", triple, x))
        if all(dot(x, p) >= 0 for p in planes):
            result.add(x)
    require({(1, 0, 0, 0), (0, 1, 0, 0)} <= result, ("vertices", n, proper))
    return result


def check_region(n, proper, gaps):
    """Linearity reduces sufficiency to checking all vertices."""
    points = vertices(n, proper)
    for gap in gaps:
        for point in points:
            require(dot(point, gap) >= 0, ("Theorem 2", n, proper, point, gap))
    return len(points)


def raw_scores(n, wins: Game) -> list[Vector]:
    """Compute all four scores by deletion, in units of 1/lcm(1,...,n)."""
    scale = lcm(*range(1, n + 1))
    scores = [[0] * 4 for _ in range(n)]
    for s, winning in enumerate(wins):
        if not winning:
            continue
        critical = [i for i in range(n) if s & (1 << i) and not wins[s ^ (1 << i)]]
        h = len(critical)
        for i in critical:
            scores[i][0] += scale
            scores[i][1] += scale // h
            if h == s.bit_count():
                scores[i][2] += scale
                scores[i][3] += scale // s.bit_count()
    return [tuple(values) for values in scores]


def difference(scores, i, j) -> Vector:
    return tuple(a - b for a, b in zip(scores[i], scores[j]))


def classes(wins):
    """A reversed truth table lists the outcomes of the complements."""
    proper = strong = True
    for a, b in zip(wins, reversed(wins)):
        if a and b:
            proper = False
        if not (a or b):
            strong = False
    return proper, strong


def weight_sums(weights):
    sums = [0]
    for w in weights:
        sums += [s + w for s in sums]
    return sums


def representations(n):
    """Find witnesses with weights 0,...,5. Coverage is checked separately."""
    found = {}
    for weights in product(range(6), repeat=n):
        buckets = [0] * (sum(weights) + 1)
        for s, total in enumerate(weight_sums(weights)):
            buckets[total] |= 1 << s
        game = 0
        for quota in range(len(buckets) - 1, 0, -1):
            if buckets[quota]:
                game |= buckets[quota]
                found.setdefault(game, (weights, quota))
    return found


def matches(wins, weights, quota):
    """Reconstruct each threshold table by direct summation."""
    return all(
        won == (sum(w for i, w in enumerate(weights) if s & (1 << i)) >= quota)
        for s, won in enumerate(wins)
    )


def trades(n):
    """Pairs with the same intersection and union have equal player counts.

    Two winners cannot have the same combined weight as two losers. Each
    entry records the two possible pairs by masks of their table positions.
    """
    groups = {}
    for a, b in combinations(range(1 << n), 2):
        groups.setdefault((a & b, a | b), []).append((1 << a) | (1 << b))
    return [pair for group in groups.values() for pair in combinations(group, 2)]


def certified_nonweighted(game, certificates):
    return any(
        (game & a == a and game & b == 0) or (game & b == b and game & a == 0)
        for a, b in certificates
    )


def labelled_games():
    """Build monotone Boolean functions by splitting on the last player.

    Each game is encoded by an integer whose bit s is the outcome at s.
    Retain both constant functions for recursion, dropping them for scoring.
    """
    tables = [0, 1]
    for n in range(1, LABELLED_LIMIT + 1):
        half = 1 << (n - 1)
        tables = [lo | (hi << half) for lo in tables for hi in tables if lo & hi == lo]
        games = set(tables) - {0, (1 << (2 * half)) - 1}
        require(len(games) == len(tables) - 2, ("duplicate or missing table", n))
        yield n, games


def check_necessity(n, proper, gaps):
    """Every required inequality must occur among actual weighted pairs."""
    scale = lcm(*range(1, n + 1))
    for k in range(2 if proper else 1, n):
        target = tuple(x * scale for x in row(n, k))
        require(any(tuple(x * k * (k + 1) for x in gap) == target for gap in gaps),
                ("missing sharp gap", n, k, proper, target))


def check_labelled():
    # Regression totals for each size in the order of the seven columns after n.
    counts = [
        (1, 1, 1, 1, 1, 1, 0),
        (4, 3, 3, 4, 3, 3, 6),
        (18, 11, 11, 18, 11, 11, 78),
        (166, 80, 80, 148, 80, 80, 1236),
        (7579, 2645, 2645, 3285, 1683, 1683, 69760),
    ]
    simple, proper_simple = set(), set()
    weighted, proper_weighted, strong_weighted = set(), set(), set()
    print("Labelled games by size. Region and cost checks include smaller games.")
    print("n  simple proper strong weighted proper-W strong-W   dominant pairs   vertices W/P"
          "    costs W P S")
    for n, games in labelled_games():
        found = representations(n)
        require(found.keys() <= games, ("invalid threshold table", n))
        certificates = trades(n)
        replacements = {
            (i, j): [(t | (1 << i), t | (1 << j)) for t in range(1 << n)
                     if not t & ((1 << i) | (1 << j))]
            for i, j in permutations(range(n), 2)
        }
        this_weighted, this_proper = set(), set()
        np = ns = nwp = nws = pairs = 0
        for game in sorted(games):
            wins = [bool(game & (1 << s)) for s in range(1 << n)]
            proper, strong = classes(wins)
            np += proper
            ns += strong
            weights = None
            if game in found:
                weights, quota = found[game]
                require(matches(wins, weights, quota),
                        ("weight witness", n, game, weights, quota))
                nwp += proper
                nws += strong
            else:
                require(certified_nonweighted(game, certificates), ("unclassified", n, game))
            scores = raw_scores(n, wins)
            for (i, j), tests in replacements.items():
                dominates = all(wins[a] or not wins[b] for a, b in tests)
                ordered = weights is not None and weights[i] >= weights[j]
                require(not ordered or dominates, ("dominance", n, game, i, j))
                if not dominates:
                    continue
                pairs += 1
                gap = difference(scores, i, j)
                if weights is not None and not ordered:
                    # The opposite weight order implies mutual dominance.
                    require(gap == (0, 0, 0, 0), ("equivalent players", n, game, i, j))
                simple.add(gap)
                if proper:
                    proper_simple.add(gap)
                if ordered:
                    this_weighted.add(gap)
                    if proper:
                        this_proper.add(gap)
                    if strong:
                        strong_weighted.add(gap)
        actual = (len(games), np, ns, len(found), nwp, nws, pairs)
        require(actual == counts[n - 1], ("labelled counts", n, actual))
        vw = check_region(n, False, simple)
        vp = check_region(n, True, proper_simple)
        check_necessity(n, False, this_weighted)
        check_necessity(n, True, this_proper)
        weighted.update(this_weighted)
        proper_weighted.update(this_proper)
        w, p, s = check_costs(n, weighted, proper_weighted, strong_weighted)
        print(f"{n} {len(games):7} {np:6} {ns:6} {len(found):8} {nwp:8} {nws:8}"
              f" {pairs:16} {vw:10}/{vp}       {w} {p} {s}")


def check_family(n, k, veto):
    """Construct a weighted game and independently check its winning rule."""
    i, j = k - 1, k
    if veto:
        weights = (n,) * (k - 1) + (2,) + (1,) * (n - k)
        quota = (k - 1) * n + 2
        required = (1 << (k - 1)) - 1
        rule = [s & required == required and (bool(s & (1 << i)) or (s >> k).bit_count() >= 2)
                for s in range(1 << n)]
    else:
        weights = (k + 1,) * k + (k,) * (n - k)
        quota = k * (k + 1)
        heavy = (1 << k) - 1
        rule = [s == heavy or s.bit_count() > k for s in range(1 << n)]
    wins = [total >= quota for total in weight_sums(weights)]
    case = (n, k, "veto" if veto else "two weights")
    require(weights[i] > weights[j] and wins == rule, ("weighted rule", case))
    proper, strong = classes(wins)
    require(proper == (veto or n <= 2 * k), ("proper", case))
    require(strong == (not veto and (k == 1 or n >= 2 * k + 1)), ("strong", case))
    scores = raw_scores(n, wins)
    gap = difference(scores, i, j)
    scale = lcm(*range(1, n + 1))
    observed = tuple(Fraction(x, scale) for x in gap)
    predicted = tuple(Fraction(x, k * (k + 1)) for x in row(n, k))
    require(observed == predicted, ("equation (5)", case, observed, predicted))
    _, johnston, _, deegan = observed
    require(johnston > deegan and -deegan / (johnston - deegan) == bound(n, k),
            ("unclipped bound", case, observed))
    if (n, k) == (9, 3):
        require(observed == (2, Fraction(13, 12), -4, Fraction(-11, 12)),
                ("nine-voter gap", case, observed))
    all_gaps = {difference(scores, a, b) for a, b in permutations(range(n), 2)
                if weights[a] >= weights[b]}
    return all_gaps, proper, strong


def check_families():
    print("Sharp families by size. Costs include smaller games.")
    print(" n   two weights  veto   weighted  proper  strong")
    weighted, proper_weighted, strong_weighted = set(), set(), set()
    for n in range(1, FAMILY_LIMIT + 1):
        for veto in (False, True):
            for k in range(2 if veto else 1, n):
                gaps, proper, strong = check_family(n, k, veto)
                weighted.update(gaps)
                if proper:
                    proper_weighted.update(gaps)
                if strong:
                    strong_weighted.update(gaps)
        check_region(n, False, weighted)
        check_region(n, True, proper_weighted)
        w, p, s = check_costs(n, weighted, proper_weighted, strong_weighted)
        if n == 5:
            require((w, p) == (Fraction(1, 8), Fraction(1, 9)), ("five voters", w, p))
        if n == 9:
            require(w == Fraction(11, 24) and w > Fraction(11, 25), ("nine voters", w))
        if n == 10:
            require(w == Fraction(1, 2), ("ten voters", w))
        print(f"{n:2} {n - 1:13} {max(0, n - 2):5} {str(w):>10} {str(p):>7} {str(s):>7}")


if __name__ == "__main__":
    check_labelled()
    check_families()
    print("All finite checks passed.")
