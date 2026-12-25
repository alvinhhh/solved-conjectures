"""Finite checks for full local stability. Run with Python 3.10 or later."""

from collections import Counter
from itertools import combinations, product


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def distinct_rules():
    """Enumerate proposals literally on the two comparison examples."""
    profiles = [
        ("wyz", [("cyzw", 3), ("wcyz", 5), ("yzwc", 4)], [3, 5, 8], [3, 8, 8]),
        ("wy", [("cwy", 2), ("wyc", 3)], [2, 2], [2, 2]),
    ]
    for i, (w, votes, pareto, lexical) in enumerate(profiles):
        k = len(w)
        n = sum(weight for _, weight in votes)
        for lex, expected in ((False, pareto), (True, lexical)):
            maxima = []
            for size in range(1, k + 1):
                scores = []
                for t in combinations(votes[0][0], size):
                    score = 0
                    for order, weight in votes:
                        a = sorted(map(order.index, t))
                        b = sorted(map(order.index, w))[:size]
                        better = a < b if lex else a != b and all(x <= y for x, y in zip(a, b))
                        if better:
                            score += weight
                    scores.append(score)
                maxima.append(max(scores))
            require(maxima == expected, (i, lex, maxima))
            block = any(k * u >= j * n if lex else (k + 1) * u > j * n
                        for j, u in enumerate(maxima, 1))
            require(block == (lex != bool(i)), (i, lex, block))


def split(total, bins):
    a, b = divmod(total, bins)
    return [a + (i < b) for i in range(bins)]


def cycle(xs, start):
    return xs[start:] + xs[:start]


def mask(xs):
    return sum(1 << i for i in xs)


def instance(neighbors):
    """One existential variable and one singleton clause. Use the full constants."""
    layers = [[0, 1], [2]]
    k0, s, q = len(layers), 1, 3
    d = 4 * (k0 + s + q + 1)
    quota = 100 * k0**2 * (k0 + s + q + 1)
    k = k0 + 1 + s + 2 * d
    w, controls = [3, 4, 5], [6, 7]
    triples = [[8 + 3 * j + t for t in range(3)] for j in range(d)]
    labels = list(range(q))
    names = list(range(8 + 3 * d))
    xy = [x for group in triples for x in group[:2]]
    fixed = w + xy
    others, signals = Counter(), Counter()

    def add(votes, prefix, weight):
        used = set(prefix)
        order = tuple(prefix + [x for x in names if x not in used])
        require(sorted(order) == names and weight > 0, ("ballot", prefix, weight))
        votes[order] += weight

    for a in w:
        add(others, [a] + [b for b in fixed if b != a] + controls, quota + 1)
    for start, weight in enumerate(split(quota + 1, 2)):
        add(others, cycle(controls, start) + xy + w[1:] + w[:1], weight)

    base = (k0 + 1) * quota - k0 + 1
    starts = product(range(k0), repeat=2)
    for (i, j), weight in zip(starts, split(base, k0**2)):
        order = w[:1]
        for layer, a in zip(cycle(layers, i), cycle(w[1:], j)):
            order += layer + [a]
        add(signals, order + controls + xy, weight)
    for v in labels:
        hood = [v]
        if v < 2 and v in neighbors:
            hood.append(2)
        if v == 2:
            hood.extend(sorted(neighbors))
        veto = [controls[1 - v]] if v < 2 else []
        tail = [x for x in labels if x not in hood] + [x for x in controls if x not in veto]
        add(signals, w[:1] + veto + hood + w[1:] + tail + xy, 1)

    deficits = split(k0 * quota + q + s + 2, d)
    group_sizes = [2 * quota - e for e in deficits]
    forward = sum(group_sizes) // 2
    for triple, total in zip(triples, group_sizes):
        require(7 * quota <= 4 * total <= 8 * quota, ("triple", total))
        for start, weight in enumerate(split(total, 3)):
            order = cycle(triple, start) + [x for x in fixed if x not in triple]
            count = min(weight, forward)
            if count:
                add(others, order + controls, count)
                forward -= count
            if count < weight:
                add(others, order + controls[::-1], weight - count)

    require(forward == 0 and others.total() + signals.total() == (k + 1) * quota, "mass")
    return k, quota, fixed, controls, triples, others, signals


def improved_prefixes(order, winners, limit, weight, scores):
    """Generate increasing rank lists bounded coordinatewise by old ranks.

    Every proposal occurs at most once on one ballot. A prefix equal to
    the old one may still grow into a strict improvement.
    """
    old = [i for i, x in enumerate(order) if winners >> x & 1][:limit]
    bits = [1 << x for x in order]

    def extend(j, first, chosen, strict):
        if j == limit:
            return
        for rank in range(first, old[j] + 1):
            new = chosen | bits[rank]
            gain = strict or rank < old[j]
            if gain:
                scores[new] += weight
            extend(j + 1, rank + 1, new, gain)

    extend(0, 0, 0, False)


def support(order, winners, proposal):
    """Independent scan of rank prefixes. A common prefix is never strict."""
    need = proposal.bit_count()
    new = old = 0
    strict = False
    for x in order:
        new += proposal >> x & 1
        old += winners >> x & 1
        if new < old:
            return False
        strict |= new > old
        if new == need:
            return strict
    raise ValueError("malformed proposal")


def blocks(winners, profile):
    k, quota, _, _, _, others, signals = profile
    require(winners.bit_count() == k, "committee size")
    scores = Counter()
    # Enumerate every improvement for the nonsignal voters. Signals alone
    # can block only at sizes up to this limit, computed from their mass.
    limit = min(k, (signals.total() - 1) // quota)
    for order, weight in others.items():
        improved_prefixes(order, winners, k, weight, scores)
    for order, weight in signals.items():
        improved_prefixes(order, winners, limit, weight, scores)
    bad = {}
    for t, votes in scores.items():
        size = t.bit_count()
        if size > limit:
            if votes + signals.total() <= size * quota:
                continue
            votes += sum(u for order, u in signals.items() if support(order, winners, t))
        if votes > size * quota:
            check = sum(u for group in (signals, others) for order, u in group.items()
                        if support(order, winners, t))
            require(votes == check, ("different totals", votes, check))
            bad[t] = votes
    return bad, len(scores)


def generator_check():
    """Cross-check the enumeration and the independent scan on all small pairs."""
    order = (4, 1, 0, 3, 5, 2)
    tests = 0
    for size in range(1, len(order) + 1):
        for w in combinations(order, size):
            scores = Counter()
            improved_prefixes(order, mask(w), size, 1, scores)
            for length in range(1, size + 1):
                for t in combinations(order, length):
                    a = sorted(map(order.index, t))
                    b = sorted(map(order.index, w))[:length]
                    gain = a != b and all(x <= y for x, y in zip(a, b))
                    require(gain == support(order, mask(w), mask(t)) == scores[mask(t)],
                            (w, t, gain))
                    tests += 1
    return tests


def run():
    distinct_rules()
    comparisons = generator_check()
    total = elections = stable = veto_ties = 0
    for neighbors in ({0}, {1}, {0, 1}):
        profile = instance(neighbors)
        k, quota, fixed, controls, triples, others, signals = profile
        for bit in (0, 1):
            winners = mask(fixed + [controls[bit]])
            actual, count = blocks(winners, profile)
            expected = {mask([3, 2, bit]): 3 * quota + 1} if bit in neighbors else {}
            require(actual == expected, (neighbors, bit, actual))
            elections += 1
            stable += not actual
            total += count
            # The compatible clique blocks for every uniform choice of two
            # triple names and a mixed choice, regardless of their order.
            for offset in (0, 1, 2, None):
                elected = [3, 4, 5, controls[bit]]
                for j, triple in enumerate(triples):
                    elected += cycle(triple, j % 3 if offset is None else offset)[:2]
                for label in neighbors:
                    t = mask([3, 2, label])
                    score = sum(u for voters in (signals, others) for order, u in voters.items()
                                if support(order, mask(elected), t))
                    require(score == 3 * quota + (label == bit), ("veto", score))
                    veto_ties += label != bit
            # Replace a forced winner by a graph label. Its missing name must block.
            for out in (3, controls[bit], triples[0][0]):
                mutated = (winners ^ (1 << out)) | 1
                require(any(sum(u for order, u in others.items()
                                if support(order, mutated, 1 << x)) > quota
                            for x in (out, triples[0][2])), ("singleton", out))
    require(stable == 2 and veto_ties > 0, "missing cases")
    print("Two rule separations and", comparisons, "rank comparisons passed")
    print(elections, "committee tests at", k, "seats and", (k + 1) * quota,
          "voters,", stable, "fully stable")
    print(total, "distinct proposals tallied across tests,", veto_ties, "exact quota ties")
    print(3 * elections, "forced-seat mutations rejected")


if __name__ == "__main__":
    run()
