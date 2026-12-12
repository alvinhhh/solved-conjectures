"""Direct labelled-permutation checks for the simultaneous splitting theorem."""
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from math import factorial, prod


def partitions(weight, lower=1):
    if not weight:
        yield ()
    for first in range(lower, weight + 1):
        for tail in partitions(weight - first, first):
            yield (first,) + tail


@cache
def enumerate_orders(weights, m):
    """Count every quota crossed by a marked label and record active sets."""
    total = sum(weights) + m
    hits = [0] * (total + 1)
    active_sets = [{} for _ in range(m + 1)]
    for order in permutations(range(-m, len(weights))):
        weight = unit_count = mask = 0
        for label in order:
            if label < 0:
                weight += 1
                unit_count += 1
                hist = active_sets[unit_count]
                hist[mask] = hist.get(mask, 0) + 1
            else:
                after = weight + weights[label]
                for quota in range(weight + 1, after + 1):
                    hits[quota] += 1
                weight = after
                mask |= 1 << label
    count = factorial(len(weights) + m)
    power = [Fraction(n, count) for n in hits]
    capped = [None]
    for q in range(1, m + 1):
        mean = cap = 0
        for mask, multiplicity in active_sets[q].items():
            active = tuple(w for i, w in enumerate(weights) if mask >> i & 1)
            x = sum(active)
            gain = min(1, Fraction(x, q))
            boundary = enumerate_orders(active, q - 1)[0][q] if x else Fraction(0)
            assert gain <= 2 * boundary and boundary <= gain
            mean += multiplicity * boundary
            cap += multiplicity * gain
        assert mean / count == power[q]
        capped.append(Fraction(cap, count))
    for q in range(m + 1, sum(weights) + 1):
        assert power[q] >= Fraction(total + 1, 2 * total)
    return power, capped


def check_representatives(original, groups):
    fragments = sum(groups, ())
    offsets = [sum(map(len, groups[:i])) for i in range(len(groups))]
    choices = []
    for local in product(*(range(len(g)) for g in groups)):
        indices = tuple(start + j for start, j in zip(offsets, local))
        chance = prod(Fraction(fragments[k], a) for k, a in zip(indices, original))
        choices.append((indices, chance))
    assert sum(p for _, p in choices) == 1
    for mask in range(1 << len(fragments)):
        split = sum(w for i, w in enumerate(fragments) if mask >> i & 1)
        restored = sum(p * sum(a for i, a in zip(indices, original) if mask >> i & 1)
                       for indices, p in choices)
        assert restored == split
    return 1 << len(fragments)


def main():
    profiles = games = quotas = chains = choices = 0
    for weight in range(2, 9):
        for original in partitions(weight, 2):
            for groups in product(*(tuple(partitions(a)) for a in original)):
                fragments = sum(groups, ())
                if len(fragments) > 7:
                    continue
                profiles += 1
                choices += check_representatives(original, groups)
                for m in range(min(4, 7 - len(fragments)) + 1):
                    old, before = enumerate_orders(original, m)
                    new, after = enumerate_orders(tuple(sorted(fragments)), m)
                    games += 1
                    for q in range(1, weight + m + 1):
                        assert old[q] <= 2 * new[q]
                        quotas += 1
                        if q <= m:
                            assert old[q] <= before[q] <= after[q] <= 2 * new[q]
                            chains += 1
    assert (profiles, games, quotas, chains, choices) == (258, 906, 7618, 1353, 8642)
    for original in ((), (1,), (1, 2), (1, 1, 3)):
        for m in range(4):
            assert enumerate_orders(original, m) == enumerate_orders((0,) + original, m)
    print(f"Passed {profiles} profiles, {games} games and {quotas} quota comparisons.")
    print(f"Passed {chains} active-set bounds, {choices} representative identities and 16 dummy checks.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so every assertion is checked.")
    main()
