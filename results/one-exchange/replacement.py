"""Enumerate the remote budget game with all locations feasible.

The target is represented by its center count. Dropping target fairness
constraints gives the responding policy additional options. Each occupied
side allows a base center, a leaf center, or both. Only interchangeable
pairs and swaps within pairs are identified.
"""

from itertools import combinations_with_replacement


# A side consists of a base and its leaf. Track (activation, center count).
# Each helper is an unordered pair of sides. Helpers are interchangeable.
def require(condition, message):
    if not condition:
        raise ValueError(message)


def valid(pair):
    return any(count for _, count in pair) and all(count >= active for active, count in pair)


def canonical(pair):
    return tuple(sorted(pair))


def initial(h, spare):
    choices = [pair for pair in combinations_with_replacement([(0, i) for i in range(3)], 2) if valid(pair)]

    def fill(start, left, budget, pairs):
        if not left:
            yield (budget, pairs)
            return
        for index in range(start, len(choices)):
            pair = choices[index]
            cost = sum(count for _, count in pair) - 1
            if cost <= budget:
                yield from fill(index, left - 1, budget - cost, pairs + (pair,))

    yield from fill(0, h, spare, ())


def actions(pairs):
    priority, fresh = set(), set()
    for pair in set(pairs):
        if (0, 0) in pair:
            (priority if any(active for active, _ in pair) else fresh).add(pair)
    require(fresh, 'fresh')
    return priority or fresh


def replies(target, pairs, chosen):
    # The forced new center is in the vacant side. Either location costs one.
    # Its two old slots were empty, so the only possible local removal is opposite.
    pool = list(pairs)
    pool.remove(chosen)
    inserted = canonical(((1, 1), chosen[1]))
    if target:
        yield target - 1, tuple(sorted(pool + [inserted]))
    opposite = (chosen[1][0], chosen[1][1] - 1)
    local = canonical(((1, 1), opposite))
    if valid(local):
        yield target, tuple(sorted(pool + [local]))
    for donor in set(pool):
        for side, (active, count) in enumerate(donor):
            if count <= active:
                continue
            reduced = canonical(((active, count - 1), donor[1 - side]))
            if valid(reduced):
                others = pool.copy()
                others.remove(donor)
                yield target, tuple(sorted(others + [inserted, reduced]))


def check(n):
    h = 2 * n
    states = set(initial(h, n // 2))
    sizes, moves = [], 0
    for t in range(n + 1):
        require(states, "empty state layer")
        sizes.append(len(states))
        following = set()
        for target, pairs in states:
            require(len(pairs) == h and all(map(valid, pairs)), 'len(pairs) == h and all(map(valid, pairs))')
            require(target + sum(count for p in pairs for _, count in p) == h + n // 2, 'target + sum(count for p in pairs for _, count in p) == h + n // 2')
            require(sum(active for p in pairs for active, _ in p) == t, 'sum(active for p in pairs for active, _ in p) == t')
            require(sum((0, 0) in p and p[1][0] == 1 for p in pairs) <= 1, 'sum((0, 0) in p and p[1][0] == 1 for p in pairs) <= 1')
            require(target <= (n - t + 1) // 2, 'target <= (n - t + 1) // 2')
            if t == n:
                continue
            for chosen in actions(pairs):
                for updated in replies(target, pairs, chosen):
                    require(updated[0] <= target, 'updated[0] <= target')
                    following.add(updated)
                    moves += 1
        states = following
    require(moves, "no replies enumerated")
    print(f"N={n}  states by t={sizes}  reply branches={moves}")


if __name__ == "__main__":
    for n in range(2, 13, 2):
        check(n)
