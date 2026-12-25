"""Finite cross-checks for the multipartite coloring game. Standard library only."""

from functools import lru_cache
from itertools import combinations_with_replacement
from math import ceil


def prediction(a, parts):
    """Positive singleton count, at least one triple, all other sizes >= 4."""
    if a < 1 or not parts or min(parts) != 3:
        raise ValueError("outside the formula's domain")
    n = len(parts)
    odds = sum(s % 2 for s in parts)
    saving = int(a <= odds + 1) + int(a < odds)
    potential = a + sum((s + 1) // 2 for s in parts)
    if n == 1:
        return potential - saving
    sizes = sorted(parts, reverse=True)
    large = sum(s > 3 for s in parts)
    thresholds = [
        2 * (a + n - j) - 3 + (max(0, 1 - a + sum(sizes[:j])) + 1) // 2
        for j in range(max(1, large))
    ]
    return min(potential - saving, *thresholds)


@lru_cache(maxsize=180000)
def literal(alice, free, state):
    """Play with a fixed palette until all vertices are colored.

    After sorting, a part is a pair (uncolored vertices, distinct colors
    used there). Colors used in different parts are necessarily disjoint.
    Both players may introduce a fresh color or use a local one.
    """
    if not state:
        return True
    for i, (left, used) in enumerate(state):
        if i and state[i] == state[i - 1]:
            continue
        rest = state[:i] + state[i + 1:]
        for new in (0, 1):
            if (new and not free) or (not new and not used):
                continue
            move = ((left - 1, used + new),) if left > 1 else ()
            if literal(not alice, free - new, tuple(sorted(rest + move))) == alice:
                return alice
    # An unfinished position with no legal move is a loss for Alice.
    return not alice if free or any(used for _, used in state) else False


@lru_cache(maxsize=200000)
def pool(alice, t, parts, mode):
    """Minimax count of Bob's moves inside previously opened parts."""
    if not parts:
        return 0
    openings = [s for i, s in enumerate(parts) if not i or parts[i - 1] != s]
    moves = openings + ([0] if t else [])
    if mode == "greedy" and not alice:
        moves = [0 if t else parts[-1]]
    if mode == "saving" and alice:
        if len(parts) == 1:
            moves = openings
        elif parts[0] == 1:
            moves = [0 if t else 1]
        elif t == 1:
            moves = [0]
        elif t >= 2:
            moves = openings
        else:
            moves = [next((s for s in parts if s % 2), parts[0])]
    results = []
    for s in moves:
        if s:
            i = parts.index(s)
            results.append(pool(not alice, t + s - 1, parts[:i] + parts[i+1:], mode))
        else:
            results.append(int(not alice) + pool(not alice, t - 1, parts, mode))
    return (min if alice else max)(results)


def check(condition, *info):
    if not condition:
        raise AssertionError(info)


def main():
    tests = palettes = 0
    for a in range(1, 10):
        for triples in range(1, 6):
            for d in range(5):
                for tail in combinations_with_replacement(range(4, 8), d):
                    parts = (3,) * triples + tail
                    graph = (1,) * a + parts
                    target = prediction(a, parts)
                    value = len(graph) + pool(True, 0, graph, "free")
                    check(target == value, graph, "formula", target, value)
                    check(len(graph) + pool(True, 0, graph, "greedy") == value,
                          graph, "Bob")
                    bound = a + sum(ceil(s / 2) for s in parts)
                    odd = sum(s % 2 for s in parts)
                    bound -= int(odd > a) + int(odd >= a - 1)
                    check(len(graph) + pool(True, 0, graph, "saving") <= bound,
                          graph, "Alice")
                    tests += 1
                    if sum(graph) <= 15:
                        state = tuple((s, 0) for s in graph)
                        for k in range(len(graph) - 1, target + 2):
                            check(literal(True, k, state) == (k >= target), graph, k)
                            palettes += 1
    check(prediction(3, (3, 3)) == 6, "two triples")
    check(prediction(2, (3, 3, 3, 3, 4, 4, 4)) == 14, "three large parts")
    for a, parts in [(0, (3, 4)), (3, (4, 4)), (1, (2, 3))]:
        try:
            prediction(a, parts)
        except ValueError:
            continue
        raise AssertionError(("missing domain check", a, parts))
    print(f"PASS: {tests} multipartite graphs, {palettes} fixed-palette games, 3 domain checks")


if __name__ == "__main__":
    main()
