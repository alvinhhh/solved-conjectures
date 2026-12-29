"""Finite palette check for Open Problem 1, arXiv:2304.12073v2, p. 10."""

from functools import cache


def partitions(n, largest):
    if n == 0:
        yield ()
    for size in range(1, min(n, largest) + 1):
        for rest in partitions(n - size, size):
            yield (size,) + rest


def score(parts):
    """Count Bob's extra colours through the opening of the last part."""
    n = sum(parts)

    @cache
    def play(unopened, left):
        if not unopened:
            return 0
        bob = (n - left) % 2
        values = [play(unopened[:i] + unopened[i + 1:], left - 1)
                  for i in range(len(unopened))]
        if left > sum(unopened):
            values.append(bob + play(unopened, left - 1))
        return (max if bob else min)(values)

    return play(parts, n)


def targets(parts, vacant, last):
    """Part indices allowed by B1′ after Alice played in part last."""
    if vacant[last]:
        return {last}
    partial = [i for i, r in enumerate(parts) if 0 < vacant[i] < r]
    if partial:
        fewest = min(vacant[i] for i in partial)
        return {i for i in partial if vacant[i] == fewest}
    unopened = [i for i, r in enumerate(parts) if vacant[i] == r]
    largest = max(parts[i] for i in unopened)
    size = largest if largest >= 3 else min(parts[i] for i in unopened)
    return {i for i in unopened if parts[i] == size}


def winners(parts, q):
    """Can Alice win unrestricted, and if she can also resolve Bob's B1′ ties?"""
    part = tuple(i for i, r in enumerate(parts) for _ in range(r))
    neighbours = [tuple(w for w, j in enumerate(part) if j != i) for i in part]
    colours = set(range(1, q + 1))

    @cache
    def visit(board, last):
        # Zero denotes a vacant vertex. Only Bob needs Alice's last part.
        if 0 not in board:
            return True, True
        vacant = [0] * len(parts)
        moves = []
        for v, c in enumerate(board):
            if c:
                continue
            legal = colours.difference(board[w] for w in neighbours[v])
            if not legal:
                return False, False
            vacant[part[v]] += 1
            moves.extend((v, a) for a in legal)

        bob = last is not None
        if bob:
            allowed = targets(parts, vacant, last)
            fresh = colours.difference(board)
        free, rule = [], []
        for v, a in moves:
            child = board[:v] + (a,) + board[v + 1:]
            x, y = visit(child, None if bob else part[v])
            free.append(x)
            # With no fresh colour, legality forces reuse within this part.
            if not bob or (part[v] in allowed and (not fresh or a in fresh)):
                rule.append(y)

        if not bob:
            return any(free), any(rule)
        optimal = all(free)
        if not rule or any(result != optimal for result in rule):
            raise AssertionError((parts, q, board, last, optimal, rule))
        return optimal, any(rule)

    result = visit((0,) * len(part), None)
    visit.cache_clear()
    return result


def verify():
    # Extra cases exercise the singleton exception and tied large openings.
    cases = [(p, q) for n in range(1, 6) for p in partitions(n, n)
             for q in range(1, n + 1)]
    cases.extend([((2, 2, 1, 1), 4), ((3, 2, 1), 3),
                  ((3, 3, 1), 3)])
    for parts, q in cases:
        threshold = len(parts) + score(parts)
        expected = q >= threshold
        actual = winners(parts, q)
        if actual != (expected, expected):
            raise AssertionError((parts, q, threshold, actual))
    print(f"PASS for {len(cases)} graph and palette pairs")


if __name__ == "__main__":
    verify()
