"""Exhaustive finite checks of the slow-coloring characterization."""

from itertools import combinations


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def nonempty(s):
    t = s
    while t:
        yield t
        t = (t - 1) & s


def graphs(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        adj = [0] * n
        for i, (a, b) in enumerate(pairs):
            if mask >> i & 1:
                adj[a] |= 1 << b
                adj[b] |= 1 << a
        yield adj


def values(adj):
    """Independent replies for every marked subset, with no maximality filter."""
    size = 1 << len(adj)
    count = [bin(i).count("1") for i in range(size)]
    free = [all((s >> x & 1) == 0 or (s & nb) == 0
                for x, nb in enumerate(adj)) for s in range(size)]
    replies = [[i for i in nonempty(m) if free[i]] for m in range(size)]
    total = [0] * size
    game = [0] * size
    for s in range(1, size):
        # An optimum uses label 1. Remove the first class and decrement
        # all the other positive labels to get the static recurrence.
        total[s] = count[s] + min(total[s ^ i] for i in replies[s])
        game[s] = max(count[m] + min(game[s ^ i] for i in replies[m])
                      for m in nonempty(s))
        check(total[s] <= game[s], (adj, s))
    claw = any(count[t] == 3 and free[t] for nb in adj for t in nonempty(nb))
    check((total == game) == (not claw), (adj, total, game, claw))
    return total, game, claw


def product(rows, n):
    labels = [(r, j) for r in range(len(rows)) for j in range(n)]
    return [sum(1 << v for v, (s, k) in enumerate(labels)
                if (r == s and j != k) or (j == k and (rows[r] >> s & 1)))
            for r, j in labels]


def main():
    checked = free = exceptions = 0
    for n in range(6):
        for adj in graphs(n):
            static, game, claw = values(adj)
            checked += 1
            free += not claw
            exceptions += claw and static[-1] == game[-1]
    check(checked == 1100, checked)
    print("Labeled graphs, claw-free, equality despite a claw:", checked, free, exceptions)
    s, g, claw = values([14, 1, 1, 1])
    check(claw and (s[-1], g[-1]) == (5, 6), "claw")
    s, g, claw = values(product([2, 5, 2], 3))
    check(claw and (s[-1], g[-1]) == (18, 18), "three-row path")
    boards, board_game, claw = values(product([6, 5, 3], 3))
    check(boards == board_game and not claw and len(boards) == 512, "board")
    cases = 0
    for m in range(4):
        for n in range(m, 6):
            if m*n > 10:
                continue
            for rows in graphs(m):
                static, game, _ = values(product(rows, n))
                check(static[-1] == game[-1] == m*n*(n+1)//2, (rows, n))
                cases += 1
    print("Induced 3-by-3 boards:", len(boards))
    print("Cartesian products:", cases)
    print("Claw (sum, cost) = (5, 6). Path times triangle (sum, cost) = (18, 18).")


if __name__ == "__main__":
    main()
