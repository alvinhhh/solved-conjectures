"""Enumerate the one-voter games using the minimum affordable MES parameter."""
from itertools import combinations, product


def actions(costs, exact):
    sizes = [1] if exact else range(1, len(costs) + 1)
    return [x for k in sizes for x in combinations(costs, k)]


def outcome(alice, bob, budget):
    # A single voter at balance b can buy cost c iff min(b, c) = c.
    # Any affordable parameter is at least c, and c itself works.
    remaining = set(alice + bob)
    balance = budget
    funded = []
    while remaining:
        choices = [c for c in remaining if min(balance, c) == c]
        if not choices:
            break
        price = min(choices)
        funded.append(price)
        remaining.remove(price)
        balance -= price
    return tuple(sum(c for c in submitted if c in funded) for submitted in (alice, bob))


def check(a, b, budget, exact, expected, equilibria):
    if len(set(a + b)) != len(a + b) or not all(0 < p <= budget for p in a + b):
        raise ValueError("The examples use distinct, individually affordable costs.")
    left, right = actions(a, exact), actions(b, exact)
    table = {(x, y): outcome(x, y, budget) for x, y in product(left, right)}
    if tuple(table.values()) != expected:
        raise RuntimeError(("payoff discrepancy", table))
    result = []
    for (x, y), (u, v) in table.items():
        moves = [("Alice", z) for z in left if table[z, y][0] > u]
        moves += [("Bob", z) for z in right if table[x, z][1] > v]
        if not moves:
            result.append((x, y))
        print(x, y, "payoffs", (u, v), "strict improvements", moves)
    if result != equilibria:
        raise RuntimeError(("unexpected equilibrium set", result))
    print(len(table), "profiles,", len(result), "equilibria")


if __name__ == "__main__":
    check((3, 5), (4, 6), 11, False,
          ((3, 4), (3, 6), (3, 4), (5, 4), (5, 6), (5, 4),
           (3, 4), (8, 0), (3, 4)), [])
    check((1, 4), (3, 5), 6, True,
          ((1, 3), (1, 5), (0, 3), (4, 0)), [])
    # Same costs, original ownership from Proposition 5.2, binary utilities.
    check((1, 3), (4, 5), 6, True,
          ((1, 4), (1, 5), (3, 0), (3, 0)), [((3,), (4,)), ((3,), (5,))])
