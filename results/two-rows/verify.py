"""Finite checks of the four-type constructions. Run with Python 3.10+."""

from collections import Counter
from itertools import accumulate, product
from typing import NamedTuple


class Game(NamedTuple):
    capacity: tuple
    prices: tuple
    threshold: int
    maximal: tuple
    wins: tuple
    losses: tuple


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def game(m, r, p):
    h = m - 2
    extra = int(r > 3)
    q = max(1, r - 3)
    k = p * (m - 1)
    mid = p * h + 1 + extra
    low = (k - 1) * mid - p
    capacity = (q * h, k, k + 1 + extra, k + extra)
    prices = (low + mid + p, low + mid, low + 1, low)
    threshold = (k + extra) * low + k * mid
    e = (h, k - 1 - h, 1 + extra, 0)
    a = (0, 1, p, k + extra - p)
    b = (0, 0, k + 1 + extra, 0)
    c = (0, k, 0, extra)
    d = (1, 0, 0, k + extra)
    x = (0, 0, k + extra, 1)
    maximal = [e, a, x]
    if extra:
        maximal.append((q * h, k - q * h, 0, 0))
        for s in range(2, q + 1):
            maximal.append((s * h, k - s * (h + 1), s + 1, 0))
    return Game(capacity, prices, threshold, tuple(maximal), (e, a), (b, c, d))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def fits(v, sizes):
    return len(v) == 4 and all(0 <= i <= n for i, n in zip(v, sizes, strict=True))


def upgrade(v, i):
    # Replacing a stronger supporter by a weaker one promotes an omission.
    out = list(v)
    out[i] += 1
    out[i + 1] -= 1
    return tuple(out)


def win(g, v):
    cost = dot(g.prices, v)
    return cost < g.threshold or (cost == g.threshold and v in g.wins)


def profile_check(g, r):
    require(len(g.capacity) == len(g.prices) == 4 and min(g.capacity) > 0, "capacities")
    w = g.prices
    require(w[0] > w[1] > w[2] > w[3] > 0, "prices")
    require(0 < g.threshold < dot(g.capacity, w), "endpoints")
    require(len(set(g.maximal)) == len(g.maximal) == r, "row count")
    ties = set(g.wins + g.losses)
    require(len(ties) == 5 and len(g.wins) == 2 and len(g.losses) == 3, "tie count")
    for v in ties:
        require(fits(v, g.capacity) and dot(w, v) == g.threshold, "claimed tie")
    for v in g.maximal:
        require(fits(v, g.capacity) and win(g, v), "winning row")
    prefixes = [tuple(accumulate(v)) for v in g.maximal]
    for i, v in enumerate(prefixes):
        for j, u in enumerate(prefixes):
            if i != j:
                require(any(x > y for x, y in zip(v, u, strict=True)), "redundant row")
    for i in range(3):
        witness = upgrade(g.wins[1], i)
        require(fits(witness, g.capacity) and not win(g, witness), "adjacent classes")
    visits = 0
    for v in product(*(range(n + 1) for n in g.capacity)):
        visits += 1
        value = dot(w, v)
        require((value == g.threshold) == (v in ties), "missing tie")
        z, b, c, a = v
        s = z + b
        t = s + c
        size = t + a
        in_downset = any(z <= Z and s <= S and t <= T and size <= N
                         for Z, S, T, N in prefixes)
        by_price = value < g.threshold or (value == g.threshold and v in g.wins)
        require(in_downset == by_price, "down-set disagrees with prices")
    return visits


def participants(g, omissions, expected):
    labels = [0] * 4
    voters = {(i, j) for i, n in enumerate(g.capacity) for j in range(n)}
    occurrences = Counter()
    for v in omissions:
        missing = set()
        for i, count in enumerate(v):
            for _ in range(count):
                person = (i, labels[i])
                require(person not in missing, "duplicate voter")
                missing.add(person)
                labels[i] = (labels[i] + 1) % g.capacity[i]
        present = voters - missing
        reconstructed = tuple(n - sum(x == i for x, _ in present)
                              for i, n in enumerate(g.capacity))
        require(reconstructed == v and win(g, reconstructed) == expected, "decision")
        occurrences.update(present)
    return occurrences


def trade_check(g, m):
    e, a = g.wins
    b, c, d = g.losses
    left, right = [e] + [a] * (m - 1), [b, c] + [d] * (m - 2)
    require(participants(g, left, True) == participants(g, right, False), "voter balance")
    # Enumerate all possible multiplicities on both sides without using the formula.
    for length in range(1, 2 * m + 1):
        winning = {tuple(i * x + (length - i) * y for x, y in zip(e, a, strict=True)): i
                   for i in range(length + 1)}
        matches = []
        for i in range(length + 1):
            for j in range(length - i + 1):
                l = length - i - j
                candidate = tuple(i * x + j * y + l * z for x, y, z in zip(b, c, d, strict=True))
                if candidate in winning:
                    matches.append((winning[candidate], i, j, l))
        u, rem = divmod(length, m)
        expected = [] if rem else [(u, u, u, (m - 2) * u)]
        require(matches == expected, "trade length or multiplicities")


def self_test():
    g = game(4, 3, 1)
    other = game(5, 3, 1)
    cases = [
        (g._replace(capacity=(0, 3, 4, 3)), "capacities"),
        (g._replace(prices=(9, 9, 6, 5)), "prices"),
        (g._replace(threshold=0), "endpoints"),
        (g._replace(threshold=g.threshold + 1), "claimed tie"),
        (g._replace(maximal=g.maximal[:2]), "row count"),
        (g._replace(losses=g.losses[:2]), "tie count"),
        (g._replace(maximal=(*g.maximal[:2], (0, 0, 0, 0))), "redundant row"),
        (other._replace(maximal=(*other.maximal[:2], (0, 0, 3, 2))), "down-set disagrees with prices"),
        (g._replace(wins=(g.wins[0], g.losses[0]), losses=(g.wins[1], *g.losses[1:])),
         "winning row"),
    ]
    for changed, verdict in cases:
        try:
            profile_check(changed, 3)
        except ValueError as exc:
            require(str(exc) == verdict, f"expected {verdict}, got {exc}")
        else:
            raise ValueError(f"missed {verdict}")
    try:
        trade_check(g, 5)
    except ValueError as exc:
        require(str(exc) == "voter balance", "wrong balance failure")
    else:
        raise ValueError("wrong m accepted")
    print(f"rejected {len(cases) + 1} mutations")


def main():
    self_test()
    examples = [(m, r, 2 if m == 3 else 1) for m in range(3, 11) for r in (3, 4)]
    examples += [(m, 3, 2) for m in range(4, 7)]
    examples += [(m, r, 2 * r - 5) for r in range(4, 8) for m in range(3, 10 - r + 1)]
    visits = 0
    for m, r, p in examples:
        g = game(m, r, p)
        count = profile_check(g, r)
        trade_check(g, m)
        print(f"m={m} r={r} p={p} voters={sum(g.capacity)} profiles={count}")
        visits += count
    print(f"passed {len(examples)} games, {visits} profiles")


if __name__ == "__main__":
    main()
