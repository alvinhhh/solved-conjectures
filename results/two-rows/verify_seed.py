"""Finite checks for the type-extension problem, using named coalitions."""

from collections import Counter
from itertools import accumulate, combinations_with_replacement, product


def check(condition, message):
    if not condition:
        raise ValueError(message)


def dominates(x, y):
    return all(a >= b for a, b in zip(accumulate(x), accumulate(y), strict=True))


def game(sizes, rows):
    """Check the generating antichain and the intrinsic classes independently."""
    profiles = list(product(*(range(n + 1) for n in sizes)))
    winners = [p for p in profiles if any(dominates(p, row) for row in rows)]
    minimal = {p for p in winners if not any(
        p != q and dominates(p, q) for q in winners
    )}
    check(len(rows) == len(minimal) and set(rows) == minimal, "incorrect rows")
    masks = []
    classes = []
    for index, size in enumerate(sizes):
        masks.append(((1 << size) - 1) << len(classes))
        classes.extend([index] * size)
    winning_profiles = set(winners)
    table = [tuple((mask & group).bit_count() for group in masks) in winning_profiles
             for mask in range(1 << len(classes))]
    check(not table[0] and table[-1], "endpoint decisions")
    for i, u in enumerate(classes):
        for j, v in enumerate(classes):
            if i == j:
                continue
            # A witness for i strictly above j in this complete order.
            pair = (1 << i) | (1 << j)
            strict = any(table[z | (1 << i)] and not table[z | (1 << j)]
                         for z in range(len(table)) if not z & pair)
            check(strict == (u < v), "incorrect intrinsic classes")
    return table


def no_two_trade(table):
    # Spread each incidence bit into a two-bit digit, so sums never carry.
    pool = ([], [])
    for mask, win in enumerate(table):
        pool[win].append(sum(1 << (2 * i) for i in range(mask.bit_length())
                              if mask >> i & 1))
    small, large = sorted(pool, key=len)
    totals = {a + b for a, b in combinations_with_replacement(small, 2)}
    for a, b in combinations_with_replacement(large, 2):
        check(a + b not in totals, "ordinary two-trade found")
    return tuple(len(side) * (len(side) + 1) // 2 for side in pool)


def lift(sizes, side):
    starts = [0] * len(sizes)
    labels = []
    for profile in side:
        offset = 0
        coalition = []
        for j, (k, n) in enumerate(zip(profile, sizes, strict=True)):
            check(0 <= k <= n, "infeasible count")
            coalition.extend(offset + (starts[j] + i) % n for i in range(k))
            starts[j] += k
            offset += n
        check(len(set(coalition)) == sum(profile), "repeated voter")
        labels.append(tuple(coalition))
    return labels


def trade(sizes, table, good, bad):
    check(len(good) == len(bad) > 0, "wrong length")
    left, right = lift(sizes, good), lift(sizes, bad)
    for side, decision in ((left, True), (right, False)):
        for coalition in side:
            check(table[sum(1 << i for i in coalition)] == decision,
                  "incorrect coalition decision")
    check(Counter(i for c in left for i in c) == Counter(i for c in right for i in c),
          "unbalanced named voters")
    return left, right


def main():
    sizes = (3, 3, 5)
    r, s = (1, 1, 2), (0, 1, 4)
    table = game(sizes, [r, s])
    losing_pairs, winning_pairs = no_two_trade(table)
    print("M2 named coalitions, winning, losing:", len(table), sum(table),
          len(table) - sum(table))
    print("Pairs with repetition, winning, losing:", winning_pairs, losing_pairs)
    print("No common pair sum. Three-trade (zero-based labels):",
          trade(sizes, table, [r] * 3, [(3, 0, 0), (0, 3, 1), (0, 0, 5)]))

    extended = sizes + (2,)
    a, b = r + (1,), s + (1,)
    changed = game(extended, [a, b])
    p, q = (0, 1, 3, 2), (2, 1, 1, 0)
    print("Appended class, two-trade:",
          trade(extended, changed, [a, a], [p, q]))
    check(table[sum(1 << i for i in lift(sizes, [q[:-1]])[0])],
          "expected winning projection")
    print("Projection of", q, "wins in M2.")


if __name__ == "__main__":
    main()
