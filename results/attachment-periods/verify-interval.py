"""Check small induced graph games without using the attachment recurrence to evaluate them."""
from collections import Counter
from functools import lru_cache
from itertools import combinations


def check(edges, n, root, cap, totals):
    horizon = cap + 2
    adjacency = [0] * (n + horizon)
    attachment = [(root if j == 0 else n + j - 1, n + j)
                  for j in range(horizon)]
    for u, v in [*edges, *attachment]:
        adjacency[u] |= 1 << v
        adjacency[v] |= 1 << u

    @lru_cache(None)
    def connected(vertices):
        seen = frontier = vertices & -vertices
        while frontier:
            bit = frontier & -frontier
            frontier ^= bit
            new = adjacency[bit.bit_length() - 1] & vertices & ~seen
            seen |= new
            frontier |= new
        return seen == vertices

    base = (1 << n) - 1
    if not connected(base):
        return

    @lru_cache(None)
    def followers(vertices):
        targets = set()
        deleted = vertices
        while deleted:
            survivor = vertices ^ deleted
            if (deleted.bit_count() <= cap and connected(deleted)
                    and connected(survivor)):
                targets.add(survivor)
            deleted = (deleted - 1) & vertices
        return frozenset(targets)

    @lru_cache(None)
    def grundy(vertices):
        values = {grundy(target) for target in followers(vertices)}
        answer = 0
        while answer in values:
            answer += 1
        return answer

    totals['rooted_graph_cap_pairs'] += 1
    values = []
    for k in range(horizon + 1):
        full = (1 << (n + k)) - 1
        targets = followers(full)
        value = grundy(full)
        assert value not in values[max(0, k - cap):]
        if n <= 2:
            assert value == (n + k) % (cap + 1)
            totals['path_values'] += 1
        values.append(value)
        assert (0 in targets) == (n + k <= cap)
        totals['evaluated_boards'] += 1

        if k < cap:
            continue
        predicted = {(1 << (n + k - d)) - 1 for d in range(1, cap + 1)}
        predicted.update(c | (full ^ base) for c in followers(base) if c & (1 << root))
        predicted.update(full ^ ((1 << (n + i)) - 1)
                         for i in range(max(0, cap - n + 1)))
        assert targets == predicted, (n, edges, root, cap, k, targets ^ predicted)
        totals['exact_follower_sets'] += 1
        totals['legal_followers'] += len(targets)
        if k == cap and n <= cap:
            assert full ^ base in targets
            totals['whole_base_boundary_cuts'] += 1


def main():
    if not __debug__:
        raise SystemExit('Run without Python optimization so every assertion is checked.')
    totals = Counter()
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            edges = [edge for i, edge in enumerate(pairs) if (code >> i) & 1]
            for root in range(n):
                for cap in range(1, 5):
                    check(edges, n, root, cap, totals)
    for key, count in sorted(totals.items()):
        print(f'{key}: {count}')
    print('Passed: connected labeled bases of orders 1..4, all roots, N=1..4, k=0..N+2.')
    print('Finite checks only; the universal period and bound are proved in Lean.')


if __name__ == '__main__':
    main()
