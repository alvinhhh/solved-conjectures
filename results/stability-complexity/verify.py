"""Exact finite checks for the committee stability reductions. Python 3.10+."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from fractions import Fraction as Q
from math import ceil, comb, gcd


def require(ok, *where):
    if not ok:
        raise ValueError(where)


def mask(names):
    return sum(1 << c for c in names)


def stable_committees(m, k, votes, a, b):
    """All stable committees, from strict orders alone.

    For each omitted name, intersect the lower sets of any voter group.
    At each step keep the largest possible group with that intersection.
    One can always add all identical voters once one of them is present.
    """
    require(1 <= k < m and 1 <= b <= k and 1 <= a <= sum(votes.values()), "quotas")
    full = (1 << m) - 1
    below = [Counter() for _ in range(m)]
    for order, count in votes.items():
        require(len(order) == m and set(order) == set(range(m)), "ballot")
        require(type(count) is int and count >= 0, "multiplicity")
        tail = 0
        for c in reversed(order):
            below[c][tail] += count
            tail |= 1 << c
    d = k - b + 1
    witnesses = []
    for c, types in enumerate(below):
        dp = {full ^ (1 << c): 0}
        for tail, count in types.items():
            for old, weight in tuple(dp.items()):
                new = old & tail
                if new.bit_count() >= d:
                    dp[new] = max(dp.get(new, 0), weight + count)
        witnesses.extend((1 << c, lo) for lo, size in dp.items() if size >= a)
    if m == k + 1:
        blocked = {x for x, _ in witnesses}
        return {full ^ (1 << i) for i in range(m) if (1 << i) not in blocked}

    # Any committee containing these d targets must include every
    # candidate beating them, or that candidate could block it.
    required = Counter()
    bits = tuple(1 << j for j in range(m))
    for outside, lo in witnesses:
        for section in combinations((bit for bit in bits if bit & lo), d):
            required[sum(section)] |= outside

    good = set()

    def extend(chosen, w, start, must):
        left = k - len(chosen)
        if not left:
            if must & ~w == 0:
                good.add(w)
            return
        for j in range(start, m - left + 1):
            y = bits[j]
            if must & ~w & (y - 1):
                break
            new = must
            for section in combinations(chosen, d - 1):
                new |= required[sum(section) + y]
            unmet = new & ~(w | y)
            if unmet.bit_count() < left and not unmet & (y - 1):
                extend(chosen + (y,), w | y, j + 1, new)

    extend((), 0, 0, 0)
    return good


def graph_rows(q, edges, K):
    names = tuple(range(q))
    barred = list(edges)
    for x in names:
        barred += [(x,)] * (q - sum(x in pair for pair in edges))
    barred += [()] * (q * q + 1)
    rows = [(tuple(y for y in names if y in f), tuple(y for y in names if y not in f))
            for f in barred]
    L = len(rows) - q * K + comb(K, 2)
    require(1 <= L <= len(rows), "cut")
    for u in combinations(names, K):
        count = sum(set(u) <= set(allowed) for _, allowed in rows)
        require(count == len(rows) - q * K + sum(set(e) <= set(u) for e in edges), "incidence")
    return rows * 2, 2 * L


def targets(q, edges, s, K):
    return [u for u in combinations(range(q), s)
            if not any(all(e in edges for e in combinations(v, 2)) for v in combinations(u, K))]




def decide(votes, a, b):
    m = len(next(iter(votes)))
    d = m - b
    high = [[order for order, n in votes.items() if c in order[:b] for _ in range(n)]
            for c in range(m)]
    if any(len(v) < a for v in high):
        return True
    require(all(len(v) == a for v in high), "tight capacity")
    for c, orders in enumerate(high):
        common = set(range(m)) - {c}
        for order in orders:
            common.intersection_update(order[order.index(c) + 1:])
        if len(common) < d:
            return True
    return False


def test_center():
    count = 0
    for m, n in ((2, 5), (3, 4), (4, 3), (4, 4)):
        a, b = (n + 1) // 2, m // 2
        for orders in combinations_with_replacement(permutations(range(m)), n):
            votes = Counter(orders)
            truth = stable_committees(m, m - 1, votes, a, b)
            require(decide(votes, a, b) == bool(truth), "center", orders)
            count += 1
    return count


def cycle(order, i):
    return order[i:] + order[:i]


def one_extra(q, edges, K):
    """Two checks, one for a supplied W, one forcing it via rotations."""
    rows, L = graph_rows(q, edges, K)
    N = len(rows)
    expected = bool(targets(q, edges, q, K))
    for p, r in ((Q(1, 2), Q(1, 2)), (Q(1, 3), Q(2, 3))):
        k = 2 * q + 1 if r == p else 3 * q + 1
        b = ceil(r * k)
        d = k - b + 1
        n = 6 * (k + N)
        a = ceil(p * n)
        W, c = tuple(range(k)), (k,)
        pad = W[q:q + d - K]
        require(len(pad) == d - K, "pad")
        votes = Counter()
        if p < r:
            require((n - N) // k * (b - 1) >= a, "forcing")
        for i in range(n - N):
            order = cycle(W, i % k) if p < r else W
            votes[c + order if i < a - L else order + c] += 1
        for _, good in rows:
            below = pad + good
            votes[tuple(y for y in W if y not in below) + c + below] += 1
        actual = stable_committees(k + 1, k, votes, a, b)
        require((mask(W) in actual) == expected, "given W", q, edges, K)
        if r == p:
            require(decide(votes, a, b) == bool(actual), "central omission")
        else:
            require(actual <= {mask(W)}, "all other omissions ruled out")


def diagonal(h, ell, residue, edges):
    q, K = 3, 2
    rows, L = graph_rows(q, edges, K)
    t = len(rows) + L + 1
    k = ell * (q + 2) + residue
    m = k + 1
    b = ceil(Q(h, ell) * k)
    sizes = [(i + 1) * m // ell - i * m // ell for i in range(ell)]
    sizes = next(f for i in range(ell) if sum((f := cycle(sizes, i))[1:h + 1]) == b - 1)
    eps = b - sizes[0] - sum(sizes[ell + 1 - h:])
    require(eps in (0, 1), "window")
    # Assign the first q names to the graph, all in block 1.
    B = [tuple(range(q, q + sizes[0])), tuple(range(q)) +
         tuple(range(q + sizes[0], sizes[0] + sizes[1]))]
    for length in sizes[2:]:
        start = sum(map(len, B))
        B.append(tuple(range(start, start + length)))
    c = B[0][-1 - (q - K - eps)]
    votes = Counter()
    for i in range(ell):
        order = sum(cycle(B, i), ())
        removed = tuple(y for y in order if y != c) + (c,)
        if i == 1:
            votes[removed] += t - len(rows)
            for forbidden, _ in rows:
                votes[forbidden + (c,) + tuple(y for y in order if y != c and y not in forbidden)] += 1
        elif (-i) % ell < h:
            loss = L if i == 0 else 0
            votes[order] += t - loss
            votes[removed] += loss
        else:
            votes[removed] += t
    require(sum(votes.values()) == t * ell, "n")
    stable = stable_committees(m, k, votes, h * t, b)
    expected = {(1 << m) - 1 - (1 << c)} if not edges else set()
    require(stable == expected, "diagonal", h, ell, residue, edges, stable, expected)
    return eps


def ring(k, u, p, r, allowed, change=True):
    """Small ballots with two equal data rows, one binary class and K=2."""
    b = ceil(r * k)
    d = k - b + 1
    N = L = 2
    n = k * u + N if p == r else int(((b - 1) * u + u // 4) / p)
    a = ceil(p * n)
    delta = a - (b - 1) * u
    require(n >= k * u + N and N < delta and 2 * delta <= u + N, "parameters")
    U = tuple(range(k + 1, k + u + 1))
    c = (k + u + 1,)
    votes = Counter()
    # The pair is (0,k), the sole clause label is 1, and e=2.
    for i in range(k):
        for j in range(u):
            pair = (0, k) if j % 2 == 0 else (k, 0)
            classes = cycle([pair] + [(y,) for y in range(1, k)], i)
            prefix = classes[0] + cycle(U, j)
            order = c + prefix if change and i == 2 and j < delta - L else prefix + c
            votes[order + sum(classes[1:], ())] += 1
    lower = tuple(range(1, d)) + allowed
    high = tuple(y for y in range(k + 1) if y not in lower)
    votes[U + high + c + lower] += N
    votes[tuple(range(1, k)) + (0, k) + U + c] += n - k * u - N
    require(sum(votes.values()) == n, "voters")
    answer = stable_committees(k + u + 2, k, votes, a, b)
    expected = {mask(tuple(range(1, k)) + (y,)) for y in (0, k) if y not in allowed}
    return answer == expected, comb(k + u + 2, k)


def ring_sizes(p, r, q):
    """Check the large-parameter margins from the proof without building a huge profile."""
    K = 3
    rows, L = graph_rows(q, set(combinations(range(q), 2)), K)
    N = len(rows)
    k = q
    while True:
        b = ceil(r * k)
        d = k - b + 1
        if b > q and d > q and (p < r and b - 1 > p * k or
                               p == r and p.numerator * k % p.denominator == 1):
            break
        k += 1
    step = 4 * p.denominator
    u = (int(8 * (k + N + 1) / r / step) + 1) * step
    while True:
        n = k * u + N if p == r else int(((b - 1) * u + u // 4) / p)
        a = ceil(p * n)
        delta = a - (b - 1) * u
        if n >= k * u + N and N < delta and 2 * delta <= u + N:
            break
        u += step
    require(0 <= delta - L <= u and u > k, "edit")
    require(max((b - 1) * u, b * u // 2) + N < a, "outsiders")
    require((b - 1) * u + delta - L + L == a, "data threshold")
    for z in (0, 1):
        for x in range(1 - z, k - z + 1):
            if x + z <= b:
                enough = b * u - delta + L + N if z else b * (u - 1)
            else:
                j = x - b + 1
                distance = 1 + (j - 1) * u // x
                enough = (x + z) * (u - distance) - z * (delta - L)
            require(enough >= a, "auxiliary vote margin", p, r, k, x, z)
    return 2 * k


def boundary(edges, p):
    """Check the supermajority comparison graph at block level."""
    labels = list(range(4))
    E = list(sorted(edges))
    blocks = labels + E
    n = 2 * p.denominator
    while (2 * p - 1) * n <= 2 or n - ((2 * p - 1) * n - 2) < 4 * len(E):
        n += 2 * p.denominator
    beta = int((2 * p - 1) * n) - 2
    orders = [blocks, labels[::-1] + E[::-1]] * (beta // 2)
    for pair in E:
        for x in pair:
            others = [v for v in blocks if v != pair and v != x]
            orders += [[x, pair] + others, others[::-1] + [x, pair]]
    orders += [blocks, blocks[::-1]] * ((n - len(orders)) // 2)
    require(len(orders) == n, "size")
    arcs = {(x, y) for x, y in permutations(blocks, 2)
            if sum(v.index(x) < v.index(y) for v in orders) >= p * n}
    require(arcs == {(x, y) for y in E for x in y}, "threshold arcs", edges, p)
    J = ceil(1 / (1 - p))
    for size in (J, J * (len(E) + 1)):
        require(Q(size - 1, size) >= p, "indivisibility")


def main():
    counts = Counter()
    for q in range(2, 5):
        pairs = list(combinations(range(q), 2))
        for word in range(1 << len(pairs)):
            edges = {e for j, e in enumerate(pairs) if word >> j & 1}
            counts["graphs"] += 1
            for K in range(2, q + 1):
                one_extra(q, edges, K)
                counts["single-omission fixtures"] += 2
            if q == 4:
                for p in (Q(3, 5), Q(2, 3), Q(9, 10)):
                    boundary(edges, p)
                    counts["supermajority graphs"] += 1
    for ell in range(3, 9):
        for h in range(1, ell - 1):
            if gcd(h, ell) != 1:
                continue
            for j in range(ell):
                if ceil(Q(h * j, ell)) * ell > h * (j + 1):
                    for edges in (set(), {(0, 1)}, {(0, 2), (1, 2)}):
                        eps = diagonal(h, ell, j, edges)
                        counts[f"diagonal with epsilon {eps}"] += 1
    half = Q(1, 2)
    for k, u, p, r in ((5, 12, half, half), (5, 12, Q(1, 4), half),
                       (7, 12, Q(1, 3), Q(1, 3)), (7, 10, Q(3, 5), Q(3, 5))):
        for choice in ((), (0,), (k,), (0, k)):
            ok, n = ring(k, u, p, r, choice)
            require(ok, "circular ballot test", k, u, p, r, choice)
            counts["small ring committees"] += n
    require(not ring(5, 12, half, half, (0, 5), change=False)[0], "missing front edit")
    require(not ring(8, 10, Q(2, 5), Q(2, 5), ())[0], "undersized circle")
    quotas = sorted({Q(i, j) for j in range(2, 10) for i in range(1, j)})
    for p in quotas:
        for r in quotas:
            if p <= r:
                counts["full-size arithmetic"] += ring_sizes(p, r, 5)
    counts["small center elections"] = test_center()
    for test, n in counts.items():
        print(test, n)
    print("Two negative controls passed.")


if __name__ == "__main__":
    main()
