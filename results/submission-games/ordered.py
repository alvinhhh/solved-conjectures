"""Compare pure equilibria of the full ordered games with CNF truth tables."""
from itertools import combinations_with_replacement, product


def game(r, n, clauses):
    bits = [4 << i for i in range(r)]
    M = sum(bits)
    L = 2*M + 4
    places = [10**(n + j) for j in range(len(clauses))]
    target = sum(10**i for i in range(n)) + 4*sum(places)
    T = L*target + M
    items = []
    for i in range(n):
        for literal in (-i-1, i+1):
            a = 10**i + sum(c.count(literal)*p for c, p in zip(clauses, places))
            items.append(L*a + (bits[i] if i < r and literal < 0 else 0))
    for place in places:
        items.extend([L*place, 2*L*place])
    b = T + sum(items)
    A = 2*M + 2
    K = A + sum(items)
    blocks = [bits + [M+1], [b] + items, [K+1], [K], [M+2] + bits]
    scan = []
    masks = [[0], [0]]
    for block_id, block in enumerate(blocks):
        owner = block_id % 2
        for price in block:
            flag = 1 << len(scan)
            scan.append((flag, owner, price))
            masks[owner] += [m | flag for m in masks[owner]]
    return A+b, scan, masks[0][1:], masks[1][1:]


def solve(r, n, clauses):
    budget, scan, rows, columns = game(r, n, clauses)
    best_alice = dict.fromkeys(columns, -1)
    candidates = []
    for a in rows:
        best_bob = -1
        replies = []
        for b in columns:
            offered, left = a | b, budget
            earned = [0, 0]
            for flag, owner, cost in scan:
                if offered & flag and cost <= left:
                    left -= cost
                    earned[owner] += cost
            u, v = earned
            best_alice[b] = max(best_alice[b], u)
            if v > best_bob:
                replies.clear()
                best_bob = v
            if v == best_bob:
                replies.append((a, b, u))
        candidates.extend(replies)
    stable = {a % (1 << r) for a, b, u in candidates if u == best_alice[b]}
    projected = set()
    for z in range(1 << n):
        true = {(i+1 if z >> i & 1 else -i-1) for i in range(n)}
        if all(true.intersection(c) for c in clauses):
            projected.add(z % (1 << r))
    expected = set(range(1 << r)) - projected
    if stable != expected:
        raise RuntimeError((r, n, clauses, stable, expected))
    return len(rows)*len(columns), tuple(sorted(stable))


if __name__ == '__main__':
    clauses = [tuple((i+1)*sign for i, sign in enumerate(signs) if sign)
               for signs in product((-1, 0, 1), repeat=2)]
    cases = [(1, 2, f) for k in range(3)
             for f in combinations_with_replacement(clauses, k)]
    cases += [
        (2, 3, ((1, 3), (-2, -3))),
        (2, 3, ((-1, -1, -1), (2, -2))),
        (2, 3, ((1, 2, -3), (-1, -2, 3))),
    ]
    profiles = 0
    for r, n, formula in cases:
        count, stable = solve(r, n, formula)
        profiles += count
        if r == 2:
            print(formula, 'stable X masks', stable)
    if (len(cases), profiles) != (58, 3060378):
        raise RuntimeError('incomplete formula suite')
    print(f'{len(cases)} formulas, {profiles:,} profiles, all projections correct')
