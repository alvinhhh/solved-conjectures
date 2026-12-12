"""Exhaustively verify two singleton-ballot counterexamples using exact arithmetic."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod


def masks(row):
    ans = {}
    for voter, choice in enumerate(row):
        ans[choice] = ans.get(choice, 0) | (1 << voter)
    return ans


def cap(balance, supporters, price):
    funds = sorted(b for i, b in enumerate(balance) if supporters >> i & 1)
    for j, amount in enumerate(funds):
        equal = price / (len(funds) - j)
        if equal <= amount:
            return equal
        price -= amount
    return None


def check(label, rows, prefix, expected_min):
    n, T = len(rows[0]), len(rows)
    assert all(len(row) == n and None not in row for row in rows)
    rounds = [masks(row) for row in rows]
    price = F(n, T)
    balance = [F(1)] * n
    seen = 0
    for t, rd in enumerate(rounds):
        costs = {x: c for x, mask in rd.items()
                 if (c := cap(balance, mask, price)) is not None}
        if not costs:
            break
        c = min(costs.values())
        winners = [x for x in costs if costs[x] == c]
        assert winners == ['a']
        seen |= rd['a']
        old = sum(balance)
        balance = [max(F(0), b - c) if rd['a'] >> i & 1 else b
                   for i, b in enumerate(balance)]
        assert old - sum(balance) == price
    else:
        raise AssertionError("MES never stopped")
    assert t == prefix
    assert sum(balance) == (T - t) * price
    assert all(cap(balance, mask, price) is None for rd in rounds[t:] for mask in rd.values())
    histogram = Counter()
    for tail in product(*(rd.values() for rd in rounds[t:])):
        served = seen
        for mask in tail:
            served |= mask
        group = ((1 << n) - 1) ^ served
        size = group.bit_count()
        assert all(group & ~rd['b'] == 0 for rd in rounds[:t])
        assert size * t >= n
        histogram[size] += 1
    assert min(histogram) == expected_min
    assert sum(histogram.values()) == prod(map(len, rounds[t:]))
    print(f'{label}  n={n}, T={T}, p={price}, MES=a^{t}, completions={sum(histogram.values())}')
    print('  unrepresented group size -> count', dict(sorted(histogram.items())))
    print(f'  minimum size times prefix = {min(histogram)*t} >= {n}')


if __name__ == '__main__':
    check('Figure 7', [['a']*70 + ['b']*30]*7 + [['c']*70 + list(range(30))]*3, 7, 27)
    grid = list(product(range(4), repeat=2))
    check('Four alternatives', [['a']*128 + ['b']*16]*16 +
          [[w[i] for w in grid*9] for i in range(2)], 16, 9)
    # Check the rounding and constructive horizon choice over a finite sample.
    for m in range(2, 41):
        for r in range(1, m):
            bound = r * F(m-1, m)**r
            d = int(bound)
            assert d < bound
            T = max(2*r + 1, -(-r*bound // (bound-d)))
            assert int((T-r)*bound/T) == d
    print('Rounding and horizon check passed for 2 <= m <= 40 and 1 <= r < m.')
