"""Exact finite graphs under the equality-allowed doubling rule."""
from collections import deque
from functools import reduce
from math import gcd


def partitions(n, k, lower=0):
    if k == 1:
        if n >= lower:
            yield (n,)
        return
    for x in range(lower, n // k + 1):
        for tail in partitions(n - x, k - 1, x):
            yield (x,) + tail


def moves(a):
    # The fields are sorted, and either order of an equal pair gives the same orbit.
    for i, x in enumerate(a):
        if x:
            for j in range(i + 1, len(a)):
                b = list(a)
                b[i], b[j] = 2 * x, a[j] - x
                yield tuple(sorted(b))


def predicted(a):
    if len(a) == 1:
        return 0
    if len(a) == 2:
        n = sum(a)
        x = a[0]
        best = n
        for _ in range(n):
            best = min(best, abs(n - 2 * x))
            x = 2 * x % n
        return best
    g = reduce(gcd, a)
    k = len(a)
    q, t = divmod(sum(a) // g, k)
    if t == 0:
        return 0 if q & (q - 1) == 0 else 2 * g
    required = k - t if q % 2 else t
    return g if sum(x // g % 2 for x in a) >= required else 2 * g


def check(n, k):
    states = list(partitions(n, k))
    index = {a: i for i, a in enumerate(states)}
    previous = [[] for _ in states]
    for i, a in enumerate(states):
        for b in moves(a):
            previous[index[b]].append(i)

    # Process possible final spreads in increasing order. The first reverse
    # search reaching a state determines its optimum, including length-zero paths.
    optimum = [None] * len(states)
    for root in sorted(range(len(states)), key=lambda i: states[i][-1] - states[i][0]):
        if optimum[root] is not None:
            continue
        optimum[root] = states[root][-1] - states[root][0]
        queue = deque([root])
        while queue:
            for i in previous[queue.popleft()]:
                if optimum[i] is None:
                    optimum[i] = optimum[root]
                    queue.append(i)
    positive = 0
    for a, value in zip(states, optimum):
        if a[0] > 0:
            positive += 1
            if predicted(a) != value:
                raise ArithmeticError((a, predicted(a), value))
    return len(states), positive, sum(map(len, previous))


def main():
    states = positive = moves_checked = 0
    for k, cap in enumerate((10, 150, 100, 60, 45, 35), 1):
        for n in range(k, cap + 1):
            s, p, e = check(n, k)
            states += s
            positive += p
            moves_checked += e
    print(f"Verified {positive} positive starts in {states} states and {moves_checked} moves.")


if __name__ == "__main__":
    main()
