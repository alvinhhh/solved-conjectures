"""Compare the block construction with direct enumeration on labeled graphs."""

from collections import Counter
from itertools import combinations, product
from math import prod


def check(condition, *data):
    if not condition:
        raise ValueError(data)


def add(u, v, mod):
    return tuple((x + y) % a for x, y, a in zip(u, v, mod))


def minus(v, mod):
    return tuple(-x % a for x, a in zip(v, mod))


def generated(steps, mod):
    zero = (0,) * len(mod)
    found, queue = {zero}, [zero]
    for x in queue:
        for s in steps:
            y = add(x, s, mod)
            if y not in found:
                found.add(y)
                queue.append(y)
    return found


def direct(vertices, steps, mod, r):
    """Find every set containing zero, using only the vertex equations."""
    n = len(vertices)
    if (n * r) % (len(steps) + r):
        return set()
    index = {v: i for i, v in enumerate(vertices)}
    neighbors = [tuple(index[add(x, s, mod)] for s in steps) for x in vertices]
    # A hole covers itself r times, and each neighbor once.
    masks = [1 << i | sum(1 << v for v in row) for i, row in enumerate(neighbors)]
    solutions = set()

    def choose(i, remaining, need, holes):
        check(need[i] == r, i)
        need = need.copy()
        need[i] = 0
        remaining &= ~masks[i]
        for v in neighbors[i]:
            need[v] -= 1
            check(need[v] >= 0, v)
            if need[v] == 0:
                remaining &= ~masks[v]
        holes |= 1 << i
        best = n + 1
        options = 0
        for v, deficit in enumerate(need):
            if deficit:
                candidates = masks[v] & remaining
                size = candidates.bit_count()
                if size == 0:
                    return
                if size < best:
                    best, options = size, candidates
        if not options:
            check(holes not in solutions, "duplicate solution")
            solutions.add(holes)
            return
        # Partition by the first future hole covering this vertex.
        while options:
            bit = options & -options
            options ^= bit
            remaining ^= bit
            choose(bit.bit_length() - 1, remaining, need, holes)

    choose(0, (1 << n) - 1, [r] * n, 0)
    return solutions


def blocks(vertices, steps, mod, r, p, level):
    """Generate normalized sets by the quotient and the free lift choices."""
    period, q = (3 if r == 1 else 2), mod[1:]
    a = p**level
    M = a // p
    if any(s[0] % a == 0 for s in steps):
        return set(), "actual zero"
    internal = {s[1:] for s in steps if s[0] % M == 0}
    if M == 2:
        x, y = sorted(s[1:] for s in steps if s[0] % 4 == 1)
        positive = [x, minus(y, q)]
        unit = 1
    else:
        unit = min(s[0] % M for s in steps if s[0] % p)
        positive = [s[1:] for s in steps if s[0] % M == unit]
    check(len(positive) == p, steps)
    z = positive[0]
    N = generated(internal | {add(y, minus(z, q), q) for y in positive}, q)
    size = M * prod(q) // len(N)
    index = {}
    y = (0,) * len(q)
    for i in range(size):
        for h in N:
            key = (i * unit % M, add(y, h, q))
            check(key not in index, key)
            index[key] = i
        y = add(y, z, q)
    if size % period:
        return set(), "wrong period"
    lifts = [[0] * p for _ in range(size // period)]
    for v, s in enumerate(vertices):
        i = index[s[0] % M, s[1:]]
        if i % period == 0:
            lifts[i // period][s[0] % a // M] |= 1 << v
    check(all(mask for row in lifts for mask in row), lifts)
    # The block at zero fixes both the phase and its own lift.
    solutions = {lifts[0][0] + sum(row) for row in product(*lifts[1:])}
    check(len(solutions) * p * period == period * p ** (size // period), size)
    return solutions, "solutions"


def verify(mod, steps, r, p, level, stats):
    a = p**level
    M = a // p
    check(mod[0] % a == 0 and prod(mod[1:]) % p != 0, mod)
    check((0,) * len(mod) not in steps and {minus(s, mod) for s in steps} == steps)
    check(len(steps) + r == p * (r + 2))
    check(len(generated(steps, mod)) == prod(mod), "disconnected", mod, steps)
    counts = Counter(s[0] % a for s in steps)
    counts[0] += r
    check(all(counts[i] == counts[(i + M) % a] for i in range(a)))
    vertices = list(product(*(range(q) for q in mod)))
    actual = direct(vertices, steps, mod, r)
    predicted, reason = blocks(vertices, steps, mod, r, p, level)
    check(predicted == actual, mod, steps, r, p, level, actual ^ predicted)
    stats[reason] += 1
    stats["normalized"] += len(actual)
    if actual:
        stats["defect " + str(r)] += 1
        stats["deep"] += level > 2
        stats["proper projection"] += mod[0] > a


def small_cyclic(stats):
    # For n <= 24 the only primes with p^2 dividing n are 2 and 3.
    for n, p, r in product(range(1, 25), [2, 3], [1, 2]):
        if n % (p * p):
            continue
        q, exponent = n, 0
        while q % p == 0:
            exponent += 1
            q //= p
        mod = (n // q, q)
        d = p * (r + 2) - r
        if d >= n or d % 2 and n % 2:
            continue
        elements = list(product(*(range(b) for b in mod)))[1:]
        pairs = [x for x in elements if x < minus(x, mod)]
        fixed = {x for x in elements if x == minus(x, mod)} if d % 2 else set()
        for half in combinations(pairs, d // 2):
            steps = fixed | set(half) | {minus(x, mod) for x in half}
            for level in range(2, exponent + 1):
                a = p**level
                counts = Counter(s[0] % a for s in steps)
                counts[0] += r
                if any(counts[i] != counts[(i + a // p) % a] for i in range(a)):
                    continue
                if len(generated(steps, mod)) == n:
                    verify(mod, steps, r, p, level, stats)


def main():
    stats = Counter()
    small_cyclic(stats)
    count = sum(stats[k] for k in ("solutions", "wrong period", "actual zero"))
    # Noncyclic Q, deep projection with two balanced levels, and odd-prime
    # examples with nontrivial internal subgroup in Q.
    for mod, r, p, level, half in [
        ((4, 3, 3), 1, 2, 2, [(2, 0, 0), (1, 1, 0), (1, 0, 1)]),
        ((27, 1), 1, 3, 3, [(9, 0), (1, 0), (10, 0), (19, 0)]),
        ((9, 4), 2, 3, 2, [(3, 0), (3, 2), (1, 1), (4, 1), (7, 1)]),
        ((25, 4), 2, 5, 2, [(5, 0), (5, 2), (10, 0), (10, 2)]
         + [(1 + 5 * t, 1) for t in range(5)]),
    ]:
        verify(mod, set(half) | {minus(x, mod) for x in half}, r, p, level, stats)
    for key in ("solutions", "wrong period", "actual zero", "defect 1",
                "defect 2", "deep", "proper projection"):
        check(stats[key] > 0, key)
    print("Balanced projections on cyclic hosts through order 24:", count)
    print("Including four additional cases:", dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
