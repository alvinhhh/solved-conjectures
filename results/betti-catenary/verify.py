"""Enumerate factorizations and carry out all descending edge deletions."""

from itertools import combinations, permutations, product
from math import isqrt

GENS = (4, 6, 7, 9)
V = {"A": (0, 3, 0, 0), "B": (3, 1, 0, 0),
     "C": (1, 0, 2, 0), "D": (0, 0, 0, 2)}
EDGES = tuple(combinations(V, 2))


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def fiber(x):
    ranges = (range(1 + x // a) for a in GENS)
    return {z for z in product(*ranges) if sum(a * t for a, t in zip(GENS, z)) == x}


def connected(edges):
    # A nonempty cut with A on the left and no crossing edge certifies failure.
    for bits in product((False, True), repeat=3):
        side = dict(zip(V, (True, *bits)))
        if not all(bits) and all(side[i] == side[j] for i, j in edges):
            return False
    return True


# An exact number is an integer plus the square root of a nonnegative integer.
# All nontrivial common parts in this fiber are unit vectors.
def radical(n):
    k = isqrt(n)
    return (k, 0) if k * k == n else (0, n)


def order_key(value):
    # The enclosure width is at most one millionth. Below, verify separation
    # for every distinct pair used in an ordering, including expected answers.
    k, r = value
    return 10**6 * k + isqrt(10**12 * r)


def length(p, z):
    if p == "0":
        return sum(i > 0 for i in z), 0
    if p == "1/2":
        terms = [radical(i) for i in z]
        require(sum(r != 0 for k, r in terms) <= 1, z)
        return sum(k for k, r in terms), sum(r for k, r in terms)
    if p == "1":
        return sum(z), 0
    if p == "2":
        return radical(sum(i * i for i in z))
    require(p == "infinity", p)
    return max(z), 0


def largest(*values):
    for u, v in combinations(set(values), 2):
        require(abs(order_key(u) - order_key(v)) > 1, (u, v))
    return max(values, key=order_key)


def weights(p, strong):
    result = {}
    for edge in EDGES:
        u, v = (V[i] for i in edge)
        g = tuple(map(min, u, v))
        if strong:
            x, y = (tuple(i - j for i, j in zip(z, g)) for z in (u, v))
            result[edge] = largest(length(p, x), length(p, y))
        else:
            k, r = largest(length(p, u), length(p, v))
            base, rem = length(p, g)
            require(rem == 0, g)
            result[edge] = (k - base, r)
    return result


def check_deletions(w, expected):
    largest(expected, *w.values())
    count = 0
    for order in permutations(EDGES):
        keys = [order_key(w[e]) for e in order]
        if keys != sorted(keys, reverse=True):
            continue
        count += 1
        for index, e in enumerate(order):
            if not connected(order[index + 1:]):
                require(w[e] == expected, (order, w[e], expected))
                break
        else:
            raise ValueError("Empty graph connected")
    require(count > 0, w)
    return count


def main():
    for i, a in enumerate(GENS):
        require(fiber(a) == {tuple(int(j == i) for j in range(4))}, a)
    # Four successive elements starting at 6, and closure under addition of 4.
    require(all(fiber(x) for x in range(6, 10)), "cofiniteness")
    require(fiber(18) == set(V.values()), "factorizations of 18")
    support = tuple((i, j) for i, j in EDGES if any(map(min, V[i], V[j])))
    require(support == (("A", "B"), ("B", "C")) and not connected(support), support)
    print("Minimal generators, all four factorizations and disconnected support graph verified")
    cases = {"0": ((1, 0), (2, 0)), "1/2": ((0, 3), (1, 2)),
             "1": ((3, 0), (3, 0)), "2": ((0, 5), (3, 0)),
             "infinity": ((2, 0), (3, 0))}
    for p, (weak, strong) in cases.items():
        counts = [check_deletions(weights(p, flag), target)
                  for flag, target in [(False, weak), (True, strong)]]
        print(f"p={p}: verified {counts[0]} weak and {counts[1]} strong deletion orders")
    alternate = {e: (abs(max(V[e[0]]) - max(V[e[1]])), 0) for e in EDGES}
    count = check_deletions(alternate, (1, 0))
    print(f"Page 56 alternative weak weight: threshold 1 over {count} orders")


if __name__ == "__main__":
    main()
