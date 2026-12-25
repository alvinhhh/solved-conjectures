"""Search directly for surviving simple cycles, without an inducedness test."""
from itertools import combinations


def check(m):
    n = m + 9
    vertices = set(range(n))
    neighbors = [{(v + j) % n for j in (-2, -1, 1, 2)} for v in range(n)]

    def total(d):
        return all(neighbors[v] & d for v in d)

    def isolates(d):
        alive = vertices - d
        for v in d:
            alive -= neighbors[v]
        if len(alive) < m:
            return True

        def extend(first, last, left, unused):
            if not left:
                return first in neighbors[last]
            return any(extend(first, w, left - 1, unused - {w})
                       for w in neighbors[last] & unused)

        # Rotate a cycle to put its least vertex first.
        return not any(extend(v, v, m - 1, {w for w in alive if w > v})
                       for v in alive)

    examined = 0
    for size in range(4):
        for items in combinations(range(n), size):
            d = set(items)
            if total(d):
                examined += 1
                if isolates(d):
                    raise ArithmeticError((m, d))
    d = {0, 1, 3, 5}
    if not total(d) or not isolates(d):
        raise ArithmeticError(("upper witness", m))
    if (4 * (m + 2) > 2 * n) != (m > 5):
        raise ArithmeticError(("comparison", m))
    print(f"m={m}, n={n}, checked {examined} total sets below size 4, optimum 4")


if __name__ == "__main__":
    for length in range(5, 13):
        check(length)
