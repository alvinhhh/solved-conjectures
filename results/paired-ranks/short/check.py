"""Two finite witnesses for Huang, Dou, Kuriki and Lin, J. Multivar. Anal. 114, p. 206."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json


def require(actual, expected):
    if actual != expected:
        raise ArithmeticError((actual, expected))


def cell_test():
    h = ((20, 5, 25), (1, 1, 5), (1, 1, 20))
    minors = [h[i][j] * h[k][l] - h[i][l] * h[k][j]
              for i, k in combinations(range(3), 2)
              for j, l in combinations(range(3), 2)]
    if min(minors) < 0:
        raise ArithmeticError(minors)
    require(sum(map(sum, h)), 79)
    cells = tuple(product(range(3), repeat=2))
    counts = Counter()
    for (i, j), (k, l) in product(cells, repeat=2):
        counts[max(i, k), min(j, l)] += h[i][j] * h[k][l]
    require(sum(counts.values()), 79**2)
    def tail(x, y):
        return sum(h[i][j] for i, j in cells if i < x and j >= y)
    for i, j in cells:
        require(counts[i, j], tail(i+1, j)**2 - tail(i, j)**2
                - tail(i+1, j+1)**2 + tail(i, j+1)**2)
    block = [[counts[i, j] for j in (0, 1)] for i in (1, 2)]
    require(block, [[353, 121], [1039, 353]])
    determinant = block[0][0]*block[1][1] - block[0][1]*block[1][0]
    require(determinant, -1110)
    return {"minors": minors, "denominator": 79**2, "block": block,
            "determinant_numerator": determinant}


def matched(rows):
    return [tuple(sorted((a, b))[r] for a, b in zip(first, second))
            for first, second, r in product(rows, rows, range(2))]


def check_rank():
    x = (0, 1, 2, 4)
    def rho(rows):
        n = len(rows)
        a = [(Q(4*i - 7, 4), Q(4*j - 9, 4)) for i, j in rows]
        require(sum(i for i, _ in a), 0)
        require(sum(j for _, j in a), 0)
        require(sum(i*i for i, _ in a)/n, Q(35, 16))
        require(sum(j*j for _, j in a)/n, Q(35, 16))
        return sum(i*j for i, j in a)/n/Q(35, 16)
    u = list(zip(x, (2, 3, 4, 0)))
    v = list(zip(x, (3, 4, 0, 2)))
    for col in (0, 1):
        base = Counter(t[col] for t in u)
        require(Counter(t[col] for t in v), base)
        for rows in (matched(u), matched(v)):
            require(Counter(t[col] for t in rows), Counter({i: 8*j for i, j in base.items()}))
    values = [rho(rows) for rows in (u, v, matched(u), matched(v))]
    require(values, [Q(i, 35) for i in (-19, -15, 6, 5)])
    return [str(z) for z in values]


if __name__ == "__main__":
    print(json.dumps({"checkerboard": cell_test(), "pearson": check_rank()}, indent=2))
