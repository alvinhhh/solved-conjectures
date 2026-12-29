"""Local budget checks in units of 1/4. No graph search."""
from itertools import product


def check_budgets():
    count = 0

    def covers(name, indices, budget, cost):
        nonlocal count
        if budget < cost:
            raise ArithmeticError((name, indices, budget, cost))
        count += 1

    for j in range(6):
        for t in range(6 - j):
            available = 10 + 4 * (j + t)
            if not j:
                cost = 6 * t
            elif j == 1:
                cost = 6 * t + 4 * (4 - t)
                available += 2 if not t else 0
            else:
                cost = 8 * t + 4 * (5 - j - t) + 2 * j
            covers("degree five", (j, t), available, cost)
    for d in range(6, 13):
        for r in range(d + 1):
            available = 10 * (d - 4) + 4 * r
            covers("no direct", (d, r), available, 6 * r)
            if r:
                covers("direct", (d, r), available, 6 * (r - 1) + 4 * (d - r))

    for b, t, ell in product(range(1, 5), range(4), range(4)):
        r = b + t + ell
        if r > 4:
            continue
        indices = b, t, ell
        lower = 4 - r
        budget = 10 * b + 4 * (t + ell)
        covers("s<=2", indices, budget, 2 * lower + 2 * ell + 4 * t)
        if t:
            covers("s=3", indices, budget, 2 * lower + 8 * ell + 4 * t)
            if b == t == 1:
                covers("s>=4 transfer", indices, budget + 6, 10 * lower + 14 * ell)
            else:
                covers("s>=4", indices, budget, 10 * lower + 14 * ell + 4 * t)
        if not ell:
            extra = 2 if b == 1 and not t else 0
            covers("g<=q-2", indices, budget + extra, 4 * lower + 6 * t)

    for q in range(8, 33):
        m = q - 3
        covers("row", q, 6 * m - 24, 6)
        if 7 * 25 * m - 10 * 16 * m != 5 * m * 3:
            raise ArithmeticError(("upper", q))
        for i, j in product((0, 1), repeat=2):
            for length in range(2, q):
                if length == 2 and i == j == 1:
                    continue  # Y
                if length == q - 1 and (i or j):
                    continue  # forbidden prefix
                budget = 6 * (length - 2) + 10 * (2 - i - j)
                cost = 3 * (i + j)
                if length + j == q - 1:
                    cost += 6 * (2 - i)
                if length + i == q - 1:
                    cost += 6 * (2 - j)
                covers("path", (q, length, i, j), budget, cost)
    print(f"{count} budget inequalities and 25 upper identities passed")


if __name__ == "__main__":
    check_budgets()
