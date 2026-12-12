"""Check the extremal plans by greedy residual filling using exact integers."""
from itertools import combinations


def demand(condition, message):
    if not condition:
        raise ValueError(message)


def build(m, n):
    # Scale the probability coupling by mn(m-1) when m > 1.
    if m == 1:
        return [[1] * n], n, 1
    column = m * (m - 1)
    row = n * (m - 1)
    k = (n - 1) // m
    spoke = n - k * m
    p = [[0] * n for _ in range(m)]
    p[0][:k] = [column] * k
    for i in range(1, m):
        p[0][k + i - 1] = spoke
        p[i][k + i - 1] = column - spoke
    stock = [row - sum(line) for line in p]
    need = [column - sum(col) for col in zip(*p)]
    for i in range(1, m):
        for j in range(k + m - 1, n):
            x = min(stock[i], need[j])
            p[i][j] += x
            stock[i] -= x
            need[j] -= x
    return p, row, column


def check(m, n):
    p, row, column = build(m, n)
    demand(all(sum(line) == row and min(line) >= 0 for line in p), "row margin")
    demand(all(sum(col) == column for col in zip(*p)), "column margin")
    expected = n if m == 1 else (n + m - 1) // m + m - 2
    degrees = [sum(x > 0 for x in line) for line in p]
    demand(degrees[0] == expected == max(degrees), "degree")
    # Nonnegative entries and objective zero give an optimality certificate.
    c = [[0 if x else 4 ** (i * n + j) for j, x in enumerate(line)]
         for i, line in enumerate(p)]
    demand(all(z >= 0 and z * x == 0
               for line, costs in zip(p, c) for x, z in zip(line, costs)), "cost")
    checks = 0
    for i, other in combinations(range(m), 2):
        differences = [a - b for a, b in zip(c[i], c[other])]
        # Each pair of these differences gives one alternating rectangle.
        demand(len(set(differences)) == n, "alternating tie")
        checks += n * (n - 1) // 2
    return checks


def main():
    sizes = [(m, n) for n in range(1, 41) for m in range(1, n + 1)]
    sizes.extend([(2, 101), (7, 2000), (21, 188), (35, 106)])
    count = sum(check(m, n) for m, n in sizes)
    print(f"Verified {len(sizes)} sizes and {count} rectangles.")


if __name__ == "__main__":
    main()
