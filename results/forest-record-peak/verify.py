"""Exact checks for the finite steps and small independent comparisons."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial


def require(predicate, *data):
    if not predicate:
        raise ArithmeticError(data)


def scalar():
    h = Q(1, 2)
    comparisons = 0
    for k in range(2, 65):
        h += Q(1, k + 1)
        if k == 64:
            require(h < 4, h)
            break

        def cubic(n):
            return ((1 - (k - 1)*h/k**2)*n*(n-k)*(n-h)
                    + (k-h)**2*n*(n-h)
                    - (k-1)*((2 + Q(2, k) + 4*h)*(n-h) + (k+1)*h*h)*(n-k))

        values = [cubic(max(30, k+1) + j) for j in range(4)]
        while values:
            require(values[0] > 0, k, values)
            comparisons += 1
            values = [b-a for a, b in zip(values, values[1:])]
    require(comparisons == 248, comparisons)
    return comparisons


def rows(limit):
    result = [[1]]
    for n in range(1, limit + 1):
        row = [0]*(n+1)
        for i in range(n):
            # The convention for d=1 is 1^(−1)=1, computed integrally.
            d = n - i
            weight = comb(n-1, i)*(i+1)*d**max(d-2, 0)
            for j, value in enumerate(result[i]):
                row[j+1] += value*weight
        require(sum(row) == (n+1)**(n-1), n, row)
        require(row[n] == factorial(n), n, row)
        result.append(row)
    return result


def label_counts(n):
    # Enumerate all parent lists directed toward a new root 0.
    row = [0]*(n+1)
    for parents in product(range(n+1), repeat=n):
        count = 0
        for v in range(1, n+1):
            u = parents[v-1]
            seen = {v}
            while u and u not in seen:
                seen.add(u)
                u = parents[u-1]
            if u:
                break
            count += int(max(seen) == v)
        else:
            row[count] += 1
    return row


def scaled(n, k):
    # Directly extract [x^(k−1)] using the unscaled factors n−D and k−D.
    m = n - k
    if m == 0:
        return factorial(n)
    a = list(range(1, k+1))
    for c in [n]*(m-1) + [k]:
        a = [c*a[j] - sum(a[j-i]*Q(1, i+1) for i in range(1, j+1))
             for j in range(k)]
    return a[-1]*Q(factorial(n-1), factorial(m))


def main():
    checks = scalar()
    table = rows(29)
    interior = coefficients = objects = 0
    for n in range(1, 30):
        row = table[n]
        for k in range(2, n):
            require(row[k]**2 > row[k-1]*row[k+1], n, k, row)
            interior += 1
        if n <= 16:
            for k in range(1, n+1):
                require(scaled(n, k) == row[k], n, k, row)
                coefficients += 1
        if n <= 5:
            require(label_counts(n) == row, n, row)
            objects += sum(row)
    require((interior, coefficients, objects) == (378, 136, 1441),
            interior, coefficients, objects)
    print(f"PASS {checks} positive cubic differences and the harmonic base at 64")
    print(f"PASS {interior} interior indices through order 29")
    print(f"PASS {coefficients} coefficient comparisons through order 16")
    print(f"PASS {objects} labeled forests through order 5")


if __name__ == "__main__":
    main()
