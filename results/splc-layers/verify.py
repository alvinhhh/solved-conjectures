"""Exact checks for the two-agent segment-pricing example. No dependencies."""

from fractions import Fraction as F
from itertools import combinations


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def intersection(equations):
    """Solve a square system, skipping rank-deficient sets of active constraints."""
    matrix = [[F(a) for a in row] + [F(bound)] for row, bound in equations]
    n = len(matrix)
    for j in range(n):
        pivot = next((i for i in range(j, n) if matrix[i][j]), None)
        if pivot is None:
            return None
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        matrix[j] = [a / matrix[j][j] for a in matrix[j]]
        for i in range(n):
            if i != j:
                factor = matrix[i][j]
                matrix[i] = [a - factor * b for a, b in zip(matrix[i], matrix[j], strict=True)]
    return tuple(row[-1] for row in matrix)


def vertices(caps, extra):
    """All vertices of the box intersected with the listed half-spaces."""
    n = len(caps)
    constraints = list(extra)
    for j, cap in enumerate(caps):
        axis = tuple(int(i == j) for i in range(n))
        constraints.extend(((axis, cap), (tuple(-a for a in axis), 0)))
    result = set()
    for active in combinations(constraints, n):
        point = intersection(active)
        if point is not None and all(dot(row, point) <= b for row, b in constraints):
            result.add(point)
    require(result, "unexpected empty polytope")
    return result


def utility(x):
    a, b = x
    return 2 * a + 6 * min(a, 1) + 8 * b, 8 * a + 2 * b


def split_vertices(extra):
    """Both closed linear pieces, including their common breakpoint."""
    return vertices((1, 2), extra) | vertices((2, 2), [*extra, ((-1, 0), -1)])


values = ((8, 2, 8), (8, 8, 2))
caps = (1, 1, 2)
funding = (1, F(1, 2), F(1, 2))
prices = ((F(1, 2), F(1, 5), F(4, 5)), (F(1, 2), F(4, 5), F(1, 5)))
merged = (funding[0] + funding[1], funding[2])


def check_reduction(x, rows):
    require(len(rows) == 2 and all(len(p) == 3 for p in rows), "price shape")
    require(all(v > 1 for row in values for v in row), "positive normalization")
    require(all(row[0] >= row[1] for row in values) and values[0][0] > values[0][1],
            "minimal common subdivision")
    require(sum(caps[:2]) == caps[2] == 2 and sum(caps) >= 2, "lengths or capacity")
    require(sum(x) <= 2 and all(0 < a <= c for a, c in zip(x, caps, strict=True)), "allocation")
    require(x[0] == caps[0], "missing prefix")
    require(all(sum(col) == 1 and min(col) >= 0 for col in zip(*rows)), "clearing")
    for v, p in zip(values, rows, strict=True):
        require(dot(p, x) <= 1, "budget")
        feasible = vertices(caps, [(p, 1)])
        require(max(dot(v, y) for y in feasible) == dot(v, x), "segment demand")
    require(utility((x[0] + x[1], x[2])) == tuple(dot(v, x) for v in values),
            "collapse changed utility")


def check_optimizer():
    # Log-sum bounds each column by x_j log S_j, tight at the shares v_ij / S_j.
    totals = tuple(sum(col) for col in zip(*values))
    require(totals == (16, 10, 10) and totals[0] > totals[1] > 1, "column weights")
    shares = tuple(tuple(F(v, s) for v, s in zip(row, totals, strict=True)) for row in values)
    require(shares == prices, "equality shares")
    # Both budget constraints bind, as does the first cap. A nonsingular
    # system proves uniqueness of funding under the equality conditions.
    x = intersection([(row, 1) for row in shares] + [((1, 0, 0), 1)])
    require(x == funding, "funding or uniqueness")
    payments = tuple(tuple(a * b for a, b in zip(row, x, strict=True)) for row in shares)
    require(payments == ((F(1, 2), F(1, 10), F(2, 5)),
                         (F(1, 2), F(2, 5), F(1, 10))), "payment matrix")


def check_original():
    require(utility(merged) == (13, 13), "utility at collapse")
    single = split_vertices([((1, 1), 1)])
    pair = split_vertices([((1, 1), 2)])
    require(all(max(utility(y)[i] for y in single) == 8 for i in (0, 1)), "singleton block")
    require(max(sum(utility(y)) for y in pair) == 26, "joint block")

    # Let p be the first price row. Both goods are funded, so the second
    # row is 1-p. Test the deviation at every vertex of the resulting price set.
    price_set = vertices((1, 1), [(merged, 1), (tuple(-a for a in merged), 1 - sum(merged))])
    require(price_set == {(F(1, 3), 1), (F(2, 3), 0)}, "price endpoints")
    y = (1, F(2, 3))
    require(max(dot(p, y) for p in price_set) <= 1, "deviation too costly")
    require(sum(y) <= 2 and utility(y)[0] == F(40, 3) > utility(merged)[0], "no strict gain")

    other = (1, 1)
    rows = ((F(1, 5), F(4, 5)), (F(4, 5), F(1, 5)))
    require(all(min(c) >= 0 and sum(c) == 1 for c in zip(*rows)), "original price totals")
    for i, p in enumerate(rows):
        require(dot(p, other) == 1, "original budget")
        require(max(utility(z)[i] for z in split_vertices([(p, 1)])) == utility(other)[i],
                "original demand")


def main():
    check_reduction(funding, prices)
    check_optimizer()
    check_original()
    # Perturb the support, affordability and optimality conditions separately.
    for x, p, reason in [
        (funding, (prices[0], prices[0]), "clearing"),
        ((1, F(1, 4), F(3, 4)), prices, "budget"),
        (funding, ((F(1, 2), F(1, 2), F(1, 2)),) * 2, "segment demand"),
    ]:
        try:
            check_reduction(x, p)
        except ValueError as exc:
            require(str(exc) == reason, f"unexpected rejection: {exc}")
        else:
            raise ValueError(f"invalid certificate accepted: {reason}")
    print("Verified reduced demand, log-sum equality data, unique payments and core bounds.")
    print("Verified price obstruction, alternative equilibrium and 3 negative controls.")


if __name__ == "__main__":
    main()
