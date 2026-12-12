#!/usr/bin/env python3
"""Exact finite checks and examples for overlapping project-group caps.

Python 3.10+, standard library only. All mathematical arithmetic uses Fraction.
This checks finite illustrations; it does not prove the universal existence theorem.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product


class CheckFailure(Exception):
    """A mathematical check failed."""


def require(condition, message):
    if not condition:
        raise CheckFailure(message)


def dot(a, b):
    require(len(a) == len(b), "dot-product dimension mismatch")
    return sum((x * y for x, y in zip(a, b)), F(0))


def unit(m, j):
    return tuple(F(int(k == j)) for k in range(m))


@dataclass(frozen=True)
class Group:
    members: tuple[int, ...]
    cap: F


@dataclass(frozen=True)
class Instance:
    m: int
    total: F
    groups: tuple[Group, ...]

    def validate(self):
        require(self.m >= 1 and self.total > 0, "invalid dimension or total")
        for group in self.groups:
            require(group.cap > 0, "group caps must be positive")
            require(len(set(group.members)) == len(group.members), "repeated member")
            require(all(0 <= j < self.m for j in group.members), "invalid member")

    def axes(self):
        return tuple(min((self.total, *(g.cap for g in self.groups if j in g.members)))
                     for j in range(self.m))

    def criterion(self, axes=None):
        axes = self.axes() if axes is None else axes
        return all(g.cap >= axis_group_bound(axes, self.total, g.members)
                   for g in self.groups)

    def cap_rows(self):
        return tuple((tuple(F(int(j in g.members)) for j in range(self.m)), g.cap)
                     for g in self.groups)

    def allocation_rows(self):
        return self.cap_rows() + ((tuple(F(1) for _ in range(self.m)), self.total),)


def feasible(x, rows):
    return all(value >= 0 for value in x) and all(dot(a, x) <= b for a, b in rows)


@lru_cache(maxsize=None)
def axis_group_bound(axes, total, members):
    return min(total, sum((axes[j] for j in members), F(0)))


@lru_cache(maxsize=None)
def truncated_box_vertices(axes, total):
    """Combinatorial vertices: box corners and cuts of box edges by sum x=T.

    At most one coordinate of a vertex can be strictly between its two bounds:
    otherwise we could perturb those two coordinates in opposite directions.
    With one such coordinate, the total constraint must be tight.
    """
    m = len(axes)
    vertices = {x for x in product(*((F(0), c) for c in axes)) if sum(x) <= total}
    for free in range(m):
        others = tuple(j for j in range(m) if j != free)
        for endpoints in product(*((F(0), axes[j]) for j in others)):
            remainder = total - sum(endpoints, F(0))
            if 0 <= remainder <= axes[free]:
                x = [F(0)] * m
                x[free] = remainder
                for j, value in zip(others, endpoints):
                    x[j] = value
                vertices.add(tuple(x))
    require(bool(vertices), "empty truncated box")
    return tuple(sorted(vertices))


@lru_cache(maxsize=None)
def vertex_group_maximum(axes, total, members):
    return max(sum((x[j] for j in members), F(0))
               for x in truncated_box_vertices(axes, total))


def vertex_containment_test(instance, axes=None):
    """Independent geometric test, without the closed-form group thresholds."""
    axes = instance.axes() if axes is None else axes
    return all(vertex_group_maximum(axes, instance.total, g.members) <= g.cap
               for g in instance.groups)


def solve_square(rows, rhs):
    """Exact Gaussian elimination; dependent active rows return None."""
    size = len(rhs)
    matrix = [list(row) + [bound] for row, bound in zip(rows, rhs)]
    for col in range(size):
        pivot = next((r for r in range(col, size) if matrix[r][col] != 0), None)
        if pivot is None:
            return None
        matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
        divisor = matrix[col][col]
        matrix[col] = [value / divisor for value in matrix[col]]
        for r in range(size):
            if r != col:
                factor = matrix[r][col]
                matrix[r] = [a - factor * b for a, b in zip(matrix[r], matrix[col])]
    return tuple(row[-1] for row in matrix)


def polytope_vertices(m, rows):
    """Enumerate intersections of all m active constraints, including x>=0."""
    require(all(any(a[j] > 0 for a, _ in rows) for j in range(m)),
            "vertex routine requires coordinatewise bounded nonnegative polytope")
    constraints = tuple(rows) + tuple((tuple(-v for v in unit(m, j)), F(0))
                                     for j in range(m))
    vertices = set()
    for active in combinations(constraints, m):
        x = solve_square(tuple(a for a, _ in active), tuple(b for _, b in active))
        if x is not None and feasible(x, rows):
            vertices.add(x)
    require(bool(vertices), "no feasible vertices")
    return tuple(sorted(vertices))


def exhaustive_geometry():
    count = good = bad = 0
    # Every subset family and every cap assignment from each stated alphabet.
    # None means the subset is absent. The total is 2 throughout.
    cases = ((1, (None, F(1, 2), F(1), F(3, 2), F(2))),
             (2, (None, F(1, 2), F(1), F(3, 2), F(2))),
             (3, (None, F(1), F(2))))
    for m, alphabet in cases:
        subsets = tuple(s for size in range(1, m + 1)
                        for s in combinations(range(m), size))
        for caps in product(alphabet, repeat=len(subsets)):
            instance = Instance(m, F(2), tuple(Group(s, c) for s, c in zip(subsets, caps)
                                             if c is not None))
            axes = instance.axes()
            geometric = vertex_containment_test(instance, axes)
            formula = instance.criterion(axes)
            if geometric != formula:
                raise CheckFailure(f"criterion mismatch: {instance}")
            count += 1
            good += int(formula)
            bad += int(not formula)
    return count, good, bad


def linear_bound(rows, objective, multipliers):
    """A nonnegative weighted sum of constraints bounds a linear objective."""
    require(len(multipliers) == len(rows) and all(a >= 0 for a in multipliers),
            "invalid dual weights")
    coefficients = tuple(sum((a * row[j] for a, (row, _) in zip(multipliers, rows)), F(0))
                         for j in range(len(objective)))
    require(all(a >= b for a, b in zip(coefficients, objective)),
            "dual combination does not dominate weighted utility")
    return sum((a * bound for a, (_, bound) in zip(multipliers, rows)), F(0))


def verify_equilibrium(instance, budgets, values, x, prices, demand_duals):
    instance.validate()
    require(len(budgets) == len(values) == len(prices) == len(demand_duals) >= 2,
            "invalid agent count")
    require(all(b > 0 for b in budgets) and sum(budgets) == instance.total,
            "invalid budget split")
    require(all(len(v) == instance.m and all(a >= 0 for a in v) and any(v) for v in values),
            "invalid valuations")
    require(all(any(v[j] > 0 for v in values) for j in range(instance.m)),
            "unsupported project")
    require(feasible(x, instance.allocation_rows()), "infeasible allocation")
    require(all(len(p) == instance.m and all(a >= 0 for a in p) for p in prices),
            "invalid prices")
    columns = tuple(sum((p[j] for p in prices), F(0)) for j in range(instance.m))
    require(all(s <= 1 and (x[j] == 0 or s == 1) for j, s in enumerate(columns)),
            "seller column conditions fail")
    for budget, value, price, dual in zip(budgets, values, prices, demand_duals):
        require(dot(price, x) <= budget, "allocation is unaffordable")
        # Demand includes all group caps and the own budget, with NO total cap.
        demand_rows = instance.cap_rows() + ((price, budget),)
        require(linear_bound(demand_rows, value, dual) == dot(value, x),
                "weighted demand bound is not attained")
        optimum = max(dot(value, y) for y in polytope_vertices(instance.m, demand_rows))
        require(optimum == dot(value, x), "allocation is not demanded")


def verify_obstruction(instance, budgets, values, deviations, weights, dual, maximizer):
    """Certify failure of singleton stability, hence of Lindahl equilibrium.

    Each deviation costs at most its owner's budget at unit project cost. Seller
    column bounds imply every personalized price is <=1, so each is affordable
    at every possible Lindahl price system. Weighted utility lower bounds then
    contradict a nonnegative combination of allocation constraints.
    """
    instance.validate()
    n = len(budgets)
    require(n >= 2 and len(values) == len(deviations) == len(weights) == n,
            "invalid witness dimensions")
    require(all(b > 0 for b in budgets) and sum(budgets) == instance.total,
            "invalid witness budget split")
    require(all(len(v) == instance.m and all(a > 0 for a in v) for v in values),
            "witness tastes must be strictly positive")
    require(all(w > 0 for w in weights), "weights must be positive")
    for budget, deviation in zip(budgets, deviations):
        require(feasible(deviation, instance.cap_rows()), "infeasible deviation")
        require(sum(deviation) <= budget, "deviation exceeds its unit-cost budget")
    rows = instance.allocation_rows()
    combined = tuple(sum((weights[i] * values[i][j] for i in range(n)), F(0))
                     for j in range(instance.m))
    upper = linear_bound(rows, combined, dual)
    lower = sum((w * dot(v, d) for w, v, d in zip(weights, values, deviations)), F(0))
    vertices = polytope_vertices(instance.m, rows)
    require(max(sum(x) for x in vertices) == instance.total, "full total is infeasible")
    require(feasible(maximizer, rows), "infeasible claimed maximizer")
    require(dot(combined, maximizer) == upper, "dual bound is not attained")
    require(max(dot(combined, x) for x in vertices) == upper, "incorrect LP bound")
    require(upper < lower, "weighted comparison is not a strict contradiction")
    return upper, lower


def expect_rejection(action, message, expected):
    try:
        action()
    except CheckFailure as error:
        require(str(error) == expected, f"unexpected rejection for {message}: {error}")
        return
    raise CheckFailure(f"negative control was accepted: {message}")


def main():
    count, good, bad = exhaustive_geometry()
    require(count == 2317 and good + bad == count, "incomplete finite enumeration")
    print(f"geometry: {count} complete instances; criterion true={good}, false={bad}")

    positive = Instance(3, F(2), (Group((0,), F(1, 2)), Group((1,), F(1)),
                                Group((2,), F(3, 2)), Group((0, 1), F(3, 2)),
                                Group((1, 2), F(2))))
    require(positive.axes() == (F(1, 2), F(1), F(3, 2)), "wrong effective axes")
    require(positive.criterion() and vertex_containment_test(positive),
            "positive overlap failed geometry")
    positive_prices = ((F(1, 4), F(1, 2), F(3, 4)), (F(3, 4), F(1, 2), F(1, 4)))
    positive_duals = (tuple(F(a) for a in (0, 0, 0, 0, 0, 1)),) * 2
    verify_equilibrium(positive, (F(9, 8), F(7, 8)), positive_prices,
                       (F(1, 2), F(1, 2), F(1)), positive_prices, positive_duals)
    print("positive overlap: effective axes=(1/2,1,3/2); exact two-agent equilibrium")

    overlap = Instance(3, F(2), (Group((0, 1), F(1)), Group((1, 2), F(1))))
    classic = Instance(3, F(2), (Group((0, 1), F(1)), Group((2,), F(1))))
    budgets = (F(1), F(1))
    tastes = ((F(8), F(2), F(2)), (F(2), F(8), F(2)))
    deviations = (unit(3, 0), unit(3, 1))
    weights = (F(1), F(1))
    dual = (F(6), F(0), F(4))
    maximizer = (F(1), F(0), F(1))
    for name, instance in (("negative overlap", overlap), ("classic disjoint", classic)):
        require(not instance.criterion() and not vertex_containment_test(instance),
                "negative example passed criterion")
        upper, lower = verify_obstruction(instance, budgets, tastes, deviations,
                                           weights, dual, maximizer)
        print(f"{name}: full total feasible; weighted utility {upper} < {lower}")

    sixes = ((F(6), F(2), F(2)), (F(2), F(6), F(2)))
    expect_rejection(lambda: verify_obstruction(classic, budgets, sixes, deviations,
                     weights, (F(4), F(0), F(4)), maximizer), "8 changed to 6",
                     "weighted comparison is not a strict contradiction")
    verify_equilibrium(classic, budgets, sixes, (F(1, 2), F(1, 2), F(1)),
                       ((F(1), F(0), F(1, 2)), (F(0), F(1), F(1, 2))),
                       ((F(2), F(0), F(4)),) * 2)
    print("6-valued control: weighted bound=threshold=12; exact equilibrium exists")

    expect_rejection(lambda: verify_obstruction(classic, budgets, tastes, deviations,
                     weights, (F(5), F(0), F(4)), maximizer), "insufficient dual coefficient",
                     "dual combination does not dominate weighted utility")
    expect_rejection(lambda: verify_obstruction(classic, budgets, tastes,
                     ((F(2), F(0), F(0)), deviations[1]), weights, dual, maximizer),
                     "infeasible singleton deviation", "infeasible deviation")
    expect_rejection(lambda: verify_equilibrium(positive, (F(9, 8), F(7, 8)),
                     positive_prices, (F(1, 2), F(1, 2), F(1)),
                     (tuple(p + F(1, 4) for p in positive_prices[0]), positive_prices[1]),
                     positive_duals),
                     "seller columns above one", "seller column conditions fail")
    # Axis-only inspection misses the overlap obstruction; a mixed vertex detects it.
    require(all(feasible(tuple(overlap.axes()[j] * a for a in unit(3, j)),
                         overlap.cap_rows()) for j in range(3)), "axis control failed")
    require(not feasible((F(1), F(1), F(0)), overlap.cap_rows()),
            "mixed-vertex control was missed")
    print("negative controls: strictness, dual weights, deviation, seller, mixed vertex")
    print("PASS (exact rational arithmetic; no assertions; no files written)")


if __name__ == "__main__":
    main()
