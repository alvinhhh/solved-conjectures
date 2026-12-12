#!/usr/bin/env python3
"""Exact rational certificates for capped public-goods Program (16).

Run with Python 3.10+ and no dependencies. See PROOF.md for the global bound.
No floating-point logarithm, numerical optimizer, or tolerance is used.
"""

from dataclasses import dataclass, replace
from fractions import Fraction as Q
from typing import Callable


Vector = tuple[Q, ...]
Matrix = tuple[Vector, ...]


def vector(values: str) -> Vector:
    return tuple(Q(value) for value in values.split())


def matrix(*rows: str) -> Matrix:
    return tuple(vector(row) for row in rows)


@dataclass(frozen=True)
class Instance:
    name: str
    v: Matrix
    budgets: Vector
    caps: Vector
    r: Vector
    s: Vector
    first: Matrix
    second: Matrix
    expected_utility: Vector


class Rejected(ValueError):
    pass


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise Rejected(reason)


def shape(a: Matrix, n: int, m: int) -> bool:
    return len(a) == n and all(len(row) == m for row in a)


def funds(b: Matrix) -> Vector:
    return tuple(sum(col, Q(0)) for col in zip(*b))


def spending(b: Matrix) -> Vector:
    return tuple(sum(row, Q(0)) for row in b)


def utility(v: Matrix, b: Matrix) -> Vector:
    x = funds(b)
    return tuple(sum((a * c for a, c in zip(row, x)), Q(0)) for row in v)


def validate_data(t: Instance) -> None:
    n, m = len(t.budgets), len(t.caps)
    require(n > 0 and m > 0, "nonempty dimensions")
    require(shape(t.v, n, m), "valuation dimensions")
    require(len(t.r) == n and len(t.s) == m, "dual dimensions")
    require(all(z > 0 for z in t.budgets + t.caps), "positive budgets and finite positive caps")
    require(all(z == 0 or z > 1 for row in t.v for z in row), "scaled valuations")
    require(all(any(z > 0 for z in row) for row in t.v), "nonempty valuation rows")
    require(all(any(z > 0 for z in col) for col in zip(*t.v)), "nonempty valuation columns")
    require(sum(t.caps) >= sum(t.budgets), "aggregate cap condition")


def feasible(t: Instance, b: Matrix) -> None:
    require(shape(b, len(t.budgets), len(t.caps)), "contribution dimensions")
    require(all(z >= 0 for row in b for z in row), "nonnegative contributions")
    require(all(v != 0 or z == 0 for row_v, row_b in zip(t.v, b)
                for v, z in zip(row_v, row_b)), "valuation support")
    require(all(a <= c for a, c in zip(spending(b), t.budgets)), "budget feasibility")
    require(all(a <= c for a, c in zip(funds(b), t.caps)), "cap feasibility")


def dual_mass(t: Instance) -> Vector:
    return tuple(sum((t.v[i][j] / t.r[i] for i in range(len(t.r))), Q(0))
                 for j in range(len(t.s)))


def validate_dual(t: Instance) -> None:
    require(all(z >= 1 for z in t.r + t.s), "nonnegative logarithmic multipliers")
    require(all(z <= s for z, s in zip(dual_mass(t), t.s)), "Gibbs dual inequality")


def equality_defects(t: Instance, b: Matrix) -> tuple[str, ...]:
    """Each returned defect proves a strictly positive gap from the dual bound."""
    defects = []
    for i, (spent, budget, r) in enumerate(zip(spending(b), t.budgets, t.r)):
        if r > 1 and spent < budget:
            defects.append(f"budget complementarity row {i + 1}")
    mass = dual_mass(t)
    for j, (x, cap, s) in enumerate(zip(funds(b), t.caps, t.s)):
        if s > 1 and x < cap:
            defects.append(f"cap complementarity column {j + 1}")
        if x > 0:
            if mass[j] < s:
                defects.append(f"strict Gibbs mass column {j + 1}")
            if any(b[i][j] / x != t.v[i][j] / (t.r[i] * s)
                   for i in range(len(t.r))):
                defects.append(f"Gibbs shares column {j + 1}")
    return tuple(defects)


def add_log(signature: dict[int, Q], coefficient: Q, argument: Q) -> None:
    """Represent rational multiples of log(rational) in a prime-log basis."""
    require(argument > 0, "positive logarithm argument")
    for integer, sign in ((argument.numerator, 1), (argument.denominator, -1)):
        prime = 2
        while prime * prime <= integer:
            exponent = 0
            while integer % prime == 0:
                integer //= prime
                exponent += 1
            if exponent:
                signature[prime] = signature.get(prime, Q(0)) + coefficient * sign * exponent
            prime += 1
        if integer > 1:
            signature[integer] = signature.get(integer, Q(0)) + coefficient * sign


def cleaned(signature: dict[int, Q]) -> dict[int, Q]:
    return {prime: coefficient for prime, coefficient in sorted(signature.items()) if coefficient}


def objective_signature(t: Instance, b: Matrix) -> dict[int, Q]:
    result: dict[int, Q] = {}
    x = funds(b)
    for i, row in enumerate(b):
        for j, amount in enumerate(row):
            if amount > 0:
                add_log(result, amount, t.v[i][j] * x[j] / amount)
    return cleaned(result)


def bound_signature(t: Instance) -> dict[int, Q]:
    result: dict[int, Q] = {}
    for coefficient, argument in zip(t.budgets + t.caps, t.r + t.s):
        add_log(result, coefficient, argument)
    return cleaned(result)


def certify(t: Instance, b: Matrix) -> None:
    validate_data(t)
    feasible(t, b)
    validate_dual(t)
    defects = equality_defects(t, b)
    require(not defects, ", ".join(defects))
    require(objective_signature(t, b) == bound_signature(t), "symbolic objective attains bound")


def certify_pair(t: Instance) -> None:
    certify(t, t.first)
    certify(t, t.second)
    require(t.first != t.second, "distinct contributions")
    require(funds(t.first) != funds(t.second), "distinct project funding")
    require(utility(t.v, t.first) == utility(t.v, t.second), "equal utilities")
    require(utility(t.v, t.first) == t.expected_utility, "expected utilities")
    require(any(x == c for x, c in zip(funds(t.first), t.caps)), "some binding cap")


CASES = (
    Instance(
        "binding-cap-redistribution",
        matrix("4 2 2", "6 3 3"), vector("2 2"), vector("1 3 3"),
        vector("4 6"), vector("2 1 1"),
        matrix("1/2 1/2 1", "1/2 1/2 1"),
        matrix("1/2 1 1/2", "1/2 1 1/2"), vector("10 15")),
    Instance(
        "zero-valuations-changing-support",
        matrix("6 2 2", "8 8/3 8/3", "0 10/3 10/3"),
        vector("3/2 3/2 1"), vector("1 4 4"),
        vector("6 8 10"), vector("2 1 1"),
        matrix("1/2 0 1", "1/2 0 1", "0 0 1"),
        matrix("1/2 1 0", "1/2 1 0", "0 1 0"), vector("12 16 10")),
    Instance(
        "nonidentical-shares-rational-cap",
        matrix("2 6 4 8", "9 3 6 6"), vector("13/9 11/9"),
        vector("2 2 2 2/3"), vector("8 12"), vector("1 1 1 3/2"),
        matrix("1/8 3/8 1/2 4/9", "3/8 1/8 1/2 2/9"),
        matrix("1/4 3/4 0 4/9", "3/4 1/4 0 2/9"), vector("40/3 16")),
    Instance(
        "slack-individual-budget",
        matrix("4 2 2", "6 3 3", "2 0 0"), vector("7/4 7/4 2"),
        vector("1 4 4"), vector("4 6 1"), vector("4 1 1"),
        matrix("1/4 1/2 1", "1/4 1/2 1", "1/2 0 0"),
        matrix("1/4 1 1/2", "1/4 1 1/2", "1/2 0 0"), vector("10 15 2")),
    Instance(
        "strictly-dominated-zero-column",
        matrix("4 2 2 2", "6 3 3 2"), vector("2 2"), vector("1 3 3 1"),
        vector("4 6"), vector("2 1 1 1"),
        matrix("1/2 1/2 1 0", "1/2 1/2 1 0"),
        matrix("1/2 1 1/2 0", "1/2 1 1/2 0"), vector("10 15")),
)


def changed(b: Matrix, changes: tuple[tuple[int, int, Q], ...]) -> Matrix:
    rows = [list(row) for row in b]
    for i, j, delta in changes:
        rows[i][j] += delta
    return tuple(tuple(row) for row in rows)


def reject(label: str, action: Callable[[], None], expected_reason: str) -> None:
    try:
        action()
    except Rejected as error:
        require(expected_reason in str(error), f"unexpected rejection for {label}: {error}")
        print(f"NEGATIVE {label}: rejected ({expected_reason})")
    else:
        raise Rejected(f"negative control accepted: {label}")


def negative_controls() -> int:
    t = CASES[0]
    eighth = Q(1, 8)
    bad_shares = changed(t.first, ((0, 1, eighth), (1, 1, -eighth),
                                   (0, 2, -eighth), (1, 2, eighth)))
    feasible(t, bad_shares)
    require(utility(t.v, bad_shares) == t.expected_utility, "negative equal utilities")
    reject("equal-utilities-suboptimal", lambda: certify(t, bad_shares), "Gibbs shares")
    half = tuple(tuple(z / 2 for z in row) for row in t.first)
    feasible(t, half)
    reject("feasible-half-funding", lambda: certify(t, half), "budget complementarity")
    reject("budget-overflow", lambda: certify(t, changed(t.first, ((0, 1, eighth),))),
           "budget feasibility")
    cap_over = changed(t.first, ((0, 0, eighth), (0, 1, -eighth)))
    reject("cap-overflow", lambda: certify(t, cap_over), "cap feasibility")
    reject("negative-contribution", lambda: certify(t, changed(t.first, ((0, 1, Q(-1)),))),
           "nonnegative contributions")
    zeros = CASES[1]
    reject("zero-valuation-support", lambda: certify(zeros, changed(
        zeros.first, ((2, 0, eighth), (2, 2, -eighth)))), "valuation support")
    reject("invalid-dual-bound", lambda: certify(replace(t, r=vector("1 6")), t.first),
           "Gibbs dual inequality")
    reject("negative-dual-multiplier", lambda: certify(replace(t, r=vector("1/2 6")), t.first),
           "nonnegative logarithmic multipliers")
    reject("identical-pair", lambda: certify_pair(replace(t, second=t.first)),
           "distinct contributions")
    outside = Instance("unscaled-boundary", matrix("1 1"), vector("1"), vector("1 1"),
                       vector("1"), vector("1 1"), matrix("1 0"), matrix("0 0"), vector("1"))
    feasible(outside, outside.first)
    feasible(outside, outside.second)
    validate_dual(outside)
    require(objective_signature(outside, outside.first) == {} ==
            objective_signature(outside, outside.second) == bound_signature(outside),
            "unscaled boundary optimality")
    require(utility(outside.v, outside.first) != utility(outside.v, outside.second),
            "unscaled boundary unequal utilities")
    reject("unscaled-nonunique-utilities", lambda: certify_pair(outside), "scaled valuations")
    return 10


def pretty(values: Vector) -> str:
    return "(" + ", ".join(str(value) for value in values) + ")"


def main() -> None:
    print("Exact rational Gibbs certificates for Program (16)")
    for t in CASES:
        certify_pair(t)
        expression = " + ".join(f"{coefficient}*log({prime})"
                                for prime, coefficient in bound_signature(t).items()) or "0"
        print(f"PASS {t.name}")
        print(f"  funding {pretty(funds(t.first))} -> {pretty(funds(t.second))}")
        print(f"  utilities {pretty(utility(t.v, t.first))}")
        print(f"  exact optimum {expression}")
    controls = negative_controls()
    print(f"PASS: {len(CASES)} distinct optimal pairs, {2 * len(CASES)} global optimality certificates, "
          f"{controls} negative controls")


if __name__ == "__main__":
    main()
