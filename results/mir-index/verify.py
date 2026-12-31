#!/usr/bin/env python3
"""Exact finite verifier for Conjecture 1, arXiv:2502.12766v2, Section 6.1.

Run with Python 3, including python3 -O verify.py. Only the standard library
is needed. Every check raises explicitly; optimization cannot disable checks.

States are sets of unobserved arms. Section 3 supplies MIR(s), transitions,
terminal rewards, and the Bellman recursion (3). At a terminal state, average
the stated random reward over the independent product law. In particular,
the maximum in that reward is over A, while the index maximum is over U.

The optimal value is computed over ALL feasible vertices, including the pure
positive-arm vertex. No stochastic-order or P-valid optimality theorem is
used. A linear objective on a bounded polytope attains its maximum at a
vertex. Since every transition removes one arm, backward induction suffices.

Reference: https://arxiv.org/html/2502.12766v2
"""

from fractions import Fraction as F
from itertools import combinations, product


ARMS = ("P", "B", "C")
LAW = {
    "P": ((5, F(1, 2)), (-3, F(1, 2))),
    "B": ((5, F(1, 4)), (-3, F(3, 4))),
    "C": ((1, F(1, 2)), (-3, F(1, 2))),
}
STATES = tuple(frozenset(c) for n in range(4) for c in combinations(ARMS, n))
FULL = frozenset(ARMS)
ZERO = (F(0),) * 3


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def equal(actual, expected, label):
    require(actual == expected, f"{label}: got {actual}, expected {expected}")


def name(state):
    return "{" + ",".join(a for a in ARMS if a in state) + "}"


def expectation(function):
    return sum((prob * function(x) for x, prob in ATOMS), F(0))


ATOMS = []
for outcomes in product(*(LAW[a] for a in ARMS)):
    probability = F(1)
    for _, mass in outcomes:
        probability *= mass
    ATOMS.append((dict(zip(ARMS, (v for v, _ in outcomes))), probability))
equal(len(ATOMS), 8, "product-law atom count")
equal(sum((p for _, p in ATOMS), F(0)), 1, "product-law total mass")
for arm in ARMS:
    equal(sum((p for _, p in LAW[arm]), F(0)), 1, f"law mass {arm}")
    require(all(p > 0 for _, p in LAW[arm]), f"nonpositive mass for {arm}")
MEAN = {a: expectation(lambda x, a=a: x[a]) for a in ARMS}
equal(MEAN, {"P": F(1), "B": F(-1), "C": F(-1)}, "means")


def index(state, arm):
    require(arm in state and MEAN[arm] < 0, "index outside its domain")
    positive_probability = expectation(lambda x: int(x[arm] > 0))
    numerator = expectation(
        lambda x: max(x[a] for a in state) if x[arm] > 0 else 0
    )
    conditional_maximum = numerator / positive_probability
    value = numerator / abs(MEAN[arm])
    equal(value, positive_probability * conditional_maximum / abs(MEAN[arm]),
          f"conditional index identity {name(state)} {arm}")
    return value


def solve(rows, rhs):
    """Rational Gaussian elimination; return None for a singular system."""
    n = len(rhs)
    matrix = [list(row) + [value] for row, value in zip(rows, rhs)]
    for column in range(n):
        pivot = next((r for r in range(column, n) if matrix[r][column]), None)
        if pivot is None:
            return None
        matrix[column], matrix[pivot] = matrix[pivot], matrix[column]
        divisor = matrix[column][column]
        matrix[column] = [v / divisor for v in matrix[column]]
        for r in range(n):
            if r != column:
                multiplier = matrix[r][column]
                matrix[r] = [u - multiplier * v
                             for u, v in zip(matrix[r], matrix[column])]
    return tuple(matrix[r][-1] for r in range(n))


def feasible(state, portfolio):
    return (len(portfolio) == 3
            and all(p >= 0 for p in portfolio)
            and sum(portfolio) == 1
            and all(p == 0 for a, p in zip(ARMS, portfolio) if a not in state)
            and sum(p * MEAN[a] for a, p in zip(ARMS, portfolio)) >= 0)


def vertices(state):
    """Enumerate all active-constraint intersections of MIR(state).

    For n variables the normalization is one equality. A vertex has n-1
    additional independent active constraints, chosen from n nonnegativity
    boundaries and the mean-zero boundary. Enumerating all such choices is
    exhaustive, including degenerate vertices; singular choices are skipped.
    """
    arms = tuple(a for a in ARMS if a in state)
    n = len(arms)
    if not n:
        return ()
    boundaries = [tuple(F(i == j) for i in range(n)) for j in range(n)]
    boundaries.append(tuple(MEAN[a] for a in arms))
    found = set()
    for active in combinations(boundaries, n - 1):
        point = solve([(F(1),) * n, *active], [F(1)] + [F(0)] * (n - 1))
        if point is None:
            continue
        portfolio = tuple(point[arms.index(a)] if a in state else F(0) for a in ARMS)
        if feasible(state, portfolio):
            found.add(portfolio)
    return tuple(sorted(found))


def pure(arm):
    return tuple(F(a == arm) for a in ARMS)


def pair(positive, negative):
    denominator = MEAN[positive] - MEAN[negative]
    return tuple(-MEAN[negative] / denominator if a == positive
                 else MEAN[positive] / denominator if a == negative
                 else F(0) for a in ARMS)


VERTICES = {s: vertices(s) for s in STATES}
for state in STATES:
    # Independently check against the simplex edges cut by the mean plane.
    positives = [a for a in ARMS if a in state and MEAN[a] > 0]
    negatives = [a for a in ARMS if a in state and MEAN[a] < 0]
    expected = {pure(a) for a in positives}
    expected.update(pair(a, b) for a in positives for b in negatives)
    equal(set(VERTICES[state]), expected, f"complete vertices {name(state)}")


def terminal_reward(state, realization):
    require(not VERTICES[state], "reward requested at nonterminal state")
    explored = FULL - state
    if any(realization[a] > 0 for a in explored):
        return max(realization.values())
    return 0


TERMINAL = {s: expectation(lambda x, s=s: terminal_reward(s, x))
            for s in STATES if not VERTICES[s]}
equal(TERMINAL, {frozenset(): F(53, 16), frozenset("B"): F(3),
                 frozenset("C"): F(25, 8), frozenset("BC"): F(5, 2)},
      "all terminal expected rewards")

INDICES = {s: {a: index(s, a) for a in ARMS if a in s and MEAN[a] < 0}
           for s in STATES}
equal(INDICES, {
    frozenset(): {}, frozenset("P"): {},
    frozenset("B"): {"B": F(5, 4)},
    frozenset("C"): {"C": F(1, 2)},
    frozenset("PB"): {"B": F(5, 4)},
    frozenset("PC"): {"C": F(3, 2)},
    frozenset("BC"): {"B": F(5, 4), "C": F(1)},
    FULL: {"B": F(5, 4), "C": F(7, 4)},
}, "all state indices")


def index_policy(state):
    if not VERTICES[state]:
        return None
    if not INDICES[state]:
        return pure("P")
    best = max(INDICES[state], key=INDICES[state].get)
    return pair("P", best)


def b_first_policy(state):
    if state == FULL:
        return pair("P", "B")
    return index_policy(state)


def action_value(state, portfolio, values):
    require(feasible(state, portfolio), f"infeasible action at {name(state)}")
    return sum((p * values[state - {a}] for a, p in zip(ARMS, portfolio) if p), F(0))


def evaluate(policy):
    values = {}
    for state in STATES:
        if state in TERMINAL:
            equal(policy(state), None, f"terminal policy {name(state)}")
            values[state] = TERMINAL[state]
        else:
            action = policy(state)
            require(action in VERTICES[state], f"policy vertex {name(state)}")
            values[state] = action_value(state, action, values)
    return values


INDEX_VALUE = evaluate(index_policy)
B_FIRST_VALUE = evaluate(b_first_policy)
OPT = {}
ACTION_VALUES = {}
for state in STATES:
    if state in TERMINAL:
        OPT[state] = TERMINAL[state]
    else:
        ACTION_VALUES[state] = {p: action_value(state, p, OPT) for p in VERTICES[state]}
        OPT[state] = max(ACTION_VALUES[state].values())

EXPECTED_COMMON = {**TERMINAL, frozenset("P"): F(53, 16),
                   frozenset("PB"): F(101, 32), frozenset("PC"): F(103, 32)}
equal(INDEX_VALUE, {**EXPECTED_COMMON, FULL: F(181, 64)}, "index policy all states")
equal(B_FIRST_VALUE, {**EXPECTED_COMMON, FULL: F(183, 64)}, "B-first policy all states")
equal(OPT, B_FIRST_VALUE, "Bellman optimum all states")
equal(ACTION_VALUES[FULL], {pure("P"): F(5, 2), pair("P", "B"): F(183, 64),
                           pair("P", "C"): F(181, 64)}, "root vertex values")
equal(index_policy(FULL), pair("P", "C"), "strict index choice")
equal(OPT[FULL] - INDEX_VALUE[FULL], F(1, 32), "strict optimality gap")


def path_value(state, policy):
    """Second evaluation: sum terminal probabilities times atom rewards."""
    leaves = {}

    def visit(current, probability):
        if current in TERMINAL:
            leaves[current] = leaves.get(current, F(0)) + probability
            return
        for arm, mass in zip(ARMS, policy(current)):
            if mass:
                visit(current - {arm}, probability * mass)

    visit(state, F(1))
    equal(sum(leaves.values()), 1, f"terminal path mass {name(state)}")
    return expectation(lambda x: sum((p * terminal_reward(s, x)
                                     for s, p in leaves.items()), F(0)))


def extra_example():
    """Independent path sums over all 16 reward vectors for the supplement."""
    laws = (((-6, F(2, 5)), (8, F(3, 5))), ((-4, F(2, 3)), (3, F(1, 3))),
            ((-2, F(2, 3)), (1, F(1, 3))), ((-2, F(3, 4)), (2, F(1, 4))))
    atoms = []
    for a, b, c, d in product(*laws):
        atoms.append(((a[0], b[0], c[0], d[0]), a[1] * b[1] * c[1] * d[1]))
    equal(sum(w for x, w in atoms), 1, "four-arm total mass")
    mu = [sum(x[j] * w for x, w in atoms) for j in range(4)]
    equal(mu, [F(12, 5), F(-5, 3), -1, -1], "four-arm means")

    def score(j, remaining):
        return sum(w * max(x[i] for i in remaining)
                   for x, w in atoms if x[j] > 0) / -mu[j]
    negative = (1, 2, 3)
    equal([score(j, negative) for j in negative],
          [F(3, 5), F(11, 18), F(7, 12)], "residual scores")
    equal([score(j, (1, 3)) for j in (1, 3)],
          [F(3, 5), F(7, 12)], "after removing 2")

    def value(order, table):
        reach, result = F(1), F(0)
        for k in range(4):
            removed = (0,) + order[:k]
            reward = sum(w * max(x) for x, w in atoms
                         if any(x[j] > 0 for j in removed))
            equal(reward, table[k], f"terminal reward {removed}")
            r = mu[0] / (mu[0] - mu[order[k]]) if k < 3 else F(0)
            result += reach * (1 - r) * reward
            reach *= r
        equal(reach, 0, "four-arm remaining mass")
        return result
    first = value((2, 1, 3), [F(24, 5), F(227, 45), F(239, 45), F(27, 5)])
    second = value((1, 3, 2), [F(24, 5), F(26, 5), F(16, 3), F(27, 5)])
    equal((first, second, second - first),
          (F(1351204, 264435), F(450528, 88145), F(76, 52887)), "supplement")


def main():
    extra_example()
    print("means:", ", ".join(f"{a}={MEAN[a]}" for a in ARMS))
    for state in STATES:
        for policy, values in ((index_policy, INDEX_VALUE), (b_first_policy, B_FIRST_VALUE)):
            equal(path_value(state, policy), values[state],
                  f"path/atom evaluation {policy.__name__} {name(state)}")
        indices = ", ".join(f"{a}={v}" for a, v in INDICES[state].items()) or "none"
        print(f"state {name(state)}: f={indices}; index={INDEX_VALUE[state]}; "
              f"B-first={B_FIRST_VALUE[state]}; OPT={OPT[state]}")
        for portfolio, value in ACTION_VALUES.get(state, {}).items():
            print(f"  vertex {portfolio}: Bellman value={value}")
    print("PASS: all states, product atoms, feasible vertices, policies and optimum checked.")
    print("Index chooses C: 181/64; B-first attains OPT=183/64; gap=1/32.")


if __name__ == "__main__":
    main()
