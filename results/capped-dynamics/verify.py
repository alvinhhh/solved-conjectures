#!/usr/bin/env python3
"""Reproducible numerical checks for capped Lindahl extragradient dynamics.

Run ``python3 verify.py``. Only the Python standard library is used. All samples
have a supplied saddle certificate, checked independently of the iteration.
These finite floating-point checks are not a general convergence proof.

The demand oracle is ordinary fractional knapsack, using ORIGINAL project caps
and no aggregate-budget restriction on the agent's alternative bundle.

>>> d = linear_demand((2., 1.), (1., 1.), (.25, math.inf), 1.)
>>> d.bundle, d.utility, d.spent
((0.25, 0.75), 1.25, 1.0)
>>> linear_demand((0., 1.), (0., 1.), (math.inf, math.inf), 2.).utility
2.0
>>> linear_demand((1.,), (0.,), (math.inf,), 1.).utility
inf
>>> linear_demand((1.,), (0.,), (.25,), 1.).utility
0.25
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import doctest
import math
import platform
import sys
import time
from typing import Sequence

Vector = tuple[float, ...]
Matrix = tuple[Vector, ...]
State = tuple[Vector, Vector]  # (lambda, raw x)


@dataclass(frozen=True)
class Demand:
    bundle: Vector
    utility: float
    spent: float


def linear_demand(values: Sequence[float], prices: Sequence[float],
                  caps: Sequence[float], budget: float) -> Demand:
    """Maximize a nonnegative linear utility over caps and one budget.

    Zero-value goods are ignored, including free goods with infinite caps. A
    free, positively valued good with infinite cap makes the supremum infinite.
    Positive-price goods are sorted by value/price, with index breaking ties.
    This oracle has no access to the saddle operator or its internal ceilings.
    """
    if not (len(values) == len(prices) == len(caps)):
        raise ValueError("demand dimensions differ")
    if not math.isfinite(budget) or budget < 0:
        raise ValueError("demand budget must be finite and nonnegative")
    if any(not math.isfinite(a) or a < 0 for a in values):
        raise ValueError("demand values must be finite and nonnegative")
    if any(not math.isfinite(p) or p < 0 for p in prices):
        raise ValueError("demand prices must be finite and nonnegative")
    if any(math.isnan(c) or c <= 0 for c in caps):
        raise ValueError("demand caps must be positive")
    y = [0.0] * len(values)
    paid = []
    for j, (a, p, cap) in enumerate(zip(values, prices, caps)):
        if a == 0:
            continue
        if p == 0:
            y[j] = cap
            if math.isinf(cap):
                return Demand(tuple(y), math.inf, 0.0)
        else:
            paid.append(j)
    paid.sort(key=lambda j: (-values[j] / prices[j], j))
    remaining = budget
    for j in paid:
        if remaining <= 0:
            break
        y[j] = min(caps[j], remaining / prices[j])
        remaining = max(0.0, remaining - prices[j] * y[j])
    utility = math.fsum(a * q for a, q in zip(values, y) if a > 0)
    spent = math.fsum(p * q for p, q in zip(prices, y) if p > 0)
    return Demand(tuple(y), utility, spent)


@dataclass(frozen=True)
class Problem:
    name: str
    a: Matrix
    budgets: Vector
    caps: Vector  # original caps, possibly +infinity
    v: Matrix
    logv: Matrix
    ceilings: Vector
    lambda_upper: Vector
    lipschitz_bound: float
    eta: float

    @property
    def n(self) -> int:
        return len(self.budgets)

    @property
    def m(self) -> int:
        return len(self.caps)

    @property
    def budget(self) -> float:
        return math.fsum(self.budgets)


def normalize_raw(a: Sequence[Sequence[float]]) -> Matrix:
    """The formal development's raw row scaling, with exact zero preservation.

    >>> normalize_raw(((0.5, 0.0, 2.0),))
    ((3.5, 0.0, 14.0),)
    """
    return tuple(tuple(0.0 if q == 0 else
                       2 * (1 + math.fsum(1/t for t in row if t > 0)) * q
                       for q in row) for row in a)


def make_problem(name: str, a: Sequence[Sequence[float]],
                 budgets: Sequence[float], caps: Sequence[float],
                 eta: float | None = None,
                 normalized_values: Sequence[Sequence[float]] | None = None) -> Problem:
    """Use fixed row-scaled values, or the formal development's raw scaling.

    The default scaling is v_ij=2*(1+sum_{k:a_ik>0} 1/a_ik)*a_ij.
    Supplied values must be positive row scalings of a, with v>=2 on support.
    """
    aa = tuple(tuple(float(q) for q in row) for row in a)
    bb, cc = tuple(map(float, budgets)), tuple(map(float, caps))
    if not bb or not cc or len(aa) != len(bb):
        raise ValueError("problem must have agents and projects")
    if any(len(row) != len(cc) for row in aa):
        raise ValueError("valuation dimensions differ")
    if any(not math.isfinite(b) or b <= 0 for b in bb):
        raise ValueError("budgets must be finite and positive")
    if any(math.isnan(c) or c <= 0 for c in cc):
        raise ValueError("caps must be positive")
    if any(not math.isfinite(q) or q < 0 for row in aa for q in row):
        raise ValueError("valuations must be finite and nonnegative")
    if any(not any(row[j] > 0 for row in aa) for j in range(len(cc))):
        raise ValueError("each project must have a supporter")
    total = math.fsum(bb)
    internal = tuple(min(c, 2 * total) for c in cc)
    vv = (tuple(tuple(float(q) for q in row) for row in normalized_values)
          if normalized_values is not None else normalize_raw(aa))
    if len(vv) != len(aa) or any(len(row) != len(cc) for row in vv):
        raise ValueError("normalized valuation dimensions differ")
    for raw, scaled in zip(aa, vv):
        factors = [v/a for a, v in zip(raw, scaled) if a > 0]
        if any((a == 0 and v != 0) or (a > 0 and v < 2)
               or not math.isfinite(v) for a, v in zip(raw, scaled)):
            raise ValueError("normalized values must preserve zeros and be >=2 on support")
        if factors and max(factors)-min(factors) > 1e-12 * max(factors):
            raise ValueError("normalized values must be positive row scalings")
    logv = tuple(tuple(math.log(q) if q > 0 else -math.inf for q in row)
                 for row in vv)
    upper = tuple(1 + math.fsum(q * c for q, c in zip(row, internal)) / b
                  for row, b in zip(vv, bb))
    # Square root of the squared Lipschitz bound in the proof.
    bound = math.sqrt(len(bb) + len(cc)) * (1 + math.fsum(1 + 2*c for c in internal))
    if not all(math.isfinite(q) for q in (*internal, *upper, bound)):
        raise ValueError("input exceeds this floating-point implementation's range")
    step = 0.9 / bound if eta is None else eta
    if not math.isfinite(step) or step <= 0 or step * bound >= 1:
        raise ValueError("eta must satisfy eta^2*(n+m)*(1+sum(1+2*c))^2 < 1")
    return Problem(name, aa, bb, cc, vv, logv, internal, upper, bound, step)


def prices_and_logs(problem: Problem, lam: Sequence[float]) -> tuple[Matrix, Vector]:
    """Evaluate prices and log S with column log-sum-exp; zeros remain zero."""
    p = [[0.0] * problem.m for _ in range(problem.n)]
    logs = []
    for j in range(problem.m):
        weights = [problem.logv[i][j] - lam[i] for i in range(problem.n)]
        shift = max(weights)
        terms = [math.exp(q - shift) for q in weights]
        den = math.fsum(terms)
        logs.append(shift + math.log(den))
        for i in range(problem.n):
            p[i][j] = terms[i] / den
    return tuple(map(tuple, p)), tuple(logs)


def operator(problem: Problem, z: State) -> State:
    lam, x = z
    p, logs = prices_and_logs(problem, lam)
    return (tuple(b - math.fsum(q*t for q, t in zip(row, x))
                  for b, row in zip(problem.budgets, p)),
            tuple(-q for q in logs))


def project(problem: Problem, base: State, field: State) -> State:
    """Clip base-eta*field to both finite coordinate boxes."""
    return (tuple(min(u, max(0.0, q - problem.eta*f))
                  for q, f, u in zip(base[0], field[0], problem.lambda_upper)),
            tuple(min(c, max(0.0, q - problem.eta*f))
                  for q, f, c in zip(base[1], field[1], problem.ceilings)))


def extragradient_step(problem: Problem, z: State) -> tuple[State, State]:
    w = project(problem, z, operator(problem, z))
    # Both projections use z as their base. Using w here is a different method.
    return project(problem, z, operator(problem, w)), w


def distance(z: State, w: State) -> float:
    return math.sqrt(math.fsum((a-b)**2 for zz, ww in zip(z, w)
                              for a, b in zip(zz, ww)))


def feasible_report(problem: Problem, z: State) -> tuple[Vector, Matrix, float]:
    lam, x = z
    p, _ = prices_and_logs(problem, lam)
    spend = [math.fsum(q*t for q, t in zip(row, x)) for row in p]
    rho = 1 / max(1.0, max(s/b for s, b in zip(spend, problem.budgets)))
    return tuple(rho*q for q in x), p, rho


def feasibility_error(problem: Problem, x: Sequence[float], p: Matrix) -> float:
    """Largest violation of caps, allocation feasibility, affordability, profit.

    Profit is checked separately at positive and zero-funded projects. There is
    no cap restriction on producer alternatives in the profit condition.
    """
    errors = [0.0, math.fsum(x) - problem.budget]
    errors.extend(-q for q in x)
    errors.extend(q-c for q, c in zip(x, problem.caps) if math.isfinite(c))
    errors.extend(-q for row in p for q in row)
    errors.extend(math.fsum(q*t for q, t in zip(row, x)) - b
                  for row, b in zip(p, problem.budgets))
    for j, q in enumerate(x):
        total_price = math.fsum(row[j] for row in p)
        errors.append(abs(total_price-1) if q > 0 else total_price-1)
    return max(errors)


def utility_regret(problem: Problem, x: Sequence[float], p: Matrix) -> float:
    gaps = []
    for a, row, b in zip(problem.a, p, problem.budgets):
        demand = linear_demand(a, row, problem.caps, b)
        gaps.append(demand.utility - math.fsum(q*t for q, t in zip(a, x)))
    return max(0.0, *gaps)


def entropy_objective(problem: Problem, x: Sequence[float], p: Matrix) -> float:
    """Program-16 objective at payments b_ij=p_ij*x_j; zero terms are zero."""
    return math.fsum(x[j] * p[i][j] * (problem.logv[i][j] - math.log(p[i][j]))
                     for i in range(problem.n) for j in range(problem.m)
                     if x[j] > 0 and p[i][j] > 0)


@dataclass(frozen=True)
class Sample:
    problem: Problem
    exact: State
    exact_prices: Matrix
    exact_sums: Vector
    initial: State | None = None
    features: str = ""


def certified_optimum(sample: Sample) -> float:
    """Check an independent saddle/entropy upper-bound certificate.

    Supplied prices and S are explicit analytic values, not operator outputs.
    Gibbs' inequality gives Q(d) <= sum B_i*lambda_i +
    sum c_j*max(log S_j,0) for every feasible payment matrix d. Equality at
    the supplied feasible payments certifies their global optimum.
    """
    problem, (lam, x), p, sums = (sample.problem, sample.exact,
                                 sample.exact_prices, sample.exact_sums)
    tol = 2e-12
    require(feasibility_error(problem, x, p) < tol, "analytic allocation infeasible")
    require(utility_regret(problem, x, p) < tol, "analytic allocation fails demand")
    require(all(abs(math.fsum(row[j] for row in p)-1) < tol
                for j in range(problem.m)), "analytic price column not normalized")
    for i in range(problem.n):
        require(0 <= lam[i] < problem.lambda_upper[i], "analytic dual outside box")
        for j in range(problem.m):
            rhs = math.exp(lam[i]) * p[i][j] * sums[j]
            require(abs(problem.v[i][j] - rhs) < tol, "analytic price identity fails")
            require((problem.a[i][j] == 0) == (p[i][j] == 0), "zero mask changed")
        spend = math.fsum(q*t for q, t in zip(p[i], x))
        require(lam[i] == 0 or abs(spend-problem.budgets[i]) < tol,
                "analytic budget complementarity fails")
    for q, cap, s in zip(x, problem.ceilings, sums):
        require(0 <= q <= cap, "analytic raw allocation outside box")
        require(q == cap or s <= 1 + tol, "analytic upper project condition fails")
        require(q == 0 or s >= 1 - tol, "analytic lower project condition fails")
    primal = entropy_objective(problem, x, p)
    dual = math.fsum(b*l for b, l in zip(problem.budgets, lam)) + math.fsum(
        c*max(math.log(s), 0.0) for c, s in zip(problem.ceilings, sums))
    require(abs(primal-dual) < tol, "analytic primal/dual objectives differ")
    return primal


def samples() -> tuple[Sample, ...]:
    inf, log = math.inf, math.log
    def p(name, a, b, c):
        fixed = tuple(tuple(0 if q == 0 else 2*q/min(t for t in row if t > 0)
                            for q in row) for row in a)
        return make_problem(name, a, b, c, normalized_values=fixed)
    nonunique = p("nonunique/asymmetric", ((1, 1),), (.1,), (inf, inf))
    slack = p("slack/structural-zeros", ((1, 0), (1, 1)), (.08, .02), (.02, inf))
    return (
        Sample(p("one/infinite-cap", ((1,),), (.1,), (inf,)),
               ((log(2),), (.1,)), ((1,),), (1,), features="original infinite cap"),
        Sample(p("all-caps/slack", ((1,),), (.1,), (.025,)),
               ((0,), (.025,)), ((1,),), (2,), features="cap sum below budget"),
        Sample(p("disjoint/zeros", ((1, 0), (0, 1)), (.075, .05), (inf, inf)),
               ((log(2), log(2)), (.075, .05)), ((1, 0), (0, 1)), (1, 1),
               features="zero valuations and zero personalized prices"),
        Sample(p("dominated/zero-funding", ((2, 1),), (.1,), (inf, inf)),
               ((log(4),), (.1, 0)), ((1, 1),), (1, .5),
               features="unfunded positively valued project"),
        Sample(p("binding/mixed-caps", ((2, 1),), (.1,), (.025, inf)),
               ((log(2),), (.025, .075)), ((1, 1),), (2, 1),
               features="binding finite cap and infinite cap"),
        Sample(p("shared/heterogeneous", ((2, 1), (1, 2)), (.1, .1), (inf, inf)),
               ((log(6), log(6)), (.1, .1)), ((2/3, 1/3), (1/3, 2/3)), (1, 1),
               features="coupled personalized prices"),
        Sample(slack, ((0, log(2)), (.02, 1/75)), ((2/3, 0), (1/3, 1)), (3, 1),
               ((slack.lambda_upper[0], 0), slack.ceilings),
               "slack donor budget; start on dual and project upper faces"),
        Sample(make_problem("zero-valuation-row", ((.5,), (0,)), (.1, .02), (inf,)),
               ((log(3), 0), (.1,)), ((1,), (0,)), (1,),
               features="one indifferent participant with a slack budget"),
        Sample(p("nonunique/symmetric", ((1, 1),), (.1,), (inf, inf)),
               ((log(2),), (.05, .05)), ((1, 1),), (1, 1),
               features="continuum of optima; zero start"),
        Sample(nonunique, ((log(2),), (.02, .08)), ((1, 1),), (1, 1),
               ((.99*log(2),), (.02, .08)), "same continuum; asymmetric start"),
        Sample(make_problem("raw/default-scaling", ((.5,),), (.1,), (inf,)),
               ((log(3),), (.1,)), ((1,),), (1,),
               features="raw a=1/2, formal default scaling gives v=3"),
    )


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


@dataclass(frozen=True)
class Result:
    name: str
    steps: int
    state: State
    rho: float
    residual: float
    state_error: float
    regret: float
    objective_gap: float
    feasibility: float
    checkpoints: tuple[tuple[int, float], ...]


def run_sample(sample: Sample, residual_tolerance: float,
               max_steps: int) -> Result:
    problem = sample.problem
    optimum = certified_optimum(sample)
    z = sample.initial or ((0.0,) * problem.n, (0.0,) * problem.m)
    checkpoints = []
    for step in range(max_steps + 1):
        new, w = extragradient_step(problem, z)
        residual = distance(z, w) / problem.eta
        if step in (0, 100, 1000, 10000) or residual <= residual_tolerance:
            checkpoints.append((step, residual))
        if residual <= residual_tolerance:
            break
        z = new
    else:
        raise AssertionError(f"{problem.name}: no numerical convergence by {max_steps} steps")
    x, p, rho = feasible_report(problem, z)
    error = distance(z, sample.exact)
    regret = utility_regret(problem, x, p)
    gap = optimum - entropy_objective(problem, x, p)
    feasibility = feasibility_error(problem, x, p)
    require(error < 1e-5, f"{problem.name}: state differs from analytic target: {error:g}")
    require(regret < 1e-5, f"{problem.name}: demand regret: {regret:g}")
    require(-2e-12 <= gap < 1e-5, f"{problem.name}: entropy objective gap: {gap:g}")
    require(feasibility < 2e-12, f"{problem.name}: feasible output violation: {feasibility:g}")
    require(all(p[i][j] == 0 for i in range(problem.n) for j in range(problem.m)
                if problem.a[i][j] == 0), "zero prices lost")
    # A strict x_j=0 column still has a normalized price column.
    require(all(abs(math.fsum(row[j] for row in p)-1) < 2e-15
                for j in range(problem.m)), "price column does not sum to one")
    return Result(problem.name, step, z, rho, residual, error, regret,
                  max(0.0, gap), feasibility, tuple(checkpoints))


def negative_controls() -> tuple[str, ...]:
    """Deliberately wrong alternatives must be detected, without random trials."""
    detected = []
    box = make_problem("box-control", ((1, 0), (1, 1)), (.08, .02), (.02, math.inf))
    zero: State = ((0.0, 0.0), (0.0, 0.0))
    high = project(box, zero, ((-1e6, -1e6), (-1e6, -1e6)))
    low = project(box, high, ((1e6, 1e6), (1e6, 1e6)))
    require(high == (box.lambda_upper, box.ceilings) and low == zero,
            "finite upper/lower box clipping failed")
    single = make_problem("controls", ((1,),), (1,), (math.inf,), normalized_values=((2,),))
    z: State = ((0.0,), (0.0,))
    correct, w = extragradient_step(single, z)
    wrong = project(single, w, operator(single, w))
    exact_first_x = single.eta * math.log(2)
    require(abs(correct[1][0]-exact_first_x) < 1e-15, "old-base step formula wrong")
    require(abs(wrong[1][0]-2*exact_first_x) < 1e-15, "wrong-base control malformed")
    require(distance(correct, wrong) > .01, "wrong projection base escaped detection")
    detected.append("forecast used as second base")
    for eta in (0.0, 2/single.lipschitz_bound):
        try:
            make_problem("bad-step", ((1,),), (1,), (math.inf,), eta, ((2,),))
        except ValueError:
            pass
        else:
            raise AssertionError("invalid step accepted")
    detected.append("invalid step sizes")
    raw: State = ((0.0,), (2.0,))
    require(feasibility_error(single, raw[1], ((1.0,),)) >= 1,
            "unscaled overspending escaped detection")
    x, p, rho = feasible_report(single, raw)
    require(rho == .5 and x == (1.0,) and feasibility_error(single, x, p) == 0,
            "feasible reporting failed")
    # The one-project example uses the theorem's default step and normalization.
    budget = 1e-3
    eta = 1 / (1 + 2 * (1 + (1 + 4*budget))**2)
    tiny = make_problem("one-step-report", ((1,),), (budget,), (math.inf,), eta)
    raw1, pred = extragradient_step(tiny, z)
    require(pred == ((0.0,), (2*budget,)), "one-step predictor mismatch")
    require(distance(raw1, ((eta*budget,), (2*budget,))) < 1e-15,
            "one-step corrector mismatch")
    require(feasible_report(tiny, raw1) == ((budget,), ((1.0,),), .5),
            "one-step report mismatch")
    detected.append("unscaled overspending")
    require(feasibility_error(single, (1.0,), ((.9,),)) > .09,
            "positive-funding profit violation escaped detection")
    require(feasibility_error(single, (0.0,), ((1.1,),)) > .09,
            "zero-funding profit violation escaped detection")
    detected.append("profit failures at funded and unfunded columns")
    # At these valid personalized prices, agent 1 can demand 101 units. The
    # public allocation budget is 2 and the internal ceiling is only 4.
    shared = make_problem("original-demand", ((1,), (1,)), (1, 1), (math.inf,))
    price = (1/101,)
    original = linear_demand(shared.a[0], price, shared.caps, 1)
    clipped = linear_demand(shared.a[0], price, shared.ceilings, 1)
    require(abs(original.utility-101) < 1e-12 and clipped.utility == 4,
            "original-cap demand control malformed")
    require(original.utility - clipped.utility > 90,
            "internal ceilings in demand escaped detection")
    require(abs(utility_regret(shared, (0,), (price, (100/101,))) - 101) < 1e-12,
            "reported regret used a restricted demand set")
    detected.append("internal ceiling substituted into demand")
    # Finiteness must not be faked by imposing the public allocation budget.
    unbounded = linear_demand((1,), (0,), (math.inf,), 1)
    require(math.isinf(unbounded.utility), "free unbounded demand escaped detection")
    detected.append("free positively valued unbounded demand")
    return tuple(detected)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--max-steps", type=int, default=250_000)
    parser.add_argument("--residual-tol", type=float, default=2e-7)
    parser.add_argument("--details", action="store_true", help="print analytic data and residual checkpoints")
    args = parser.parse_args(argv)
    if args.max_steps < 1 or not 0 < args.residual_tol <= 2e-7:
        parser.error("max-steps must be positive; residual-tol must be in (0, 2e-7]")
    started = time.perf_counter()
    tests = doctest.testmod()
    require(tests.failed == 0, "doctests failed")
    controls = negative_controls()
    data = samples()
    results = [run_sample(s, args.residual_tol, args.max_steps) for s in data]
    require(distance(results[-2].state, results[-3].state) > .04,
            "nonunique starts did not select distinct observed limits")
    print(f"Python {platform.python_version()}; {tests.attempted} doctests; {len(controls)} negative controls")
    print("Sample step product eta^2*(n+m)*(1+sum_j(1+2*c_j))^2 = 0.81")
    print("sample                         steps    residual   state-error       regret      Q*-Q(X)    feasible")
    for result, sample in zip(results, data):
        print(f"{result.name:29s} {result.steps:6d} {result.residual:11.2e}"
              f" {result.state_error:13.2e} {result.regret:12.2e}"
              f" {result.objective_gap:12.2e} {result.feasibility:11.2e}")
        if args.details:
            print(f"  {sample.features}; eta={sample.problem.eta:.8g}; rho={result.rho:.10g}")
            print(f"  lambda={result.state[0]}; raw x={result.state[1]}")
            print(f"  residual checkpoints={result.checkpoints}")
    elapsed = time.perf_counter() - started
    print(f"PASS: {len(results)} certified tiny samples; elapsed {elapsed:.3f}s")
    print("Numerical evidence only: finite floating-point runs do not prove general convergence.")
    if args.details:
        print("Detected negative controls: " + "; ".join(controls))
    return 0


if __name__ == "__main__":
    sys.exit(main())
