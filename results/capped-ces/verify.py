#!/usr/bin/env python3
"""Exact rational examples for mixed CES funding certificates.

Run with Python 3.10+; no third-party packages are needed. Rational exponents
are supported. The checks certify the supplied points, not existence in general.
"""

from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction as F
from math import lcm


class VerificationError(ValueError):
    """A required certificate condition failed."""


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def compare(left, right=()):
    """Compare products of (positive rational base, rational exponent) pairs.

    Clear exponent denominators, then compare an integer power of the ratio
    with 1. Zero exponents are omitted, including their base-domain checks.
    Individual irrational powers are never evaluated or approximated.
    """
    terms = [(base, exponent) for base, exponent in left if exponent]
    terms += [(base, -exponent) for base, exponent in right if exponent]
    for base, exponent in terms:
        require(isinstance(base, F) and base > 0, "power base must be positive rational")
        require(isinstance(exponent, F), "power exponent must be rational")
    denominator = lcm(*(exponent.denominator for _, exponent in terms))
    ratio = F(1)
    for base, exponent in terms:
        ratio *= base ** int(exponent * denominator)
    return (ratio > 1) - (ratio < 1)


def rational_power(base, exponent):
    """Construct a rational power only if its value is rational."""
    require(isinstance(base, F) and base > 0, "construction base must be positive rational")
    require(isinstance(exponent, F), "construction exponent must be rational")
    value = base ** exponent.numerator

    def root(number, degree):
        low, high = 0, number + 1
        while low + 1 < high:
            middle = (low + high) // 2
            if middle ** degree <= number:
                low = middle
            else:
                high = middle
        require(low ** degree == number, "construction has an irrational power")
        return low

    return F(root(value.numerator, exponent.denominator),
             root(value.denominator, exponent.denominator))


@dataclass
class Row:
    budget: F
    a: dict[str, F]
    exponent: F | None
    lambda_exp: F
    kind: str = "ces"


@dataclass
class Certificate:
    name: str
    rows: dict[str, Row]
    caps: dict[str, F | None]
    mu_exp: dict[str, F]
    spending: dict[tuple[str, str], F]
    q: dict[tuple[str, str], F]


def split(row):
    s = F(0) if row.kind == "leontief" else 1 / (2 - row.exponent)
    return s, 1 - s


def check_inputs(cert):
    require(bool(cert.rows) and bool(cert.caps), "empty market")
    require(set(cert.mu_exp) == set(cert.caps), "missing or extra column multiplier")
    total = F(0)
    edges, finite_edges = set(), set()
    for i, row in cert.rows.items():
        require(isinstance(row.budget, F) and row.budget > 0, "budget must be positive rational")
        require(isinstance(row.lambda_exp, F) and row.lambda_exp >= 1, "negative row multiplier")
        require(row.kind in ("ces", "leontief"), "unknown row kind")
        if row.kind == "ces":
            require(isinstance(row.exponent, F) and row.exponent <= 1, "invalid CES exponent")
        else:
            require(row.exponent is None, "Leontief must not carry a CES exponent")
        require(bool(row.a), "unsupported agent")
        for j, a in row.a.items():
            require(j in cert.caps, "unknown supported project")
            require(isinstance(a, F) and a > 0, "coefficient must be positive rational")
            edges.add((i, j))
            if row.kind == "ces":
                finite_edges.add((i, j))
        total += row.budget
    for j, cap in cert.caps.items():
        require(cap is None or (isinstance(cap, F) and cap > 0), "invalid original cap")
        require(any(edge[1] == j for edge in edges), "unsupported project")
        require(isinstance(cert.mu_exp[j], F) and cert.mu_exp[j] >= 1, "negative column multiplier")
    require(set(cert.spending) <= edges, "spending on an unsupported edge")
    require(set(cert.q) == finite_edges, "q must occur on exactly the finite-power edges")
    require(all(isinstance(b, F) and b >= 0 for b in cert.spending.values()), "invalid spending")
    require(all(isinstance(q, F) and q > 0 for q in cert.q.values()), "q must be positive rational")
    for row in cert.rows.values():
        for a in row.a.values():
            if row.kind == "ces":
                require(compare([(a, F(1)), (total, row.exponent - 1)]) > 0,
                        "finite-power coefficient scaling failed")
            else:
                require(a > total, "Leontief coefficient scaling failed")
    return total


def check_program(cert):
    """Check feasibility, complementary slacks and the three zero-gap parts."""
    total = check_inputs(cert)
    x = {j: sum((cert.spending.get((i, j), F(0)) for i in cert.rows), F(0))
         for j in cert.caps}
    prices = {}
    objective = []
    for i, row in cert.rows.items():
        s, ell = split(row)
        spent = sum((cert.spending.get((i, j), F(0)) for j in row.a), F(0))
        require(spent <= row.budget, "row exceeds budget")
        require(spent == row.budget or row.lambda_exp == 1, "row complementarity failed")
        objective.append((row.lambda_exp, row.budget))
        for j, a in row.a.items():
            edge = (i, j)
            b = cert.spending.get(edge, F(0))
            # Omit zero-weight logarithms before requiring a positive argument.
            require(not ell or x[j] > 0, "positive log weight at an unfunded project")
            if s:
                q = cert.q[edge]
                gap = compare([(a, s)], [(row.lambda_exp, F(1)),
                              (cert.mu_exp[j], F(1)), (q, s), (x[j], ell)])
                prices[edge] = b / x[j] if x[j] else q
                if x[j]:
                    require(q == prices[edge], "finite-power q differs from spending price")
            else:
                gap = compare([(a, F(1))], [(row.lambda_exp, F(1)),
                              (cert.mu_exp[j], F(1)), (x[j], F(1))])
                prices[edge] = b / x[j]
            require(gap <= 0, "log inequality failed")
            require(not b or gap == 0, "positive spending has a strict log slack")
            if b:
                if s:
                    objective.append((b / x[j], s * b))
                objective.append((a, -(s if s else F(1)) * b))
    for j, cap in cert.caps.items():
        working_cap = min(cap, 2 * total) if cap is not None else 2 * total
        require(x[j] <= working_cap, "working cap exceeded")
        require(x[j] == working_cap or cert.mu_exp[j] == 1, "column complementarity failed")
        if cert.mu_exp[j] > 1:
            require(cap is not None and x[j] == cap, "active working cap is not genuine")
        tau = 1 - sum((split(row)[0] * cert.q[i, j]
                       for i, row in cert.rows.items() if j in row.a and split(row)[0]), F(0))
        o = sum((split(row)[1] * cert.spending.get((i, j), F(0))
                 for i, row in cert.rows.items()), F(0))
        require(tau >= 0, "negative tau")
        if x[j]:
            require(tau == o / x[j], "column entropy gap is nonzero")
        else:
            require(all(row.kind == "ces" and row.exponent == 1
                        for row in cert.rows.values() if j in row.a),
                    "unfunded project has a nonlinear supporter")
        objective.append((cert.mu_exp[j], working_cap))
        if o:
            require(tau > 0, "positive entropy numerator over zero")
            objective.append((o / tau, o))
    # Independent direct evaluation of exp(objective), using rational products.
    require(compare(objective) == 0, "objective is not exactly zero")
    return x, prices


def check_market(cert, x, prices):
    """Check original caps, clearing and charges without q or log constraints."""
    edges = {(i, j) for i, row in cert.rows.items() for j in row.a}
    require(set(x) == set(cert.caps) and set(prices) == edges, "market support mismatch")
    require(all(isinstance(value, F) and value >= 0 for value in x.values()), "invalid funding")
    require(all(isinstance(value, F) and value >= 0 for value in prices.values()), "invalid price")
    for j, cap in cert.caps.items():
        require(cap is None or x[j] <= cap, "original cap exceeded")
        price_sum = sum((prices[i, j] for i, row in cert.rows.items() if j in row.a), F(0))
        require(price_sum == 1 if x[j] else price_sum <= 1, "price clearing failed")
        funded = sum((cert.spending.get((i, j), F(0)) for i in cert.rows), F(0))
        require(x[j] == funded, "funding differs from column spending")
    for i, row in cert.rows.items():
        charge = sum((prices[i, j] * x[j] for j in row.a), F(0))
        spent = sum((cert.spending.get((i, j), F(0)) for j in row.a), F(0))
        require(charge == spent and charge <= row.budget, "individual charge mismatch")


def check_demand(cert, x, prices):
    """Certify global individual optimality on the ORIGINAL box and budget.

    Finite rows use a concave representative and its supporting hyperplane.
    A tight budget uses kappa = exp(lambda) ** (2-r). With a slack budget,
    all liked coordinates must be capped. Leontief uses a capped minimizer,
    or a tight budget whose positive-price coordinates all minimize x/a.
    This check does not use q, mu, the working caps or entropy conditions.
    """
    for i, row in cert.rows.items():
        charge = sum((prices[i, j] * x[j] for j in row.a), F(0))
        require(charge <= row.budget, "demand point is unaffordable")
        require(all(x[j] >= 0 and (cert.caps[j] is None or x[j] <= cert.caps[j])
                    and prices[i, j] >= 0 for j in row.a), "invalid demand point")
        if row.kind == "leontief":
            level = min(x[j] / a for j, a in row.a.items())
            require(level > 0, "Leontief demand needs positive liked funding")
            minimizers = {j for j, a in row.a.items() if x[j] / a == level}
            if any(cert.caps[j] is not None and x[j] == cert.caps[j] for j in minimizers):
                continue
            require(charge == row.budget, "Leontief budget is slack without a capped minimizer")
            paid = {j for j in row.a if prices[i, j] > 0}
            require(bool(paid) and paid <= minimizers, "paid Leontief coordinate is not a minimizer")
            continue
        r = row.exponent
        require(all(x[j] > 0 or r == 1 for j in row.a), "undefined finite-row marginal")
        if charge < row.budget:
            require(all(cert.caps[j] is not None and x[j] == cert.caps[j] for j in row.a),
                    "slack finite-row budget has an uncapped liked project")
            continue
        for j, a in row.a.items():
            p = prices[i, j]
            require(p > 0, "finite-row demand price must be positive")
            marginal = [(a, F(1)), (x[j], r - 1)]
            budget_normal = [(p, F(1)), (row.lambda_exp, 2 - r)]
            sign = compare(marginal, budget_normal)
            if x[j] == 0:
                require(sign <= 0, "zero-coordinate demand normal has the wrong sign")
            elif cert.caps[j] is not None and x[j] == cert.caps[j]:
                require(sign >= 0, "capped demand normal has the wrong sign")
            else:
                require(sign == 0, "interior demand marginals disagree")


def verify(cert):
    x, prices = check_program(cert)
    check_market(cert, x, prices)
    check_demand(cert, x, prices)
    return x, prices


def make_certificate(name, x, caps, plans, mu=None, zero_q=None, strict_zero=None):
    """Build examples by choosing rational funding, prices and exp multipliers.

    A plan is (kind, exponent, exp(lambda), supported prices, extra budget).
    Coefficients are reverse-engineered; verification recomputes every check.
    """
    mu = {j: F(1) for j in x} if mu is None else mu
    zero_q = {} if zero_q is None else zero_q
    strict_zero = {} if strict_zero is None else strict_zero
    rows, spending, q = {}, {}, {}
    for i, (kind, r, lam, prices, extra) in plans.items():
        coefficients = {}
        for j, p in prices.items():
            edge = (i, j)
            spending[edge] = p * x[j]
            if kind == "leontief":
                require(x[j] > 0, "cannot construct unfunded Leontief edge")
                coefficients[j] = x[j] * lam * mu[j]
            else:
                q[edge] = p if x[j] else zero_q[edge]
                if r == 1:
                    coefficients[j] = q[edge] * lam * mu[j]
                else:
                    coefficients[j] = (q[edge] * rational_power(lam * mu[j], 2 - r)
                                       * rational_power(x[j], 1 - r))
                coefficients[j] *= strict_zero.get(edge, F(1))
        budget = sum((spending[i, j] for j in prices), F(0)) + extra
        rows[i] = Row(budget, coefficients, r, lam, kind)
    return Certificate(name, rows, caps, mu, spending, q)


def examples():
    x = {"first": F(1), "second": F(4)}
    plans = {}
    for name, r in (("linear", F(1)), ("product", F(0)), ("positive", F(1, 2)),
                    ("negative", F(-1)), ("inverse_square", F(-2))):
        plans[name] = ("ces", r, F(16), {"first": F(1, 6), "second": F(1, 5)}, F(0))
    plans["fixed"] = ("leontief", None, F(16), {"first": F(1, 6), "second": F(0)}, F(0))
    mixed = make_certificate("mixed uncapped", x, dict.fromkeys(x), plans)
    # A free liked coordinate lies strictly above the Leontief minimum.
    mixed.rows["fixed"].a["second"] = F(32)

    capped = make_certificate(
        "binding caps and slack rows", x, dict(x),
        {"linear": ("ces", F(1), F(4), dict.fromkeys(x, F(1, 3)), F(0)),
         "product": ("ces", F(0), F(1), dict.fromkeys(x, F(1, 3)), F(1)),
         "fixed": ("leontief", None, F(1), dict.fromkeys(x, F(1, 3)), F(1))},
        mu={"first": F(16), "second": F(36)})

    sparse = []
    for q, factor, label in ((F(1, 4), F(3, 4), "sparse unfunded, strict slack"),
                             (F(1), F(1), "sparse unfunded, unit total price")):
        sparse.append(make_certificate(
            label, {"funded": F(1), "unfunded": F(0)},
            {"funded": None, "unfunded": None},
            {"first": ("ces", F(1), F(8), {"funded": F(1, 2)}, F(0)),
             "second": ("ces", F(1), F(8), {"funded": F(1, 2), "unfunded": F(0)}, F(0))},
            zero_q={("second", "unfunded"): q},
            strict_zero={("second", "unfunded"): factor}))

    fractional = make_certificate(
        "fractional exponents and one binding cap",
        {"first": F(1), "second": F(64)}, {"first": F(1), "second": None},
        {"positive": ("ces", F(2, 3), F(64), {"first": F(1, 2), "second": F(1, 2)}, F(0)),
         "negative": ("ces", F(-1, 2), F(64), {"first": F(1, 2), "second": F(1, 2)}, F(0))},
        mu={"first": F(64), "second": F(1)})
    # Here the valid marginal scale is 2*sqrt(2). Only the combined products
    # are rational, so this example deliberately bypasses rational_power.
    irrational_scale = Certificate(
        "irrational marginal scale",
        {"positive": Row(F(10), {"first": F(4), "second": F(8)}, F(1, 2), F(2))},
        {"first": None, "second": None}, {"first": F(1), "second": F(1)},
        {("positive", "first"): F(2), ("positive", "second"): F(8)},
        {("positive", "first"): F(1), ("positive", "second"): F(1)})
    return [mixed, capped, *sparse, fractional, irrational_scale]


def expect_rejection(label, action):
    try:
        action()
    except VerificationError:
        return
    raise VerificationError(f"negative control was accepted: {label}")


def run():
    arithmetic_checks = [
        ([(F(2), F(1, 2)), (F(8), F(1, 2))], [(F(4), F(1))], 0),
        ([(F(2), F(1, 2))], [(F(7, 5), F(1))], 1),
        ([(F(2), F(1, 2))], [(F(10, 7), F(1))], -1),
        ([(F(4), F(-1, 2))], [(F(1, 2), F(1))], 0),
        ([(F(0), F(0))], [], 0),
    ]
    for left, right, sign in arithmetic_checks:
        require(compare(left, right) == sign, "exact arithmetic self-check failed")
    expect_rejection("zero power base", lambda: compare([(F(0), F(1))]))
    expect_rejection("irrational construction", lambda: rational_power(F(2), F(1, 2)))

    cases = examples()
    for cert in cases:
        x, _ = verify(cert)
        print(f"PASS {cert.name}: {len(cert.rows)} rows, {len(cert.q)} finite edges, "
              f"funding {sum(x.values(), F(0))}")

    mixed, capped, sparse, unit, fractional = cases[:5]
    controls = []

    def add(label, base, edit):
        shifted = deepcopy(base)
        edit(shifted)
        controls.append((label, lambda cert=shifted: verify(cert)))

    add("exponent above one", mixed, lambda c: setattr(c.rows["positive"], "exponent", F(3, 2)))
    add("floating exponent", mixed, lambda c: setattr(c.rows["positive"], "exponent", 0.5))
    add("missing exponent", mixed, lambda c: setattr(c.rows["positive"], "exponent", None))
    add("Leontief with exponent", mixed, lambda c: setattr(c.rows["fixed"], "exponent", F(0)))
    add("unknown kind", mixed, lambda c: setattr(c.rows["positive"], "kind", "other"))
    add("scaling equality", mixed, lambda c: c.rows["linear"].a.update(first=F(1)))
    add("shifted coefficient", mixed,
        lambda c: c.rows["positive"].a.update(first=c.rows["positive"].a["first"] * F(101, 100)))
    add("downward coefficient slack", mixed,
        lambda c: c.rows["product"].a.update(first=c.rows["product"].a["first"] * F(99, 100)))
    add("shifted q", mixed, lambda c: c.q.update({("linear", "first"): F(1, 7)}))
    add("zero q", mixed, lambda c: c.q.update({("linear", "first"): F(0)}))
    add("negative multiplier", mixed, lambda c: setattr(c.rows["linear"], "lambda_exp", F(1, 2)))
    add("shifted row multiplier", mixed, lambda c: setattr(c.rows["linear"], "lambda_exp", F(17)))
    add("row slack with multiplier", mixed,
        lambda c: setattr(c.rows["linear"], "budget", c.rows["linear"].budget + F(1, 10)))
    add("row over budget", mixed, lambda c: setattr(c.rows["linear"], "budget", F(1, 2)))
    add("column slack with multiplier", capped, lambda c: c.caps.update(first=F(2)))
    add("column above cap", capped, lambda c: c.caps.update(first=F(1, 2)))
    add("shifted spending", mixed, lambda c: c.spending.update({("linear", "first"): F(1, 5)}))
    add("unsupported spending", sparse, lambda c: c.spending.update({("first", "unfunded"): F(1, 10)}))
    add("unsupported q", sparse, lambda c: c.q.update({("first", "unfunded"): F(1, 10)}))
    add("zero-column total above one", unit, lambda c: c.q.update({("second", "unfunded"): F(2)}))
    add("strict zero-column inequality reversed", sparse,
        lambda c: c.rows["second"].a.update(unfunded=F(3)))

    def nonlinear_unfunded(cert):
        # Preserve the funded equality to isolate the empty-column domain test.
        cert.rows["second"].exponent = F(0)
        cert.rows["second"].a["funded"] = F(32)

    add("nonlinear unfunded support", sparse, nonlinear_unfunded)
    add("unpaid Leontief log slack reversed", mixed,
        lambda c: c.rows["fixed"].a.update(second=F(65)))
    add("shifted fractional exponent", fractional,
        lambda c: setattr(c.rows["negative"], "exponent", F(-2, 3)))
    add("shifted irrational-scale coefficient", cases[5],
        lambda c: c.rows["positive"].a.update(first=F(5)))

    # Exercise the independent checkers with extracted data, bypassing program checks.
    x, prices = verify(mixed)
    wrong_prices = dict(prices)
    wrong_prices["linear", "first"] += F(1, 100)
    controls.append(("independent price clearing", lambda: check_market(mixed, x, wrong_prices)))
    wrong_funding = dict(x)
    wrong_funding["first"] += F(1, 100)
    controls.append(("independent funding reconciliation", lambda: check_market(mixed, wrong_funding, prices)))
    demand_shift = deepcopy(mixed)
    demand_shift.rows["product"].a["first"] *= 2
    controls.append(("independent finite demand", lambda: check_demand(demand_shift, x, prices)))
    fixed_shift = deepcopy(mixed)
    fixed_shift.rows["fixed"].a["second"] = F(128)
    controls.append(("independent Leontief demand", lambda: check_demand(fixed_shift, x, prices)))
    slack_shift = deepcopy(mixed)
    slack_shift.rows["linear"].budget += 1
    controls.append(("independent slack-budget demand", lambda: check_demand(slack_shift, x, prices)))
    zero_x, zero_prices = verify(sparse)
    zero_shift = deepcopy(sparse)
    zero_shift.rows["second"].a["unfunded"] = F(3)
    controls.append(("independent zero demand normal", lambda: check_demand(zero_shift, zero_x, zero_prices)))
    cap_x, cap_prices = verify(fractional)
    cap_shift = deepcopy(fractional)
    cap_shift.rows["positive"].a["first"] = F(5)
    controls.append(("independent cap demand normal", lambda: check_demand(cap_shift, cap_x, cap_prices)))
    interior_shift = deepcopy(mixed)
    interior_shift.rows["linear"].a["first"] = F(8, 3)
    interior_shift.rows["linear"].a["second"] = F(8, 3)
    controls.append(("independent unequal marginal ratios", lambda: check_demand(interior_shift, x, prices)))

    for label, action in controls:
        expect_rejection(label, action)
    print(f"PASS {len(arithmetic_checks)} exact comparisons, 2 arithmetic rejection controls")
    print(f"PASS {len(controls)} certificate and independent-check rejection controls")
    print("All checks passed (exact rational arithmetic; no tolerances).")


if __name__ == "__main__":
    run()
