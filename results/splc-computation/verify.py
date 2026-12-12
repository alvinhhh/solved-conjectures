#!/usr/bin/env python3
"""Exact checks for both directions of the SPLC computation result (Python 3.10+).

Run with no arguments for checks, or --show to print the sample equilibria.
All prices are single personalized prices on whole projects, including both
segments of a kinked component. Demand is computed over the original box
[0,B]^m by fractional knapsack. These finite checks do not prove hardness,
Brouwer existence, or correctness for every graph.
"""

from argparse import ArgumentParser
from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction as Q
import json


R, c, d = Q(10**9), Q(1, 10**6), Q(1, 10**3)
h, tau, D = c * d, Q(1, 10**13), Q(1, 10**30)
# Use the common bound on N times the per-buyer error.
eps = Q(1, 10**40)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def scalar_checks():
    """Worst-case rational substitutions for the numerical proof estimates."""
    checks = []

    def check(name, condition):
        require(condition, "Scalar bound failed: " + name)
        checks.append(name)

    amin, amax = 1 - 2*c - Q(11, 2)*h, 1 + h/2
    rmin, rmax = R - 3, R + 8*c + D + eps
    check("vertex coefficients", 0 < amin <= amax < 2)
    check("reservoir floor", R - 2 - eps > rmin > 0)
    check("one unit of box slack", R - 2 - 2*eps > 1)
    check("dual multiplier floor", Q(1, R) - eps >= Q(1, 2*R))
    check("sum of scaled dual errors", 2*R*eps <= D)
    check("H scale upper bound", 4*c*R/rmin + R*D <= 5*c)
    check("P scale lower error", (8*c+2*D+eps)/rmin <= Q(1, 10**14))
    check("P scale upper error", D <= Q(1, 10**14))
    check("reservoir ceiling", rmax <= R + 1)
    check("vertex price surplus", 1-eps-2*c*(1+D) >= c/2)
    check("edge price surplus", c-eps >= c/2)
    check("above-kink contradiction", (c/2)*tau > D)
    amin = 1-Q(2001, 1000)*c
    check("K spending lower bound", 1-c-D-c*(1+D)*(1+tau)-D >= amin > 0)
    check("K scale error", 1-(amin-D)/(1+tau) <= Q(201, 100)*c)
    fmax = 1+tau-amin
    check("H spending upper bound", fmax == Q(2001, 1000)*c+tau)
    e = c/100000
    check("reservoir spending error", 5*c*3/R+D*rmax <= e)
    minimum = (4*c-2*D-fmax-e)/(1+d)
    check("below-kink loss", D/tau <= Q(1, 10**16))
    check("below-kink price", 5*minimum-Q(1, 10**16) >= 9*c)
    check("edge funding contradiction", 9*c*amin > fmax)
    check("K vertex spending error", D*(1+tau)+c*(Q(201, 100)*c*(1+tau)+tau) <= e)
    check("H bid error", tau+3*D+e+e+5*c*d+2*D <= Q(6, 1000)*c)
    check("aggregate signal error",
          Q(2, 10**14)+2*Q(201, 100)*c*c+2*Q(6, 1000)*h < Q(2, 100)*h)
    check("low-branch denominator", 1/(1-Q(95, 100)) == 20)
    check("high-branch denominator", 1/Q(5, 100) == 20)
    check("low-branch strict margin", Q(3, 100)*h > 20*D)
    check("high-branch strict margin", Q(3, 100)*h > 21*D)
    check("rounding low threshold", Q(4, 10)+2*Q(1, 100) < Q(45, 100))
    check("rounding high threshold", Q(6, 10)-2*Q(1, 100) > Q(55, 100))
    check("rounding high response", Q(95, 100)-Q(1, 100) >= Q(9, 10))
    check("rounding low response", Q(5, 100)+Q(1, 100) <= Q(1, 10))

    return checks


@dataclass(frozen=True)
class Component:
    slope: Q
    kink: bool = False

    def value(self, amount):
        return self.slope * (min(amount, Q(1)) if self.kink else amount)


@dataclass
class Agent:
    budget: Q
    utility: dict


@dataclass
class Market:
    n: int
    edges: tuple
    agents: dict
    projects: tuple
    B: Q


@dataclass
class Candidate:
    amounts: dict
    prices: dict
    multipliers: dict


def whole_box_demand(agent, prices, B):
    """Return maximum utility at budget b with one price per whole project.

    Each linear component supplies B units of its slope. Each capped component
    supplies one positive-slope unit and B-1 zero-slope units. Skipping the latter
    cannot reduce the maximum. Common prices and nonincreasing slopes make the
    resulting fractional-knapsack solution respect every component's prefix.
    Free positive-slope segments are filled to the box bound before spending.
    """
    require(B >= 1, "This construction needs B >= 1")
    remaining, value, segments = agent.budget, Q(0), []
    for project, component in agent.utility.items():
        price, slope = prices[project], component.slope
        require(price >= 0 and slope >= 0, "Negative price or slope")
        length = Q(1) if component.kink else B
        if price == 0:
            value += length*slope
        elif slope > 0:
            segments.append((slope/price, project, length, slope, price))
    for _, _, length, slope, price in sorted(segments, reverse=True):
        take = min(length, remaining/price)
        value += take*slope
        remaining -= take*price
    return value


def dual_bound(agent, prices, B, multiplier):
    """Budget dual with the original [0,B] component domains retained."""
    value = multiplier*agent.budget
    for project, component in agent.utility.items():
        points = (Q(0), Q(1), B) if component.kink else (Q(0), B)
        value += max(component.value(t)-multiplier*prices[project]*t for t in points)
    return value


def family(n, edges, xs):
    """Generate rational trial allocations and prices, to be checked independently."""
    edges, xs = tuple(edges), tuple(map(Q, xs))
    require(n >= 2 and len(xs) == n, "Need at least two vertices")
    require(all(0 <= x <= 1 for x in xs), "Family input outside [0,1]")
    require(all(0 <= u < n and 0 <= v < n for u, v in edges), "Bad endpoint")
    outgoing = [[e for e, (u, _) in enumerate(edges) if u == v] for v in range(n)]
    incoming = [[e for e, (_, w) in enumerate(edges) if w == v] for v in range(n)]
    require(all(len(es) <= 2 for es in outgoing+incoming), "Degree exceeds two")
    k = [(1-c)/(1+c*xs[u]) for u, _ in edges]
    leftover = [4*c-(1-ke) for ke in k]
    outprice = [sum((c*k[e] for e in es), Q(0)) for es in outgoing]
    rs = [R+sum((leftover[e] for e in incoming[v]), Q(0))-xs[v]*(1-outprice[v])
          for v in range(n)]
    b = [leftover[e]/(rs[v]/R+d*xs[v]) for e, (_, v) in enumerate(edges)]
    a = [1-sum((b[e]/R for e in incoming[v]), Q(0)) for v in range(n)]
    t = [1-outprice[v]-sum((d*b[e] for e in incoming[v]), Q(0)) for v in range(n)]
    projects = tuple([f"x{v}" for v in range(n)]+[f"r{v}" for v in range(n)]
                     +[f"q{e}" for e in range(len(edges))])
    agents, sparse, multipliers = {}, {}, {}
    for v in range(n):
        name = f"P{v}"
        A = 1-c*len(outgoing[v])+h*(Q(1, 2)-3*len(incoming[v]))
        agents[name] = Agent(R, {f"r{v}": Component(Q(1)), f"x{v}": Component(A, True)})
        sparse[name] = {f"r{v}": a[v], f"x{v}": t[v]}
        multipliers[name] = 1/a[v]
    for e, (u, v) in enumerate(edges):
        agents[f"K{e}"] = Agent(1-c, {f"q{e}": Component(Q(1)), f"x{u}": Component(c)})
        sparse[f"K{e}"] = {f"q{e}": k[e], f"x{u}": c*k[e]}
        multipliers[f"K{e}"] = 1/k[e]
        agents[f"H{e}"] = Agent(4*c, {f"q{e}": Component(Q(5), True),
                                    f"r{v}": Component(1/R), f"x{v}": Component(d, True)})
        sparse[f"H{e}"] = {f"q{e}": 1-k[e], f"r{v}": b[e]/R, f"x{v}": d*b[e]}
        multipliers[f"H{e}"] = 1/b[e]
    prices = {name: {project: sparse[name].get(project, Q(0)) for project in projects}
              for name in agents}
    amounts = {f"x{v}": xs[v] for v in range(n)}
    amounts.update({f"r{v}": rs[v] for v in range(n)})
    amounts.update({f"q{e}": Q(1) for e in range(len(edges))})
    B = sum((agent.budget for agent in agents.values()), Q(0))
    return Market(n, edges, agents, projects, B), Candidate(amounts, prices, multipliers)


def verify(market, candidate):
    """Return explicit failures, checking the stronger exact family conditions."""
    errors = []

    def test(condition, message):
        if not condition:
            errors.append(message)

    test(set(candidate.amounts) == set(market.projects), "allocation dimensions")
    test(set(candidate.prices) == set(market.agents), "price dimensions")
    if errors:
        return errors
    test(all(0 <= z <= market.B for z in candidate.amounts.values()), "box bounds")
    test(sum(candidate.amounts.values(), Q(0)) == market.B, "total funding")
    for name, agent in market.agents.items():
        prices = candidate.prices[name]
        test(set(prices) == set(market.projects), name+": price dimensions")
        if set(prices) != set(market.projects):
            continue
        test(all(p >= 0 for p in prices.values()), name+": negative price")
        spent = sum((prices[j]*candidate.amounts[j] for j in market.projects), Q(0))
        test(spent <= agent.budget, name+": affordability")
        test(spent == agent.budget, name+": budget exhaustion")
        if all(p >= 0 for p in prices.values()):
            achieved = sum((component.value(candidate.amounts[j])
                            for j, component in agent.utility.items()), Q(0))
            optimum = whole_box_demand(agent, prices, market.B)
            test(achieved == optimum, name+": whole-box demand gap "+str(optimum-achieved))
            if name in candidate.multipliers:
                multiplier = candidate.multipliers[name]
                test(multiplier >= 0, name+": negative dual multiplier")
                if multiplier >= 0:
                    upper = dual_bound(agent, prices, market.B, multiplier)
                    test(upper == optimum, name+": dual/knapsack disagreement")
    if all(set(ps) == set(market.projects) for ps in candidate.prices.values()):
        for j in market.projects:
            test(sum((ps[j] for ps in candidate.prices.values()), Q(0)) == 1,
                 j+": aggregate price")
    y = [min(candidate.amounts[f"x{v}"], Q(1)) for v in range(market.n)]
    test(all(0 <= value <= 1 for value in y), "decoded box")
    for v in range(market.n):
        signal = sum((y[u] for u, w in market.edges if w == v), Q(0))
        test(signal >= Q(4, 10) or y[v] >= Q(9, 10), f"v{v}: low threshold")
        test(signal <= Q(6, 10) or y[v] <= Q(1, 10), f"v{v}: high threshold")
    return errors


def component_checks():
    """Check component estimates at zero, both sides of kinks, and box limits."""
    B, count = 2*R, 0
    zs = (Q(0), tau, Q(5, 100), Q(95, 100), 1-tau, 1-tau/10,
          Q(1), 1+tau/10, 1+tau, B/2, B-1)
    for kink in (False, True):
        for w in (Q(0), 1/R, c, d, Q(1), Q(5)):
            component = Component(w, kink)
            for T in (Q(0), c, Q(1), Q(2)):
                for p in sorted({Q(0), T*w/2, T*w, 2*T*w, Q(1)}):
                    for z in zs:
                        points = (Q(0), Q(1), B) if kink else (Q(0), B)
                        G = max(T*(component.value(t)-component.value(z))-p*(t-z) for t in points)
                        require(G >= 0, "Negative component gap")
                        require(p*z <= T*component.value(z)+G, "Upper spending estimate")
                        if not kink:
                            require(p >= T*w-G, "Linear one-unit estimate")
                            if z <= B/2:
                                require(abs(p*z-T*w*z) <= G, "Linear two-sided estimate")
                        elif z < 1:
                            require(p >= T*w-G/(1-z), "Below-kink price estimate")
                        elif z > 1:
                            require(p*(z-1) <= G, "Above-kink spending estimate")
                        count += 1
    # Direct demand checks include free linear utility and a zero-slope plateau.
    examples = [
        (Agent(Q(3), {"a": Component(Q(5), True), "b": Component(Q(1))}),
         {"a": Q(2), "b": Q(1)}, Q(10), Q(6)),
        (Agent(Q(1), {"a": Component(Q(1))}), {"a": Q(0)}, Q(7), Q(7)),
        (Agent(Q(3), {"a": Component(Q(2)), "b": Component(Q(1), True)}),
         {"a": Q(2), "b": Q(1)}, Q(4), Q(3)),
        (Agent(Q(3), {"a": Component(Q(1))}), {"a": Q(1)}, Q(2), Q(2)),
    ]
    for agent, prices, box, expected in examples:
        require(whole_box_demand(agent, prices, box) == expected, "Direct demand check")
    return count, len(examples)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--show", action="store_true", help="print exact sample allocations and prices")
    args = parser.parse_args()
    bounds = scalar_checks()
    components, demands = component_checks()
    print(f"PASS: {len(bounds)} scalar bounds; {components} component cases; {demands} demand cases")
    samples = [
        ("one-edge", 2, ((0, 1),), (1, 0)),
        ("directed-cycle-2", 2, ((0, 1), (1, 0)), (1, 0)),
        ("directed-cycle-4", 4, ((0, 1), (1, 2), (2, 3), (3, 0)), (1, 0, 1, 0)),
        ("two-in-two-out", 4, ((0, 2), (0, 3), (1, 2), (1, 3),
                               (2, 0), (2, 1), (3, 0), (3, 1)), (1, 1, 0, 0)),
        ("isolated-vertices", 2, (), (1, 1)),
        ("edge-and-isolate", 3, ((0, 1),), (1, 0, 1)),
    ]
    for name, n, edges, xs in samples:
        market, candidate = family(n, edges, xs)
        for v in range(n):
            P, x = market.agents[f"P{v}"], candidate.amounts[f"x{v}"]
            prices = candidate.prices[f"P{v}"]
            g = P.utility[f"x{v}"].slope*prices[f"r{v}"]-prices[f"x{v}"]
            require(min(Q(1), max(Q(0), x+g)) == x, name+": family fixed-point equation")
        errors = verify(market, candidate)
        require(not errors, name+": "+"; ".join(errors))
        print(f"PASS: {name}: {len(market.agents)} exact demands, budgets, clearing, decoding")
        if args.show:
            print(json.dumps({"example": name, "B": str(market.B),
                              "amounts": {j: str(z) for j, z in candidate.amounts.items()},
                              "nonzero_prices": {i: {j: str(p) for j, p in ps.items() if p}
                                                 for i, ps in candidate.prices.items()}}, sort_keys=True))
    wrong = [
        ("zero isolated vertices", *family(2, (), (0, 0))),
        ("zero cycle", *family(2, ((0, 1), (1, 0)), (0, 0))),
        ("near-kink isolated vertex", *family(2, (), (1-tau, 1))),
        ("near-zero edge target", *family(2, ((0, 1),), (1, tau))),
    ]
    market, candidate = family(2, ((0, 1),), (1, 0))
    badprice = deepcopy(candidate)
    badprice.prices["P0"]["r0"] -= Q(1, 10*R)
    wrong.append(("underpriced reservoir", market, badprice))
    negative = deepcopy(candidate)
    negative.prices["P0"]["q0"] = -c
    wrong.append(("negative personalized price", market, negative))
    for name, market, candidate in wrong:
        errors = verify(market, candidate)
        require(errors, "Accepted deliberately wrong candidate: "+name)
        if name in ("zero isolated vertices", "zero cycle", "near-kink isolated vertex", "near-zero edge target"):
            require(any("whole-box demand gap" in error for error in errors), "Missed bad demand: "+name)
            require(not any("affordability" in error or "exhaustion" in error or "aggregate price" in error
                            or "total funding" in error for error in errors), "Malformed negative control")
        print(f"PASS: rejected {name}: "+"; ".join(errors))


# The weak fixed-point map for general markets.
class TransferMarket:
    def __init__(self, budgets, lengths, slopes):
        self.budgets = tuple(map(Q, budgets))
        self.lengths = tuple(tuple(map(Q, row)) for row in lengths)
        self.slopes = tuple(tuple(tuple(map(Q, r)) for r in a) for a in slopes)
        self.n, self.m = len(budgets), len(lengths)
        require(self.n > 0 and self.m > 0 and min(self.budgets) > 0, "counts/budgets")
        self.B, self.b = sum(self.budgets), min(self.budgets)
        require(all(row and min(row) >= 0 and sum(row) == self.B
                    for row in self.lengths), "capacities")
        require(len(self.slopes) == self.n and all(len(a) == self.m
                and all(len(r) == len(c) and min(r) >= 0
                        and all(x >= y for x, y in zip(r, r[1:]))
                        for r, c in zip(a, self.lengths)) for a in self.slopes), "rates")
        # Absent positions are implicitly padded by zero lengths and slopes.
        self.k = max(map(len, self.lengths))
        self.K = self.m * self.k
        self.W = max(v for a in self.slopes for r in a for v in r)
        self.U = self.m * self.B * self.W
        self.L = 2 * (self.U + 1) / self.b
        self.D = self.m + 2 / self.L
        self.loss = 2 + self.D * self.U / self.b
        self.factors = (self.K * (self.B + self.W + self.L),
                        self.L + self.m * self.B + self.B, self.n * self.B)
        self.factor = sum(self.factors)
        self.M = max(2 + self.L, 1 + self.m * self.B + self.K,
                     3 + 4 * self.k / self.B)

    def tolerance(self, epsilon):
        require(isinstance(epsilon, (int, Q)) and epsilon > 0, "epsilon")
        eta = min(Q(1), epsilon / self.loss)
        return eta, eta / self.factor


def amounts(y):
    return [[sum(row) for row in agent] for agent in y]


def cost(p, x):
    return sum(a * b for a, b in zip(p, x))


def domain(m, s):
    y, lam, p = s
    require(len(y) == len(lam) == len(p) == m.n, "state shape")
    require(all(len(a) == len(q) == m.m and all(len(r) == len(c)
                and all(0 <= v <= cap for v, cap in zip(r, c))
                for r, c in zip(a, m.lengths)) for a, q in zip(y, p)), "demand box")
    require(all(0 <= v <= m.L for v in lam), "multiplier box")
    require(all(v >= 0 for row in p for v in row)
            and all(sum(row[j] for row in p) == 1 for j in range(m.m)), "simplex")


def step(m, s):
    y, lam, p = s
    Y = amounts(y)
    clip = lambda cap, v: min(cap, max(Q(0), v))
    yy = [[[clip(cap, v + r - lam[i] * p[i][j])
            for cap, v, r in zip(m.lengths[j], row, m.slopes[i][j])]
           for j, row in enumerate(a)] for i, a in enumerate(y)]
    ll = [clip(m.L, v + cost(q, x) - b)
          for v, q, x, b in zip(lam, p, Y, m.budgets)]
    pp = [[p[i][j] + sum(p[k][j] * max(0, Y[i][j] - Y[k][j])
              - p[i][j] * max(0, Y[k][j] - Y[i][j]) for k in range(m.n))
              / (m.n * m.B) for j in range(m.m)] for i in range(m.n)]
    return yy, ll, pp


def flat(s):
    y, lam, p = s
    return [v for a in y for row in a for v in row] + list(lam) + [v for q in p for v in q]


def residual(m, s, rho):
    domain(m, s)
    t = step(m, s)
    domain(m, t)
    r = max(abs(a - b) for a, b in zip(flat(s), flat(t)))
    require(rho >= 0 and r <= rho, "residual")
    return r


def price_identity(m, s, pp):
    Y = amounts(s[0])
    for j in range(m.m):
        z = max(a[j] for a in Y)
        gap = sum(q[j] * (z - a[j]) for q, a in zip(s[2], Y))
        for i in range(m.n):
            if Y[i][j] == z:
                require(m.n * m.B * (pp[i][j] - s[2][i][j]) == gap, "price direction")


def utility(m, i, x):
    value = Q(0)
    for j, total in enumerate(x):
        for cap, slope in zip(m.lengths[j], m.slopes[i][j]):
            used = min(total, cap)
            value, total = value + used * slope, total - used
    return value


def best_response(m, i, prices):
    # Original project prices apply to every segment, including free segments.
    money, value, paid = m.budgets[i], Q(0), []
    for q, caps, rates in zip(prices, m.lengths, m.slopes[i]):
        for cap, rate in zip(caps, rates):
            if q == 0:
                value += cap * rate
            else:
                paid.append((rate / q, q, cap, rate))
    for _, q, cap, rate in sorted(paid, reverse=True):
        used = min(cap, money / q)
        money -= q * used
        value += rate * used
    return value


def solution(m, x, p, epsilon):
    require(len(x) == m.m and all(0 <= v <= m.B for v in x), "output box")
    require(sum(x) <= m.B, "resources")
    require(len(p) == m.n and all(len(q) == m.m for q in p)
            and all(v >= 0 for q in p for v in q)
            and all(sum(q[j] for q in p) == 1 for j in range(m.m)), "output prices")
    for i, q in enumerate(p):
        require(cost(q, x) <= m.budgets[i], "affordability")
        require(best_response(m, i, q) <= utility(m, i, x) + epsilon, "best response")


def verify_transfer(m, s, epsilon):
    eta, rho = m.tolerance(epsilon)
    r = residual(m, s, rho)
    y, lam, p = s
    Y = amounts(y)
    z = [max(a[j] for a in Y) for j in range(m.m)]
    price_identity(m, s, step(m, s)[2])
    for i in range(m.n):
        demand = sum(max(Q(0), rate - lam[i] * p[i][j]) * cap
                     - (rate - lam[i] * p[i][j]) * v
                     for j, row in enumerate(y[i])
                     for cap, rate, v in zip(m.lengths[j], m.slopes[i][j], row))
        money = max((cost(p[i], Y[i]) - m.budgets[i]) * (v - lam[i])
                    for v in (Q(0), m.L))
        price = max(p[i][j] * (z[j] - Y[i][j]) for j in range(m.m))
        require(all(v <= f * rho <= eta for v, f in
                    zip((demand, money, price), m.factors)), "variational bounds")
    beta = m.b / (m.b + m.D * eta)
    solution(m, [beta * v for v in z], p, epsilon)
    if r == 0: solution(m, z, p, Q(0))


def changed(m, s, h, kind):
    y, lam, p = s
    y, lam, p = [[list(row) for row in a] for a in y], list(lam), [list(q) for q in p]
    if kind in ("y", "all"):
        d = min(h, m.lengths[0][0] / 2)
        y[0][0][0] += d if y[0][0][0] < m.lengths[0][0] / 2 else -d
    if kind in ("lambda", "all"):
        lam[0] += min(h, m.L / 2) * (1 if lam[0] < m.L / 2 else -1)
    if kind in ("price", "all") and m.n > 1:
        donor = max(range(m.n), key=lambda i: p[i][0])
        d = min(h, p[donor][0] / 2)
        p[donor][0] -= d
        p[(donor + 1) % m.n][0] += d
    return y, lam, p


def transfer_examples():
    f = Q
    sparse = TransferMarket((f(1, 3), f(2, 3)), ((f(1, 3), f(2, 3)), (f(2, 3), f(1, 3))),
                    (((3, 0), (0, 0)), ((0, 0), (2, 0))))
    sparse_s = ([[[f(1, 3), 0], [0, 0]], [[0, 0], [f(2, 3), 0]]], [f(1), f(1)], [[f(1), 0], [0, f(1)]])
    tied = TransferMarket((f(1, 6), f(1, 3), f(1, 2)), ((f(1, 5), f(4, 5)), (f(1, 4), f(1, 4), f(1, 2))),
                  (((1, 1), (1, 1, 1)),) * 3)
    tied_s = ([[[f(1, 5), f(2, 15)], [f(1, 4), f(1, 4), f(1, 6)]] for _ in range(3)],
              [f(6), f(3), f(2)], [[b, b] for b in tied.budgets])
    satiated = TransferMarket((f(2, 5),), ((f(1, 10), f(3, 10)), (f(2, 5),)), (((4, 0), (0,)),))
    satiated_s = ([[[f(1, 10), 0], [0]]], [f(0)], [[f(1), f(1)]])
    zero = TransferMarket((f(1, 7), f(2, 7), f(3, 7), f(1, 7)), ((1,), (1,)), (((0,), (0,)),) * 4)
    zero_s = ([[[f(1, 7)], [0]], [[0], [f(2, 7)]], [[f(1, 7)], [0]], [[0], [f(2, 7)]]],
              [f(0)] * 4, [[f(1, 4), 0], [0, f(1, 2)], [f(3, 4), 0], [0, f(1, 2)]])
    knapsack = TransferMarket((3,), ((1, 2), (1, 2)), (((f(5, 7), f(1, 3)), (f(3, 5), 0)),))
    knapsack_s = ([[[f(1), f(1)], [f(1), 0]]], [f(1, 3)], [[f(1), f(1)]])
    free = TransferMarket(sparse.budgets, sparse.lengths[:1] + ((f(1, 3),) * 3,),
                  (((5, 0), (1, 1, 0)), ((2, 0), (4, 0, 0))))
    free_s = ([[[f(1, 3), 0], [f(1, 3), 0, 0]]] * 2, [f(1), f(0)], [[f(0), f(1)], [f(1), f(0)]])
    cases = ((sparse, sparse_s), (tied, tied_s), (satiated, satiated_s),
             (zero, zero_s), (knapsack, knapsack_s), (free, free_s))
    reads, nonzero, rejects = 0, 0, 0
    for m, s in cases:
        residual(m, s, f(0))
        for epsilon in (f(1, 1000), f(1), m.loss, 2 * m.loss):
            h = m.tolerance(epsilon)[1] / (2 * (1 + m.M))
            for kind in ("exact", "y", "lambda", "price", "all"):
                if kind != "price" or m.n > 1:
                    t = s if kind == "exact" else changed(m, s, h, kind)
                    nonzero += residual(m, t, m.tolerance(epsilon)[1]) > 0
                    verify_transfer(m, t, epsilon)
                    reads += 1

    def reject(call, reason):
        nonlocal rejects
        try:
            call()
        except ValueError as error:
            require(str(error) == reason, "unexpected rejection: " + str(error))
            rejects += 1
        else:
            raise ValueError("accepted control: " + reason)

    epsilon, m, s = f(1, 1000), sparse, sparse_s
    eta, rho = m.tolerance(epsilon)
    t = changed(m, s, rho, "copy")
    t[0][0][0][1], t[0][1][1][0] = rho, f(2, 3) - rho
    require(residual(m, t, rho) == rho, "closed residual boundary")
    verify_transfer(m, t, epsilon)
    z = [max(a[j] for a in amounts(t[0])) for j in range(m.m)]
    reject(lambda: solution(m, z, t[2], epsilon), "affordability")
    reject(lambda: solution(m, [v * (m.b + m.D * eta) / m.b for v in z], t[2], epsilon), "resources")
    t[0][0][0][1] = 2 * rho
    reject(lambda: residual(m, t, rho), "residual")
    q = changed(tied, tied_s, f(1, 100), "y")
    rev = [[2 * v - w for v, w in zip(a, b)] for a, b in zip(q[2], step(tied, q)[2])]
    domain(tied, (q[0], q[1], rev))
    reject(lambda: price_identity(tied, q, rev), "price direction")
    for kind, reason in (("y", "demand box"), ("lambda", "multiplier box"), ("price", "simplex")):
        bad = changed(m, s, rho, "all")
        if kind == "y": bad[0][0][0][0] = m.lengths[0][0] + rho
        if kind == "lambda": bad[1][0] = m.L + rho
        if kind == "price": bad[2][0][0] += rho
        reject(lambda: residual(m, bad, rho), reason)
    reject(lambda: m.tolerance(f(0)), "epsilon")
    reject(lambda: m.tolerance(0.001), "epsilon")
    require(best_response(knapsack, 0, knapsack_s[2][0]) == f(173, 105), "knapsack oracle")
    require(best_response(free, 0, free_s[2][0]) == 2, "free-segment oracle")
    reject(lambda: solution(knapsack, [f(0), f(0)], knapsack_s[2], f(0)), "best response")
    print(f"PASS: {len(cases)} exact fixtures; {reads} readouts plus 1 residual-boundary readout")
    print(f"PASS: {nonzero} positive-residual perturbations; {rejects} rejection controls; eta cap and rho=0 checked")


def replication_example():
    """An asymmetric qualifying replicated pair whose raw means are unaffordable."""
    market, _ = family(2, (), (1, 1))
    n = len(market.agents)
    m, e = n**3, Q(1, 10**70)
    delta, mu = e / m, e / (100 * m**2)
    indices = range(m)
    levels = {(j, l): Q(1) for j in market.projects for l in indices}
    for l in indices:
        levels["r0", l] = R if l == 0 else (m * (R - 1 + mu) - R) / (m - 1)
        levels["r1", l] = R - 1 - mu
    require(sum(levels.values()) == m * market.B, "replicated funding")
    require(all(0 <= v <= m * market.B for v in levels.values()), "replicated box")
    rows = {}
    for name, buyer in market.agents.items():
        clone = Agent(buyer.budget, {(j, l): f for j, f in buyer.utility.items() for l in indices})
        prices = {jl: Q(int(jl[0] in buyer.utility), m) for jl in levels}
        prices["r0", 0] += (-mu if name == "P0" else mu) / R
        require(min(prices.values()) >= 0, "replicated price sign")
        require(sum(prices[jl] * v for jl, v in levels.items()) == buyer.budget, "replicated costs")
        achieved = sum(f.value(levels[jl]) for jl, f in clone.utility.items())
        require(whole_box_demand(clone, prices, m * market.B) <= achieved + e, "replicated demand")
        rows[name] = prices
    require(all(m * sum(row[jl] for row in rows.values()) == 1 for jl in levels),
            "replicated clearing")
    # All m buyers of a type have the same row. The prices on project copies
    # are summed before averaging across buyers, so the two factors m cancel.
    p = {i: {j: sum(row[j, l] for l in indices) for j in market.projects} for i, row in rows.items()}
    z = {j: sum(levels[j, l] for l in indices) / m for j in market.projects}
    raw = sum(p["P0"][j] * z[j] for j in z)
    require(raw - R == mu * (1 - mu) / R > 0, "expected failure of raw affordability")
    beta = c / (c + (1 + n * R) * delta)
    out = {j: beta * a for j, a in z.items()}
    require(sum(out.values()) <= market.B + eps / n, "repaired resources")
    for i, buyer in market.agents.items():
        require(sum(p[i][j] * v for j, v in out.items()) <= buyer.budget, "repaired costs")
        achieved = sum(f.value(out[j]) for j, f in buyer.utility.items())
        require(whole_box_demand(buyer, p[i], market.B) <= achieved + eps / n, "repaired demand")
    require(all(sum(row[j] for row in p.values()) == 1 for j in z), "repaired clearing")
    require(min(out["x0"], out["x1"]) >= Q(9, 10), "repaired decoding")
    print("PASS: asymmetric replicated prices and funding, raw overdraft and repaired answer")


if __name__ == "__main__":
    main()
    transfer_examples()
    replication_example()
