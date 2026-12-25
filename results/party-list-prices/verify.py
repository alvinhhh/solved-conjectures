"""Exact proof that a party-list Phragmen cost game has no pure equilibrium.

Budget 100.  Party X: 78 voters, projects x1, x2, delivery cost 40 each.
Party I: 9 voters, project i, delivery cost 8.95.
Party E: 55 voters, project e, delivery cost 55.

For a fixed tie order, every run of the rule is a "trace": the order in which
projects are considered and whether each is bought.  The profiles with a given
trace form a polyhedron.  The profiles from which project p can profitably move
to a cost with a given trace also form a polyhedron, found by eliminating p's
new cost.  The program shows that the second family covers all of the first.

Uncovered regions are split recursively.  Each region found empty has a Farkas
certificate, and each region found nonempty has a rational point; both are
checked by substitution.  A point covered by no deviation is an equilibrium,
so the procedure decides existence instead of sampling.

The projects x1 and x2 are interchangeable, so by default only the 12 tie
orders ranking x1 above x2 are run.  Use --all to run all 24 directly.

Standard library only.  No check relies on the assert statement.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import lcm
import sys

NAMES = ("x1", "x2", "i", "e")
PARTY = (0, 0, 1, 2)
N = 4


class Failure(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Failure(message)


class Game:
    def __init__(self, voters, delivery, budget=100):
        self.voters = voters
        self.delivery = tuple(Fraction(d) for d in delivery)
        self.budget = Fraction(budget)


# --- The rule, run directly on numbers -------------------------------------

def simulate(game, cost, rank):
    """Return the trace ((project, bought), ...) by advancing the accounts."""
    account = [Fraction(0)] * 3
    remaining, left, trace = game.budget, set(range(N)), []
    while left:
        def wait(p):
            return (cost[p] - account[PARTY[p]]) / game.voters[PARTY[p]]
        p = min(left, key=lambda q: (wait(q), rank[q]))
        elapsed = wait(p)
        require(elapsed >= 0, "time ran backwards")
        for k in range(3):
            account[k] += elapsed * game.voters[k]
        bought = cost[p] <= remaining
        if bought:
            remaining -= cost[p]
            account[PARTY[p]] = Fraction(0)
        trace.append((p, bought))
        left.remove(p)
    return tuple(trace)


def payoff(game, cost, rank, p):
    won = (p, True) in simulate(game, cost, rank)
    return cost[p] - game.delivery[p] if won else Fraction(0)


# --- Linear constraints  a.x <= b  or  a.x < b,  with integer entries ------

def constraint(coefficients, bound, strict):
    values = [Fraction(v) for v in (*coefficients, bound)]
    scale = lcm(*(v.denominator for v in values))
    values = [int(v * scale) for v in values]
    return tuple(values[:-1]), values[-1], strict


def negate(c):
    a, b, strict = c
    return tuple(-v for v in a), -b, not strict


def holds(c, x):
    a, b, strict = c
    value = sum(u * v for u, v in zip(a, x))
    return value < b if strict else value <= b


def scaled(x):
    """Integers (X, D) with x = X / D, for fast exact tests."""
    scale = lcm(*(v.denominator for v in x))
    return tuple(int(v * scale) for v in x), scale


def holds_scaled(c, point):
    a, b, strict = c
    x, scale = point
    value = a[0] * x[0] + a[1] * x[1] + a[2] * x[2] + a[3] * x[3]
    return value < b * scale if strict else value <= b * scale


def first_step(game, last, spent, left, p, bought, rank):
    """Constraints saying p is considered next, with the given result.

    last[k] is the linear form for party k's latest purchase time, and spent
    marks the projects bought so far.
    """
    def due(q):
        row = list(last[PARTY[q]])
        row[q] += Fraction(1, game.voters[PARTY[q]])
        return row

    now, result = due(p), []
    for q in sorted(left - {p}):
        gap = [u - v for u, v in zip(now, due(q))]
        result.append(constraint(gap, 0, rank[p] > rank[q]))
    total = list(spent)
    total[p] = 1
    fits = constraint(total, game.budget, False)
    result.append(fits if bought else negate(fits))
    return result, now, total


# --- Exact feasibility by the dual simplex method --------------------------

class Region:
    """Constraints on x >= 0, with a solved tableau that children reuse.

    Slack k is b_k - a_k.x.  Each row states den * slack in terms of
    (constant, infinitesimal, four nonbasic slacks).  A strict constraint
    lowers its slack by a positive infinitesimal.
    """

    def __init__(self):
        self.constraints = []
        self.rows = {}
        self.nonbasic = list(range(N))
        self.den = 1
        for j in range(N):
            unit = tuple(-int(j == k) for k in range(N))
            self.constraints.append((unit, 0, False))

    def row_of(self, k):
        if k in self.rows:
            return self.rows[k]
        row = [0] * (N + 2)
        row[2 + self.nonbasic.index(k)] = self.den
        return row

    def with_constraints(self, extra):
        """Return the smaller region, or None if it is certified empty."""
        child = Region.__new__(Region)
        child.constraints = list(self.constraints)
        child.rows = dict(self.rows)
        child.nonbasic = list(self.nonbasic)
        child.den = self.den
        for a, b, strict in extra:
            row = [self.den * b, -self.den * strict, 0, 0, 0, 0]
            for j in range(N):
                if a[j]:
                    row = [u - a[j] * v for u, v in zip(row, self.row_of(j))]
            child.rows[len(child.constraints)] = row
            child.constraints.append((a, b, strict))
        return child if child.solve() else None

    def solve(self):
        for _ in range(10000):
            bad = [k for k, row in self.rows.items() if (row[0], row[1]) < (0, 0)]
            if not bad:
                return True
            k = min(bad)
            row = self.rows[k]
            usable = [j for j in range(N) if row[2 + j] > 0]
            if not usable:
                self.check_empty(k, row)
                return False
            self.pivot(k, min(usable, key=lambda j: self.nonbasic[j]))
        raise Failure("simplex iteration limit")

    def pivot(self, k, j):
        old, row, column = self.den, self.rows.pop(k), 2 + j
        entering, pivot = self.nonbasic[j], row[2 + j]
        for name, other in self.rows.items():
            factor = other[column]
            new = [(pivot * u - factor * v) // old for u, v in zip(other, row)]
            new[column] = factor
            self.rows[name] = new
        solved = [-v for v in row]
        solved[column] = old
        self.rows[entering] = solved
        self.nonbasic[j] = k
        self.den = pivot

    def check_empty(self, k, row):
        """Nonnegative multipliers must combine to 0 < 0 or 0 <= negative."""
        weights = [(self.constraints[k], self.den)]
        weights += [(self.constraints[self.nonbasic[j]], -row[2 + j])
                    for j in range(N)]
        require(all(w >= 0 for _, w in weights), "negative multiplier")
        for j in range(N):
            require(sum(w * c[0][j] for c, w in weights) == 0, "bad combination")
        bound = sum(w * c[1] for c, w in weights)
        strict = any(w > 0 and c[2] for c, w in weights)
        require(bound < 0 or (bound == 0 and strict), "not a contradiction")
        COUNTS["empty"] += 1

    def point(self):
        rows = [self.row_of(j) for j in range(N)]
        step = Fraction(1)
        for _ in range(400):
            x = tuple((r[0] + step * r[1]) / self.den for r in rows)
            if all(holds(c, x) for c in self.constraints):
                return x
            step /= 2
        raise Failure("no rational point extracted")


# --- Profitable deviations -------------------------------------------------

class Deviation:
    """Project p moves to a cost y whose trace funds p, and gains by it."""

    def __init__(self, game, p, constraints, was_winner):
        self.p = p
        self.lower, self.upper, self.fixed = [], [], []
        profit = [0] * N
        profit[p] = int(was_winner)
        self.lower.append((tuple(profit),
                           Fraction(0) if was_winner else game.delivery[p], True))
        self.lower.append(((0,) * N, Fraction(0), False))
        for a, b, strict in constraints:
            slope = a[p]
            rest = tuple(0 if j == p else a[j] for j in range(N))
            if slope == 0:
                self.fixed.append((rest, b, strict))
                continue
            line = tuple(Fraction(-v, slope) for v in rest)
            side = self.upper if slope > 0 else self.lower
            side.append((line, Fraction(b, slope), strict))
        self.projected = None

    def cost_at(self, x):
        """A profitable new cost at profile x, or None if there is none."""
        if not all(holds(c, x) for c in self.fixed):
            return None

        def at(bound):
            return sum(u * v for u, v in zip(bound[0], x)) + bound[1]
        low = max((at(b), b[2]) for b in self.lower)
        high = min((at(b), not b[2]) for b in self.upper)
        if low[0] < high[0]:
            return (low[0] + high[0]) / 2
        if low[0] == high[0] and not low[1] and high[1]:
            return low[0]
        return None

    def projection(self):
        """Constraints on the profile equivalent to: some such y exists."""
        if self.projected is None:
            found = dict.fromkeys(self.fixed)
            for la, lb, ls in self.lower:
                for ua, ub, us in self.upper:
                    a = [u - v for u, v in zip(la, ua)]
                    found[constraint(a, ub - lb, ls or us)] = None
            self.projected = list(found)
        return self.projected


@lru_cache(maxsize=None)
def deviation(game, p, constraints, was_winner):
    """Tie orders share most deviations, so build each one once."""
    return Deviation(game, p, constraints, was_winner)


# --- The covering search ---------------------------------------------------

COUNTS = {"traces": 0, "nodes": 0, "empty": 0}


def all_traces(game, rank):
    """Every trace with a nonempty region, by branching on each step."""
    def extend(trace, constraints, region, last, spent, left):
        if not left:
            yield trace, constraints, region
            return
        for p in sorted(left):
            for bought in (True, False):
                new, now, total = first_step(
                    game, last, spent, left, p, bought, rank)
                smaller = region.with_constraints(new)
                if smaller is None:
                    continue
                times = list(last)
                if bought:
                    times[PARTY[p]] = now
                yield from extend(trace + ((p, bought),), constraints + new,
                                  smaller, times, total if bought else spent,
                                  left - {p})

    start = [[Fraction(0)] * N for _ in range(3)]
    return extend((), [], Region(), start, [0] * N, frozenset(range(N)))


def best_split(region, available, x):
    """Pick a deviation that works at x and leaves the fewest pieces.

    The pieces cover every point of the region where the deviation fails.
    """
    point = scaled(x)
    outside = {}
    best = None, None
    for move in available:
        conditions = move.projection()
        if not all(holds_scaled(c, point) for c in conditions):
            continue
        for c in conditions:
            if c not in outside:
                outside[c] = region.with_constraints([negate(c)])
        pieces, earlier = [], []
        for c in conditions:
            if outside[c] is None:
                continue
            piece = outside[c].with_constraints(earlier)
            if piece is not None:
                pieces.append(piece)
            earlier.append(c)
            if best[0] is not None and len(pieces) >= len(best[1]):
                break
        if best[0] is None or len(pieces) < len(best[1]):
            best = move, pieces
        if len(pieces) <= 1:
            break
    return best


def find_equilibrium(game, rank):
    """Return an equilibrium for this tie order, or None if none exists."""
    traces = list(all_traces(game, rank))
    moves = {}
    for p in range(N):
        for was_winner in (False, True):
            moves[p, was_winner] = [
                deviation(game, p, tuple(constraints), was_winner)
                for trace, constraints, _ in traces if (p, True) in trace]
    for trace, _, region in traces:
        COUNTS["traces"] += 1
        winners = {p for p, bought in trace if bought}
        available = [m for p in range(N) for m in moves[p, p in winners]]
        # A winner below its delivery cost gains by reporting the delivery cost.
        floors = [constraint([-int(j == p) for j in range(N)],
                             -game.delivery[p], False) for p in sorted(winners)]
        region = region.with_constraints(floors)
        stack = [region] if region is not None else []
        while stack:
            region = stack.pop()
            COUNTS["nodes"] += 1
            x = region.point()
            require(simulate(game, x, rank) == trace, "trace mismatch")
            move, pieces = best_split(region, available, x)
            if move is None:
                return x
            y = move.cost_at(x)
            require(y is not None, "projection admits no deviation")
            changed = x[:move.p] + (y,) + x[move.p + 1:]
            require(payoff(game, changed, rank, move.p)
                    > payoff(game, x, rank, move.p), "deviation does not pay")
            stack.extend(pieces)
    return None


# --- Entry point -----------------------------------------------------------

GAME = Game((78, 9, 55), (40, 40, Fraction(179, 20), 55))
ZERO_I = Game((78, 9, 55), (40, 40, 0, 55))
WEAKER = Game((50, 8, 55), (0, 40, 0, 55))


def is_equilibrium(game, x, rank):
    """Decide one profile exactly, over every real unilateral deviation."""
    for p in range(N):
        now = payoff(game, x, rank, p)
        if now < 0:
            return False
        won = (p, True) in simulate(game, x, rank)
        for trace, constraints, _ in all_traces(game, rank):
            if (p, True) in trace:
                move = Deviation(game, p, constraints, won)
                if move.cost_at(x) is not None:
                    return False
    return True


def controls():
    """Games and profiles whose status is known, checked in both directions."""
    first = (0, 1, 2, 3)
    t = Fraction(99, 100)
    v = (100 - 9 * t) / 2
    tied = (v, v, 9 * t, 55 * t)
    underbid = (Fraction(30), Fraction(30), Fraction(560, 63), Fraction(3850, 63))
    require(is_equilibrium(ZERO_I, tied, first), "control 1")
    require(not is_equilibrium(GAME, tied, first), "control 2")
    require(is_equilibrium(WEAKER, underbid, first), "control 3")
    for game in (ZERO_I, WEAKER):
        x = find_equilibrium(game, first)
        require(x is not None and is_equilibrium(game, x, first), "control 4")


def main(arguments):
    if arguments not in ([], ["--all"]):
        print("usage: verify.py [--all]")
        return 2
    orders = list(permutations(range(N)))
    if not arguments:
        orders = [o for o in orders if o.index(0) < o.index(1)]
    try:
        require(PARTY[0] == PARTY[1] and GAME.delivery[0] == GAME.delivery[1],
                "x1 and x2 are not interchangeable")
        controls()
        print("controls: 3 profiles classified, equilibria found in 2 games")
        for key in COUNTS:
            COUNTS[key] = 0
        for order in orders:
            rank = tuple(order.index(p) for p in range(N))
            x = find_equilibrium(GAME, rank)
            label = " > ".join(NAMES[p] for p in order)
            if x is not None:
                shown = ", ".join(f"{n}={v}" for n, v in zip(NAMES, x))
                raise Failure(f"equilibrium for {label}: {shown}")
            print(f"no equilibrium for {label}")
    except Failure as error:
        print(f"FAILED: {error}")
        return 1
    print("regions: {traces}, search nodes: {nodes}, "
          "Farkas certificates: {empty}".format(**COUNTS))
    print(f"VERIFIED: no pure equilibrium for any of the 24 tie orders "
          f"({len(orders)} run directly)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
