#!/usr/bin/env python3
"""Boolean circuits for the directed grid problem. Python 3.9+, standard library.

Run without arguments for finite checks. The constructor takes a fixed market
and emits a straight-line circuit. Only a single candidate node is input to
the circuit. Words are tuples of wire numbers, least significant bit first.
The small-grid test enumerates cells independently to check both neighbors.
The large example checks local moves and a known answer, without following
the path. These examples do not prove complexity bounds.
"""

from array import array
from collections import defaultdict
from fractions import Fraction as F
from itertools import chain, combinations, permutations, product, zip_longest
from math import ceil, prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def bits(x, width=None):
    """Constant unsigned word. Wire 0 is false and wire 1 is true."""
    size = max(1, x.bit_length()) if width is None else width
    require(0 <= x < 1 << size, "constant does not fit")
    return tuple((x >> j) & 1 for j in range(size))


def trim(x):
    # Only constant zero wires can be removed during construction.
    k = len(x)
    while k > 1 and x[k - 1] == 0:
        k -= 1
    return tuple(x[:k]) or (0,)


def pad(x, size):
    return tuple(x[:size]) + (0,) * max(0, size - len(x))


class Circuit:
    """Two-input AND, OR and unary NOT. Each gate uses only earlier wires."""

    NOT, AND, OR = range(3)

    def __init__(self, size):
        self.size = size
        self.inputs = tuple(range(2, size + 2))
        self.op = bytearray()
        self.left = array("I")
        self.right = array("I")

    def gate(self, operation, a, b):
        index = self.size + 2 + len(self.op)
        require(0 <= a < index and 0 <= b < index, "forward reference")
        self.op.append(operation)
        self.left.append(a)
        self.right.append(b)
        return index

    def neg(self, a):
        if a < 2:
            return 1 - a
        return self.gate(self.NOT, a, a)

    def both(self, a, b):
        if a == 0 or b == 0:
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        return self.gate(self.AND, a, b)

    def either(self, a, b):
        if a == 1 or b == 1:
            return 1
        if a == 0 or a == b:
            return b
        if b == 0:
            return a
        return self.gate(self.OR, a, b)

    def xor(self, a, b):
        if a == b:
            return 0
        return self.both(self.either(a, b), self.neg(self.both(a, b)))

    @staticmethod
    def reduce(operation, start, wires):
        for wire in wires:
            start = operation(start, wire)
        return start

    def all(self, wires):
        return self.reduce(self.both, 1, wires)

    def any(self, wires):
        return self.reduce(self.either, 0, wires)

    def parity(self, wires):
        return self.reduce(self.xor, 0, wires)

    def mux(self, flag, a, b):
        if flag == 1 or a == b:
            return a
        if flag == 0:
            return b
        return self.either(self.both(flag, a), self.both(self.neg(flag), b))

    def select(self, flag, x, y):
        return tuple(self.mux(flag, a, b) for a, b in zip_longest(x, y, fillvalue=0))

    def eq(self, x, y):
        return self.neg(self.any(self.xor(a, b) for a, b in zip_longest(x, y, fillvalue=0)))

    def lt(self, x, y):
        flag = 0
        for a, b in zip_longest(x, y, fillvalue=0):
            flag = self.mux(self.xor(a, b), b, flag)
        return flag

    def minimum(self, x, y):
        return trim(self.select(self.lt(x, y), x, y))

    def add(self, x, y):
        carry, out = 0, []
        for a, b in zip_longest(x, y, fillvalue=0):
            different = self.xor(a, b)
            out.append(self.xor(different, carry))
            carry = self.either(self.both(a, b), self.both(different, carry))
        return trim(out + [carry])

    def subtract(self, x, y):
        """Natural subtraction with zero on underflow."""
        borrow, out = 0, []
        for a, b in zip_longest(x, y, fillvalue=0):
            different = self.xor(a, b)
            out.append(self.xor(different, borrow))
            borrow = self.mux(different, b, borrow)
        return trim(self.select(borrow, (0,), out))

    def mul(self, x, y):
        x, y = trim(x), trim(y)
        if len(y) > len(x):
            x, y = y, x
        out = (0,)
        for i, wire in enumerate(y):
            if wire != 0:
                term = (0,) * i + tuple(self.both(wire, u) for u in x)
                # Each partial product fits the combined input width.
                out = self.add(out, term)[:len(x) + len(y)]
        return trim(out)

    def quotient(self, x, y):
        """Restoring division. The market divisors are strictly positive."""
        remainder, out = (0,), []
        for digit in reversed(x):
            trial = (digit,) + remainder
            take = self.neg(self.lt(trial, y))
            out.append(take)
            remainder = trim(self.select(take, self.subtract(trial, y), trial)[:len(y)])
        return trim(tuple(reversed(out)))

    def sum(self, values):
        return self.reduce(self.add, (0,), values)

    def product(self, values):
        return self.reduce(self.mul, (1,), values)

    def simulate(self, inputs, outputs):
        """One pass through the gates, with one bit per test case."""
        require(all(0 <= x < 1 << self.size for x in inputs), "input does not fit")
        count = self.size + 2 + len(self.op)
        require(all(0 <= w < count for word in outputs for w in word), "invalid output wire")
        mask = (1 << len(inputs)) - 1
        wires = [0, mask]
        for index in range(self.size):
            wires.append(sum(((x >> index) & 1) << j for j, x in enumerate(inputs)))
        for op, a, b in zip(self.op, self.left, self.right):
            if op == self.NOT:
                wires.append(mask ^ wires[a])
            elif op == self.AND:
                wires.append(wires[a] & wires[b])
            elif op == self.OR:
                wires.append(wires[a] | wires[b])
            else:
                raise ValueError("unknown operation")
        return [
            tuple(sum(((wires[w] >> j) & 1) << i for i, w in enumerate(word))
                  for word in outputs)
            for j in range(len(inputs))
        ]


def encode(n, grid, base, steps):
    """The low nb bits are bases, followed by the padded n by n matrix."""
    d = len(base)
    b = grid.bit_length()
    require(d <= n and sorted(steps) == list(range(d)), "bad permutation")
    require(all(0 <= x < grid for x in base), "base out of range")
    return (sum(x << (j * b) for j, x in enumerate(base))
            + sum(1 << (n * b + n * i + j) for i, j in enumerate(steps)))


def inversion_bits(c, rows):
    """A one-hot digit in row i is greater than the digit in row j."""
    below = []
    for row in rows:
        prefix = 0
        flags = []
        for wire in row:
            flags.append(prefix)
            prefix = c.either(prefix, wire)
        below.append(flags)
    return {(i, j): c.any(c.both(a, b) for a, b in zip(rows[i], below[j]))
            for i, j in combinations(range(len(rows)), 2)}


class Grid:
    """Construct both neighbors. A color function emits n+1 one-hot wires."""

    def __init__(self, n, grid, color):
        require(n > 0 and grid > 0, "empty grid")
        self.n = n
        self.b = b = grid.bit_length()
        c = self.circuit = Circuit(n * b + n * n)
        w = c.inputs
        base = [w[j * b:(j + 1) * b] for j in range(n)]
        rows = [w[n * b + i * n:n * b + (i + 1) * n] for i in range(n)]
        checks = []

        def occupied(row):
            seen = 0
            for wire in row:
                checks.append(c.neg(c.both(seen, wire)))
                seen = c.either(seen, wire)
            return seen

        # The nonempty rows and columns must be the same initial interval.
        on = [occupied(row) for row in rows]
        cols = [occupied(col) for col in zip(*rows)]
        for j in range(n):
            checks.append(c.neg(c.xor(on[j], cols[j])))
            if j:
                checks.append(c.either(on[j - 1], c.neg(on[j])))
            checks.append(c.lt(base[j], bits(grid)))
            checks.append(c.either(on[j], c.neg(c.any(base[j]))))
        valid = self.valid = c.all(checks)

        # Evaluate colors only on grid points, even for a rejected input.
        base = [c.select(valid, x, (0,)) for x in base]
        rows = [c.select(valid, row, (0,)) for row in rows]
        on = [c.both(valid, t) for t in on]
        plus = [pad(c.add(x, (1,)), b) for x in base]
        minus = [pad(c.subtract(x, (1,)), b) for x in base]
        moved = [0] * n
        self.vertices = []
        for i in range(n + 1):
            vertex = [c.select(on[j], c.select(moved[j], plus[j], base[j]), bits(grid, b))
                      for j in range(n)]
            self.vertices.append(vertex)
            if i < n:
                moved = [c.either(a, t) for a, t in zip(moved, rows[i])]
        labels = self.labels = [color(c, v) for v in self.vertices]
        require(all(len(row) == n + 1 for row in labels), "wrong color width")
        steps = inversion_bits(c, rows)
        colors = inversion_bits(c, labels)

        def pack(fields, order):
            return (tuple(chain.from_iterable(fields)) + (0,) * (b * (n - len(fields)))
                    + tuple(chain.from_iterable(order)) + (0,) * (n * (n - len(order))))

        # Default to two self loops. There is at most one port of each sign.
        pred = succ = w

        def choose(port, negative, destination):
            nonlocal pred, succ
            require(len(destination) == c.size, "wrong word width")
            pred = c.select(c.both(port, c.neg(negative)), destination, pred)
            succ = c.select(c.both(port, negative), destination, succ)

        for d in range(n + 1):
            active = c.all([valid, on[d - 1] if d else 1, c.neg(on[d]) if d < n else 1])
            parity = c.parity(t for (_, j), t in steps.items() if j < d)
            if d < n:
                full = c.all(c.any(labels[i][j] for i in range(d + 1)) for j in range(d + 1))
                sign = c.parity(t for (_, j), t in colors.items() if j <= d)
                negative = c.parity(((d + 1) % 2, parity, sign))
                upward = pack(base[:d] + [bits(grid - 1, b)], [bits(1 << d, n)] + rows[:d])
                choose(c.both(active, full), negative, upward)
            if d == 0:
                continue

            for h in range(d + 1):
                # Delete h. Retained colors must be a permutation of 0,...,d-1.
                port = c.all(c.any(labels[i][j] for i in range(d + 1) if i != h)
                             for j in range(d))
                sign = c.parity(t for (i, j), t in colors.items() if j <= d and h not in (i, j))
                negative = c.parity((h % 2, parity, sign))
                if h == 0:
                    room = c.any(c.both(rows[0][j], c.lt(base[j], bits(grid - 1)))
                                 for j in range(d))
                    raised = [c.select(rows[0][j], plus[j], base[j]) for j in range(d)]
                    ahead = pack(raised, rows[1:d] + rows[:1])
                    # A blocked first step on a port must be on axis d-1.
                    down = pack(base[:d - 1], rows[1:d])
                    destination = c.select(room, ahead, down)
                elif h == d:
                    lower = [c.select(rows[d - 1][j], minus[j], base[j]) for j in range(d)]
                    destination = pack(lower, rows[d - 1:d] + rows[:d - 1])
                else:
                    order = rows[:d]
                    order[h - 1], order[h] = order[h], order[h - 1]
                    destination = pack(base[:d], order)
                choose(c.both(active, port), negative, destination)

        self.neighbors = (pred, succ)

    def solution_vertex(self):
        """On an answer, return the unique vertex with color n."""
        c = self.circuit
        return [tuple(c.any(c.both(self.labels[i][self.n], v[j][digit])
                            for i, v in enumerate(self.vertices)) for digit in range(self.b))
                for j in range(self.n)]


class Market:
    """A common table with slopes indexed by buyer, project and segment.

    The inputs are exact numbers. Coordinates are ordered as fills, then
    multipliers, then personalized prices, with the last index varying first.
    Only table constants and mesh parameters are computed before the gates.
    """

    def __init__(self, budgets, lengths, slopes, epsilon):
        self.budgets = tuple(map(F, budgets))
        self.lengths = tuple(tuple(map(F, row)) for row in lengths)
        self.slopes = tuple(tuple(tuple(map(F, row)) for row in buyer) for buyer in slopes)
        eps = F(epsilon)
        require(self.budgets and min(self.budgets) > 0 and eps > 0, "budgets or error")
        require(self.lengths and self.lengths[0], "empty lengths")
        n, m, k = len(self.budgets), len(self.lengths), len(self.lengths[0])
        self.I, self.J, self.K = range(n), range(m), range(k)
        self.dimension = n * (m * k + 1 + m)
        self.total = total = sum(self.budgets)
        for row in self.lengths:
            require(len(row) == k and min(row) >= 0 and sum(row) == total, "invalid lengths")
        require(len(self.slopes) == n and all(len(t) == m for t in self.slopes), "table shape")
        for row in chain.from_iterable(self.slopes):
            require(len(row) == k and min(row) >= 0, "invalid slopes")
            require(all(x >= y for x, y in zip(row, row[1:])), "increasing slopes")

        low = min(self.budgets)
        peak = max(max(row) for row in chain.from_iterable(self.slopes))
        value = m * total * peak
        self.cap = cap = 2 * (value + 1) / low
        self.height = max(F(1), total, cap)
        loss = m + 2 / cap
        tolerance = min(F(1), eps / (2 + loss * value / low))
        self.beta = low / (low + loss * tolerance)
        rho = tolerance / (m * k * (total + peak + cap) + cap + (m + 1 + n) * total)
        lip = max(2 + cap, 1 + m * (total + k), 3 + 4 * k / total)
        self.grid = ceil((1 + (1 + n) * lip) * 4 * n * self.height / rho)
        self.mesh = ceil(2 * n * (1 + lip) / rho)

        # Count each distinct rational entry once, as in LineScale.
        entries = {self.height / self.grid, total, cap, *self.budgets}
        entries.update(chain.from_iterable(self.lengths))
        for buyer in self.slopes:
            entries.update(chain.from_iterable(buyer))
        self.scale = prod(t.denominator for t in entries)

    def ticks(self, value):
        scaled = value * self.scale
        require(scaled == int(scaled), "uncleared constant")
        return bits(int(scaled))

    def project(self, c, vertex):
        """Integer fills and multipliers, and one price divisor per column."""
        I, J, K = self.I, self.J, self.K
        require(len(vertex) == self.dimension, "wrong grid dimension")
        unit = self.ticks(self.height / self.grid)
        words = iter(c.mul(u, unit) for u in vertex)
        fills = [[[next(words) for _ in K] for _ in J] for _ in I]
        multipliers = [next(words) for _ in I]
        prices = [[next(words) for _ in J] for _ in I]
        y = [[[c.minimum(fills[i][j][h], self.ticks(self.lengths[j][h]))
               for h in K] for j in J] for i in I]
        lam = [c.minimum(t, self.ticks(self.cap)) for t in multipliers]

        weight = [c.sum(row[j] for row in prices) for j in J]
        den = bits(self.scale)
        light = [c.neg(c.lt(den, a)) for a in weight]
        divisors = [c.select(light[j], bits(len(I) * self.scale), weight[j]) for j in J]
        shares = []
        for row in prices:
            shares.append([
                c.select(light[j], c.add(c.mul(bits(len(I)), row[j]),
                                         c.subtract(den, weight[j])), row[j])
                for j in J
            ])
        return fills, multipliers, prices, y, lam, shares, divisors

    def flags(self, c, vertex):
        """Compute every strict descent bit using natural numbers."""
        I, J, K = self.I, self.J, self.K
        fills, multipliers, prices, y, lam, share, div = self.project(c, vertex)
        level = [[c.sum(parts) for parts in buyer] for buyer in y]

        def clipped(z, limit, decrease):
            return c.either(c.lt(limit, z), c.both(c.any(z), decrease))

        out = []
        for i, j, h in product(I, J, K):
            less = c.lt(c.mul(self.ticks(self.slopes[i][j][h]), div[j]),
                        c.mul(lam[i], share[i][j]))
            out.append(clipped(fills[i][j][h], self.ticks(self.lengths[j][h]), less))

        # Cross-multiply with the whole product, without dividing any wire.
        full = c.product(div)
        other = [c.product(div[t] for t in J if t != j) for j in J]
        for i in I:
            spending = c.sum(c.product([share[i][j], level[i][j], other[j]]) for j in J)
            less = c.lt(spending, c.mul(self.ticks(self.budgets[i]), full))
            out.append(clipped(multipliers[i], self.ticks(self.cap), less))

        den = bits(self.scale)
        factor = self.ticks(len(I) * self.total)

        def flow(a, b, j):
            return c.mul(share[b][j], c.subtract(level[a][j], level[b][j]))

        for i, j in product(I, J):
            incoming = c.sum(flow(i, a, j) for a in I if a != i)
            outgoing = c.sum(flow(a, i, j) for a in I if a != i)
            left = c.mul(den, c.add(c.mul(share[i][j], factor), incoming))
            right = c.add(c.product([prices[i][j], div[j], factor]), c.mul(den, outgoing))
            out.append(c.lt(left, right))
        return out

    def color(self, c, vertex):
        # Scan strict descent and upper-face equality together.
        result, available = [], 1
        for x, falls in zip(vertex, self.flags(c, vertex)):
            hit = c.either(falls, c.eq(x, bits(self.grid)))
            result.append(c.both(available, hit))
            available = c.both(available, c.neg(hit))
        return result + [available]

    def report(self, c, vertex, remainder=0):
        """Allocation ticks by project, then price ticks in buyer-major order.

        Multiply allocation ticks by beta / mesh and price ticks by 1 / mesh.
        """
        require(remainder in self.I, "invalid remainder buyer")
        _, _, _, y, _, share, div = self.project(c, vertex)
        mesh = bits(self.mesh)

        def down(x, d):
            return c.quotient(c.mul(mesh, x), d)

        allocations = []
        for j in self.J:
            maximum = (0,)
            for i in self.I:
                total = c.sum(down(part, bits(self.scale)) for part in y[i][j])
                maximum = c.select(c.lt(maximum, total), total, maximum)
            allocations.append(maximum)
        prices = [[down(share[i][j], div[j]) for j in self.J] for i in self.I]
        for j in self.J:
            rest = c.subtract(mesh, c.sum(row[j] for row in prices))
            prices[remainder][j] = c.add(prices[remainder][j], rest)
        return allocations + list(chain.from_iterable(prices))


def sign(values):
    """Permutation sign by cycle decomposition, independent of inversion gates."""
    left = set(range(len(values)))
    require(set(values) == left, "not a permutation")
    value = 1
    while left:
        first = left.pop()
        j = values[first]
        while j != first:
            left.remove(j)
            value = -value
            j = values[j]
    return value


def by_facets(n, grid, colors):
    """Pair actual vertex tuples, without applying any local neighbor rule."""
    sides = defaultdict(list)
    neighbors = {}
    solutions = {}
    for d in range(n + 1):
        for base in product(range(grid), repeat=d):
            for steps in permutations(range(d)):
                code = encode(n, grid, base, steps)
                require(code not in neighbors, "duplicate encoding")
                neighbors[code] = [code, code]
                path = [base + (grid,) * (n - d)]
                for j in steps:
                    path.append(tuple(x + (u == j) for u, x in enumerate(path[-1])))
                labels = [colors[v] for v in path]
                orient = (-1) ** d * sign(steps)
                if sorted(labels) == list(range(d + 1)):
                    if d == n:
                        solutions[code] = path[labels.index(n)]
                    else:
                        sides[tuple(path)].append((code, -orient * sign(labels)))
                if d:
                    for h in range(d + 1):
                        replaced = labels[:]
                        replaced[h] = d
                        if sorted(replaced) == list(range(d + 1)):
                            face = tuple(path[:h] + path[h + 1:])
                            sides[face].append((code, orient * sign(replaced)))
    for entries in sides.values():
        require(len(entries) == 2, "facet does not have two sides")
        (x, s), (y, t) = entries
        require(s == -t and x != y, "inconsistent orientation")
        for here, there, direction in ((x, y, s), (y, x, t)):
            index = int(direction < 0)
            require(neighbors[here][index] == here, "two ports of the same sign")
            neighbors[here][index] = there
    return neighbors, solutions


def tiny_grids():
    """All admissible colorings of the 3 by 3 vertices, all input words."""
    n, grid = 2, 2
    choices = {}
    for v in product(range(grid + 1), repeat=n):
        choices[v] = [r for r in range(n + 1)
                      if all((x != 0 or r != i) and (x != grid or r <= i)
                             for i, x in enumerate(v))]

    def color(c, vertex):
        result = [0] * (n + 1)
        for position, label in table.items():
            hit = c.all(c.eq(x, bits(y)) for x, y in zip(vertex, position))
            result[label] = c.either(result[label], hit)
        return result

    count = bad = first = second = 0
    for digits in product(*choices.values()):
        table = dict(zip(choices, digits))
        expected, solutions = by_facets(n, grid, table)
        instance = Grid(n, grid, color)
        c = instance.circuit
        inputs = range(1 << c.size)
        outputs = [*instance.neighbors, (instance.valid,), *instance.solution_vertex()]
        result = c.simulate(inputs, outputs)
        p0, s0 = result[0][:2]
        require(p0 == 0 != s0 and result[s0][0] == 0, "incorrect origin")
        for x, (p, s, valid, *point) in enumerate(result):
            count += 1
            require(bool(valid) == (x in expected), "wrong code range")
            bad += not valid
            require([p, s] == expected.get(x, [x, x]), "wrong neighbor")
            left = result[s][0] != x
            right = x != 0 and result[p][1] != x
            require((left or right) == (x in solutions), "wrong endpoint")
            if left or right:
                require(tuple(point) == solutions[x], "wrong solution vertex")
                first += left
                second += right
    require((count, bad, first, second) == (6144, 5880, 26, 2), "control coverage")
    print(f"Checked {count} small-grid inputs, including {bad} malformed codes. "
          f"Found {first} endpoints with P(S(x)) != x and {second} with S(P(x)) != x off zero.")


def market_example():
    """The one-buyer market of check_grid.py, with error 1/100."""
    m = Market([4], [[4]], [[[1]]], F(1, 100))
    g = m.grid
    require((g, m.mesh, m.beta) == (1738880, 117040, F(7600, 7609)), "mesh parameters")
    instance = Grid(m.dimension, g, m.color)
    c = instance.circuit
    require(c.size == 72, "word length")
    point = instance.solution_vertex()
    report = m.report(c, point)
    outputs = [*instance.neighbors, (instance.valid,), *instance.labels, *point, *report]

    # Exact words allow a direct comparison with the two local functions.
    start = 9223372036856514687
    solution = encode(3, g, (g - 1, 0, g // 4), (2, 1, 0))
    require(solution == 776675169875110037631, "bit order")
    previous = 2455328884980725745791
    cases = {
        0: (0, start, 1),
        1: (1, 1, 0),
        start: (0, start - 1, 1),
        solution: (previous, solution, 1),
        previous: (905802382789123410047, solution, 1),
    }
    result = dict(zip(cases, c.simulate(list(cases), outputs)))
    for w, expected in cases.items():
        require(result[w][:3] == expected, "unexpected local move")
    row = result[solution]
    require(row[3:7] == (8, 4, 2, 1), "expected colors 3, 2, 1, 0")
    require(row[7:10] == (g - 1, 0, g // 4), "incorrect vertex")
    amount = m.beta * F(row[10], m.mesh)
    price = F(row[11], m.mesh)
    require(amount == F(2340795, 585893) and price == 1, "rounded report")
    require(4 - F(1, 100) <= amount <= 4, "demand or budget")
    print(f"The market circuit has {c.size} input bits, {len(c.op)} gates with readout, "
          f"funding {amount}, price {price}")


def column_controls():
    """Compare the integer gates with direct rational updates on two projects."""
    m = Market([1, 1], [[1, 1], [2, 0]],
               [[[2, 1], [1, 0]], [[2, 0], [2, 0]]], 100)
    b = m.grid.bit_length()
    c = Circuit(b * m.dimension)
    vertex = [c.inputs[i * b:(i + 1) * b] for i in range(m.dimension)]
    outputs = [tuple(m.flags(c, vertex)), *m.report(c, vertex, remainder=1)]
    inputs, expected = [], []
    remainder_seen = False
    columns = [(0, 0), (1, 1), (1, 3), (4, 1), (4, 3)]
    for first, second, shift in product(columns, columns, range(3)):
        # Raw prices in quarters. Column totals include 0, 1/2, 1, 5/4 and 7/4.
        columns_raw = [[F(x, 4) for x in col] for col in (first, second)]
        prices = []
        for col in columns_raw:
            s = sum(col)
            prices.append([v / max(1, s) + max(F(0), 1 - s) / 2 for v in col])
        raw = [F(x, 4) for x in (0, 1, 6, 1, 4, 3, 2, 0)]
        raw[1] = F(1, 61)  # On the input grid but off the rounding mesh.
        raw = raw[shift:] + raw[:shift]
        lam = [F(0), F(2)]
        pay = [columns_raw[j][i] for i, j in product(m.I, m.J)]
        point = raw + lam + pay
        coordinates = [x * m.grid / m.height for x in point]
        require(all(z.denominator == 1 and 0 <= z <= m.grid for z in coordinates), "off grid")
        inputs.append(sum(int(z) << (i * b) for i, z in enumerate(coordinates)))

        updated = []
        levels = [[F(0) for _ in m.J] for _ in m.I]
        ticks = [[0 for _ in m.J] for _ in m.I]
        for i, j, h in product(m.I, m.J, m.K):
            length = m.lengths[j][h]
            filled = min(raw[len(updated)], length)
            levels[i][j] += filled
            ticks[i][j] += int(filled * m.mesh)
            step = m.slopes[i][j][h] - lam[i] * prices[j][i]
            updated.append(max(0, min(length, filled + step)))
        for i in m.I:
            cost = sum(prices[j][i] * levels[i][j] for j in m.J)
            updated.append(max(0, min(m.cap, lam[i] + cost - m.budgets[i])))
        for i, j in product(m.I, m.J):
            delta = levels[i][j] - levels[1 - i][j]
            transfer = prices[j][1 - i] * max(0, delta) - prices[j][i] * max(0, -delta)
            updated.append(prices[j][i] + transfer / (2 * m.total))

        flags = sum((t < x) << i for i, (t, x) in enumerate(zip(updated, point)))
        funds = [max(row[j] for row in ticks) for j in m.J]
        remainder_seen |= any(sum(int(p * m.mesh) for p in col) < m.mesh for col in prices)
        buyer = [int(col[0] * m.mesh) for col in prices]
        expected.append((flags, *funds, *buyer, *(m.mesh - x for x in buyer)))
    require(remainder_seen and m.mesh % 61, "missing rounding controls")
    require(c.simulate(inputs, outputs) == expected, "column or segment arithmetic")
    print(f"Checked all strict comparisons and rounded fields on {len(inputs)} two-project points.")


if __name__ == "__main__":
    tiny_grids()
    market_example()
    column_controls()
