#!/usr/bin/env python3
"""Finite checker for minimal 3-homogeneous Latin trades in binary groups.

For each rank n from 2 to 10 the script rebuilds the field with 2^n elements
from scratch, writes down a partial Latin square W inside its addition table
together with a second filling B of the same cells, and checks by direct
enumeration that

  * W and B are disjoint, and every row and every column carries the same
    three symbols in W as in B (so B is a mate and W is a Latin trade);
  * every active row, column and symbol is used exactly three times;
  * at every cell the row symbols and column symbols meet in exactly the two
    entries W and B, so any mate of any subtrade must write B there;
  * the cells this forces into a subtrade, starting from any single cell,
    are all cells (so no smaller nonempty trade lies inside W);
  * W sits in the addition table (white = row + column), and B sits in it
    too after relabelling rows, columns and symbols separately;
  * W has more than 2^(n-1) rows, so it does not fit in the smaller group.

Rank 2:   cells (r, c) with c != u*r in the field of order 4, u^2 + u + 1 = 0,
          W = r + c and B = u*r + u^2*c.
Rank >=3: a is chosen with a*(1 + a) a generator, b = 1 + a, and row r != 0
          has the cells
              column   a*r      r/b      b*r/a
              W        b*r      a*r/b    r/a
              B        a*r/b    r/a      b*r

For ranks 2 and 3 the script also enumerates every candidate subset of cells
and searches for a mate by backtracking, without using the forcing argument.

Usage: python3 verify.py        (standard library only, Python 3.10+)
Exit status is 0 when every check holds and 1 otherwise.
"""

import hashlib
import itertools
import sys
from math import gcd

MIN_RANK = 2
MAX_RANK = 10
ALL_PARAMETERS_MAX_RANK = 6
EXHAUSTIVE_MAX_RANK = 3
CONTROL_RANKS = (4, 5, 6)


class Report:
    """Counts named checks and remembers the ones that failed."""

    def __init__(self):
        self.passed = 0
        self.failures = []

    def check(self, ok, label):
        if ok:
            self.passed += 1
        else:
            self.failures.append(label)
        return bool(ok)


# ---------------------------------------------------------------- field ----

def poly_mod(x, m):
    """Remainder of the binary polynomial x on division by m."""
    size = m.bit_length()
    while x.bit_length() >= size:
        x ^= m << (x.bit_length() - size)
    return x


def is_irreducible(p):
    degree = p.bit_length() - 1
    return all(poly_mod(p, d) for d in range(2, 1 << (degree // 2 + 1)))


class Field:
    """Binary polynomials modulo the first irreducible one of degree n.

    Elements are the integers 0 .. 2^n - 1 and addition is XOR, so the
    additive group is the elementary abelian 2-group of rank n.
    """

    def __init__(self, n):
        self.n = n
        self.q = 1 << n
        self.units = self.q - 1
        self.modulus = next(
            p for p in range(self.q + 1, 2 * self.q) if is_irreducible(p))
        self.generator = next(
            g for g in range(1, self.q) if self.order(g) == self.units)
        self.exp = [1]
        for _ in range(self.units - 1):
            self.exp.append(self.mul(self.exp[-1], self.generator))
        self.log = {x: k for k, x in enumerate(self.exp)}
        self.inv = {x: self.exp[-k % self.units] for k, x in enumerate(self.exp)}

    def mul(self, x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            y >>= 1
            x <<= 1
            if x & self.q:
                x ^= self.modulus
        return z

    def order(self, x):
        """Multiplicative order by repeated multiplication (0 if none)."""
        y = x
        for k in range(1, self.units + 1):
            if y == 1:
                return k
            y = self.mul(y, x)
        return 0

    def trace(self, x):
        total = 0
        for _ in range(self.n):
            total ^= x
            x = self.mul(x, x)
        return total

    def check(self, rep, tag):
        nonzero = set(range(1, self.q))
        rep.check(set(self.exp) == nonzero and len(self.exp) == self.units,
                  tag + " powers of the generator are the nonzero elements")
        rep.check(self.mul(self.exp[-1], self.generator) == 1,
                  tag + " generator has order 2^n - 1")
        rep.check(all(self.mul(x, self.inv[x]) == 1 for x in nonzero),
                  tag + " every nonzero element has the tabulated inverse")
        rep.check(all(self.inv[self.inv[x]] == x for x in nonzero),
                  tag + " inversion is an involution")


# ---------------------------------------------------- generic trade test ---

def reach_count(start, successors):
    seen = bytearray(len(successors))
    seen[start] = 1
    stack = [start]
    total = 1
    while stack:
        for j in successors[stack.pop()]:
            if not seen[j]:
                seen[j] = 1
                total += 1
                stack.append(j)
    return total


def check_trade(rep, tag, cells):
    """Check a list of (row, column, white, black) cells.

    Returns the smallest number of cells forced by a single cell, or None
    when the basic trade structure already fails.
    """
    rows, cols, white_uses, black_uses = {}, {}, {}, {}
    for i, (r, c, w, b) in enumerate(cells):
        rows.setdefault(r, []).append(i)
        cols.setdefault(c, []).append(i)
        white_uses[w] = white_uses.get(w, 0) + 1
        black_uses[b] = black_uses.get(b, 0) + 1

    def lines_match(lines):
        for members in lines.values():
            white = {cells[i][2] for i in members}
            black = {cells[i][3] for i in members}
            if len(members) != 3 or len(white) != 3 or white != black:
                return False
        return True

    ok = rep.check(len({(r, c) for r, c, _, _ in cells}) == len(cells),
                   tag + " cells are distinct")
    ok &= rep.check(all(w != b for _, _, w, b in cells),
                    tag + " mate differs from the trade in every cell")
    ok &= rep.check(lines_match(rows),
                    tag + " rows: three cells, same three symbols in W and B")
    ok &= rep.check(lines_match(cols),
                    tag + " columns: three cells, same three symbols in W and B")
    ok &= rep.check(set(white_uses.values()) == {3}
                    and set(black_uses.values()) == {3}
                    and set(white_uses) == set(black_uses),
                    tag + " every symbol three times in W and in B")
    if not ok:
        return None

    row_symbols = {r: {cells[i][2] for i in m} for r, m in rows.items()}
    col_symbols = {c: {cells[i][2] for i in m} for c, m in cols.items()}
    rep.check(all(row_symbols[r] & col_symbols[c] == {w, b}
                  for r, c, w, b in cells),
              tag + " row and column symbols meet exactly in {W, B}")

    # A subtrade holding cell i must write B(i) there, hence must also hold
    # the cell of the same row, and of the same column, whose W entry is B(i).
    row_next = [next(j for j in rows[r] if cells[j][2] == b)
                for r, _, _, b in cells]
    col_next = [next(j for j in cols[c] if cells[j][2] == b)
                for _, c, _, b in cells]
    for name, step in (("row", row_next), ("column", col_next)):
        rep.check(all(step[i] != i and step[step[step[i]]] == i
                      for i in range(len(cells))),
                  tag + " forced " + name + " changes are 3-cycles")
    successors = list(zip(row_next, col_next))
    smallest = min(reach_count(i, successors) for i in range(len(cells)))
    rep.check(smallest == len(cells),
              tag + " every single cell forces all cells")
    return smallest


def digest(cells):
    text = "".join("%d %d %d %d\n" % cell for cell in sorted(cells))
    return hashlib.sha256(text.encode("ascii")).hexdigest()[:16]


# ------------------------------------------------ exhaustive subset test ---

def find_mates(sub, limit):
    """Up to `limit` mates of the partial Latin square sub = [(r, c, w)]."""
    row_symbols, col_symbols = {}, {}
    for r, c, w in sub:
        row_symbols.setdefault(r, set()).add(w)
        col_symbols.setdefault(c, set()).add(w)
    row_used = {r: set() for r in row_symbols}
    col_used = {c: set() for c in col_symbols}
    found, current = [], []

    def extend(i):
        if i == len(sub):
            found.append(tuple(current))
            return
        r, c, w = sub[i]
        options = (row_symbols[r] & col_symbols[c]) - row_used[r] - col_used[c]
        for s in sorted(options - {w}):
            row_used[r].add(s)
            col_used[c].add(s)
            current.append(s)
            extend(i + 1)
            current.pop()
            row_used[r].discard(s)
            col_used[c].discard(s)
            if len(found) >= limit:
                return

    extend(0)
    return found


def exhaustive(white):
    """Enumerate subsets of white = [(r, c, w)] and look for subtrades.

    A row of a trade never holds exactly one cell, so each row contributes
    no cell or at least two.  Returns (subsets examined, proper nonempty
    subsets that have a mate, list of at most two mates of the whole set).
    """
    rows = {}
    for cell in white:
        rows.setdefault(cell[0], []).append(cell)
    choices = []
    for r in sorted(rows):
        options = [()]
        for size in range(2, len(rows[r]) + 1):
            options.extend(itertools.combinations(rows[r], size))
        choices.append(options)
    examined = proper = 0
    for pick in itertools.product(*choices):
        sub = [cell for part in pick for cell in part]
        if not sub or len(sub) == len(white):
            continue
        examined += 1
        if find_mates(sub, 1):
            proper += 1
    return examined, proper, find_mates(sorted(white), 2)


def check_exhaustive(rep, tag, cells):
    white = [(r, c, w) for r, c, w, _ in cells]
    examined, proper, mates = exhaustive(white)
    expected = tuple(b for _, _, _, b in sorted(cells))
    rep.check(proper == 0, tag + " exhaustive: no proper nonempty subtrade")
    rep.check(mates == [expected], tag + " exhaustive: B is the only mate")
    return "exhaustive subsets=%d subtrades=%d mates=%d" % (
        examined, proper, len(mates))


# --------------------------------------------------------------- rank 2 ----

def rank_two(rep, out):
    field = Field(2)
    field.check(rep, "rank 2")
    elements = range(field.q)
    roots = [u for u in elements if field.mul(u, u) ^ u ^ 1 == 0]
    rep.check(len(roots) == 2, "rank 2 two roots of u^2 + u + 1")
    for u in roots:
        tag = "rank 2 u=%d" % u
        uu = field.mul(u, u)
        white = {(r, c): r ^ c for r in elements for c in elements}
        black = {(r, c): field.mul(u, r) ^ field.mul(uu, c)
                 for r in elements for c in elements}
        for name, square in (("W", white), ("B", black)):
            rep.check(all(len({square[r, c] for c in elements}) == field.q
                          for r in elements)
                      and all(len({square[r, c] for r in elements}) == field.q
                              for c in elements),
                      tag + " full square " + name + " is Latin")
        omitted = [(r, field.mul(u, r)) for r in elements]
        rep.check({cell for cell in white if white[cell] == black[cell]}
                  == set(omitted), tag + " squares agree exactly where c = u*r")
        rep.check(len({c for _, c in omitted}) == field.q
                  and len({white[cell] for cell in omitted}) == field.q,
                  tag + " omitted cells form a transversal")
        cells = [(r, c, white[r, c], black[r, c])
                 for r in elements for c in elements if (r, c) not in omitted]
        rep.check(all(white[r, field.mul(u, r)] == field.mul(uu, r)
                      for r in elements)
                  and all(white[field.mul(uu, c), c] == field.mul(u, c)
                          for c in elements),
                  tag + " omitted row symbol u^2*r and column symbol u*c")
        rep.check(all(field.mul(uu, r) != field.mul(u, c)
                      for r, c, _, _ in cells),
                  tag + " omitted row and column symbols differ at used cells")
        used = {r: {c for x, c, _, _ in cells if x == r} for r in elements}
        rep.check(all(used[r] & used[s] for r in elements for s in elements),
                  tag + " every two rows share an occupied column")
        check_trade(rep, tag, cells)
        rep.check(all(w == r ^ c for r, c, w, _ in cells),
                  tag + " W embeds: white = row + column")
        rep.check(len({field.mul(u, r) for r in elements}) == field.q
                  and len({field.mul(uu, c) for c in elements}) == field.q,
                  tag + " r -> u*r and c -> u^2*c are bijections")
        rep.check(all(b == field.mul(u, r) ^ field.mul(uu, c)
                      for r, c, _, b in cells),
                  tag + " B embeds under (u*r, u^2*c, s)")
        active = {r for r, _, _, _ in cells}
        rep.check(len(active) == 4 and len(active) > 1 << 1,
                  tag + " four rows exceed the group of order 2")
        note = check_exhaustive(rep, tag, cells)
        out.append("rank 2 modulus=%d u=%d cells=%d rows=%d columns=%d "
                   "symbols=%d digest=%s %s" % (
                       field.modulus, u, len(cells), len(active),
                       len({c for _, c, _, _ in cells}),
                       len({w for _, _, w, _ in cells}), digest(cells), note))


# ------------------------------------------------------------- rank >= 3 ---

def field_trade(field, a):
    b = a ^ 1
    ia, ib = field.inv[a], field.inv[b]
    column = (a, ib, field.mul(b, ia))
    white = (b, field.mul(a, ib), ia)
    black = (field.mul(a, ib), ia, b)
    return [(r, field.mul(column[k], r), field.mul(white[k], r),
             field.mul(black[k], r))
            for r in range(1, field.q) for k in range(3)]


def is_admissible(field, a):
    b = a ^ 1
    return b != 0 and gcd(field.log[field.mul(a, b)], field.units) == 1


def check_parameter(rep, tag, field, a):
    """Stated properties of a and b = 1 + a."""
    mul, inv = field.mul, field.inv
    b = a ^ 1
    rep.check(a not in (0, 1) and b not in (0, 1), tag + " a, b not 0 or 1")
    if a in (0, 1):
        return False
    ab, ratio = mul(a, b), mul(a, inv[b])
    cube = lambda x: mul(x, mul(x, x))
    rep.check(field.order(ab) == field.units, tag + " a*b is a generator")
    rep.check(mul(a, a) ^ a ^ 1 != 0, tag + " a^2 + a + 1 nonzero")
    rep.check(mul(a, a) ^ ab ^ mul(b, b) == mul(a, a) ^ a ^ 1,
              tag + " a^2 + a*b + b^2 = a^2 + a + 1")
    rep.check(1 not in (cube(a), cube(b), cube(ratio)),
              tag + " none of a, b, a/b has cube one")
    rep.check(inv[a] != mul(a, a) and b != inv[mul(b, b)]
              and ratio != mul(inv[ratio], inv[ratio]),
              tag + " leftover row and column symbols differ")
    return True


def check_field_trade(rep, tag, field, a, cells):
    """Stated row, column and embedding rules for ranks at least 3."""
    mul, inv = field.mul, field.inv
    b = a ^ 1
    ab, ratio = mul(a, b), mul(a, inv[b])
    nonzero = set(range(1, field.q))
    table = {(r, c): (w, k) for (r, c, w, k) in cells}

    rep.check({r for r, _, _, _ in cells} == nonzero
              and {c for _, c, _, _ in cells} == nonzero
              and {w for _, _, w, _ in cells} == nonzero
              and {k for _, _, _, k in cells} == nonzero,
              tag + " rows, columns and symbols are all nonzero elements")
    rep.check(all(len({cells[3 * i + j][1] for j in range(3)}) == 3
                  for i in range(field.units)),
              tag + " three distinct columns in every row")
    column_rule = all(
        table.get((mul(inv[a], c), c)) == (mul(mul(b, inv[a]), c), mul(inv[b], c))
        and table.get((mul(b, c), c)) == (mul(a, c), mul(mul(b, inv[a]), c))
        and table.get((mul(ratio, c), c)) == (mul(inv[b], c), mul(a, c))
        for c in nonzero)
    rep.check(column_rule, tag + " column rule: rows c/a, b*c, a*c/b")
    for name, slot in (("W", 2), ("B", 3)):
        rep.check(all({cells[3 * i + j][slot] for i in range(field.units)}
                      == nonzero for j in range(3)),
                  tag + " each symbol once per position in " + name)

    leftover_row = (inv[a], b, ratio)
    leftover_col = (mul(a, a), inv[mul(b, b)], mul(inv[ratio], inv[ratio]))
    row_symbols, col_symbols = {}, {}
    for r, c, w, _ in cells:
        row_symbols.setdefault(r, set()).add(w)
        col_symbols.setdefault(c, set()).add(w)
    rep.check(all(row_symbols[r] - {w, k} == {mul(leftover_row[i % 3], r)}
                  and col_symbols[c] - {w, k} == {mul(leftover_col[i % 3], r)}
                  for i, (r, c, w, k) in enumerate(cells)),
              tag + " leftover symbols match the stated multiples of r")
    rep.check(all(cells[3 * (r - 1)][1] == cells[3 * (mul(ab, r) - 1) + 1][1]
                  for r in nonzero),
              tag + " first cell of row r meets second cell of row a*b*r")

    rep.check(all(w == r ^ c for r, c, w, _ in cells),
              tag + " W embeds: white = row + column")
    rep.check(all(inv[k] == inv[r] ^ inv[c] for r, c, _, k in cells),
              tag + " B embeds under (1/r, 1/c, 1/s)")
    rep.check(field.units > field.q // 2,
              tag + " row count exceeds the group of order 2^(n-1)")


def check_parameter_section(rep, tag, field):
    """Finite facts behind the existence of a; returns a short summary."""
    nonzero = range(1, field.q)
    traces = {x: field.trace(x) for x in range(field.q)}
    rep.check(set(traces.values()) == {0, 1}, tag + " trace takes values 0, 1")
    image = {field.mul(x, x) ^ x for x in range(field.q)}
    rep.check(image == {x for x in traces if traces[x] == 0}
              and len(image) == field.q // 2,
              tag + " image of x^2 + x is the trace kernel")
    generators = [x for x in nonzero if gcd(field.log[x], field.units) == 1]
    trace_zero = [x for x in generators if traces[x] == 0]
    admissible = [a for a in nonzero if is_admissible(field, a)]
    rep.check(len(trace_zero) > 0 and len(admissible) == 2 * len(trace_zero),
              tag + " admissible a: two for each trace-zero generator")
    return admissible, "generators=%d trace_zero=%d admissible=%d" % (
        len(generators), len(trace_zero), len(admissible))


def rank_field(rep, out, n):
    tag = "rank %d" % n
    field = Field(n)
    field.check(rep, tag)
    admissible, summary = check_parameter_section(rep, tag, field)
    if not rep.check(len(admissible) > 0, tag + " an admissible a exists"):
        return
    a = admissible[0]
    cells = field_trade(field, a)
    check_parameter(rep, tag, field, a)
    check_trade(rep, tag, cells)
    check_field_trade(rep, tag, field, a, cells)
    note = ""
    if n <= EXHAUSTIVE_MAX_RANK:
        note += " " + check_exhaustive(rep, tag, cells)
    if n <= ALL_PARAMETERS_MAX_RANK:
        good = 0
        for other in admissible:
            sub = Report()
            other_tag = tag + " a=%d" % other
            other_cells = field_trade(field, other)
            check_parameter(sub, other_tag, field, other)
            check_trade(sub, other_tag, other_cells)
            check_field_trade(sub, other_tag, field, other, other_cells)
            good += not sub.failures
            rep.passed += sub.passed
            rep.failures.extend(sub.failures)
        note += " all_admissible_ok=%d/%d" % (good, len(admissible))
    out.append("rank %d modulus=%d generator=%d a=%d %s cells=%d rows=%d "
               "bound=%d digest=%s%s" % (
                   n, field.modulus, field.generator, a, summary, len(cells),
                   field.units, field.q // 2, digest(cells), note))


# ------------------------------------------------------------- controls ----

def controls(rep, out):
    """Inputs that are not minimal trades must be rejected."""
    # Same formulas with a*b of smaller order.  Every other stated property
    # of a is kept, so the result is still a 3-homogeneous trade; it is
    # rejected exactly when the forcing closure fails to reach every cell.
    closure_label = " every single cell forces all cells"
    split_total = 0
    for n in CONTROL_RANKS:
        field = Field(n)
        weak = connected = split = 0
        first = None
        for a in range(2, field.q):
            if is_admissible(field, a):
                continue
            sub = Report()
            check_parameter(sub, "", field, a)
            if sub.failures != [" a*b is a generator"]:
                continue
            weak += 1
            sub = Report()
            smallest = check_trade(sub, "", field_trade(field, a))
            if not sub.failures:
                connected += 1
            elif sub.failures == [closure_label]:
                split += 1
                if first is None:
                    first = (a, field.order(field.mul(a, a ^ 1)), smallest)
        rep.check(connected + split == weak,
                  "control rank %d: only the closure check ever fails" % n)
        split_total += split
        out.append("control rank %d weakened_a=%d still_forced_connected=%d "
                   "rejected_by_closure=%d first_rejected(a, order(a*b), "
                   "smallest_forced_set)=%s" % (n, weak, connected, split, first))
    rep.check(split_total > 0, "control: some split trade is rejected")
    # Two disjoint 2x2 subsquares of the order-4 addition table.
    white = [(r, c, r ^ c) for r in range(4) for c in range(4) if r // 2 == c // 2]
    examined, proper, mates = exhaustive(white)
    rep.check(proper == 2 and len(mates) == 1,
              "control: exhaustive search finds both 2x2 subtrades")
    out.append("control two 2x2 squares subsets=%d subtrades=%d mates=%d" % (
        examined, proper, len(mates)))


# ----------------------------------------------------------------- main ----

def main():
    rep = Report()
    out = []
    for n in range(MIN_RANK, MAX_RANK + 1):
        if n == 2:
            rank_two(rep, out)
        else:
            rank_field(rep, out, n)
    controls(rep, out)
    for line in out:
        print(line)
    for label in rep.failures:
        print("FAIL " + label)
    print("checks passed=%d" % rep.passed)
    if rep.failures:
        print("checks failed=%d" % len(rep.failures))
    print("RESULT " + ("PASS" if not rep.failures else "FAIL"))
    return 1 if rep.failures else 0


if __name__ == "__main__":
    sys.exit(main())
