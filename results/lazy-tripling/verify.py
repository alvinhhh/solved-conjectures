#!/usr/bin/env python3
"""Finite checks for three small Steiner quasigroups built by twisted tripling.

Setting
-------
H is the vector space F3^3 with the product x*y = -x-y.  For a quasigroup X
and a constant c in F3, T_c(X) is the set X x F3 with the product

    (x, a) * (y, b) = (x*y, -a - b + (c if x != y else 0)).

S = T_1(H) has 81 points.  T_0(S) and T_1(S) have 243 points.

A set of points is closed when it contains x*y for all x, y in it, the case
x = y included.  The rank of a closed set is the least number of points whose
closure is that set.

What is checked
---------------
1. H, S, T_0(S) and T_1(S) satisfy x*x = x, x*y = y*x and x*(x*y) = y.
2. S has rank 4.  It has exactly 39 maximal proper closed subsets, and each
   of them has rank 3.  This comes from a complete list of the closed subsets
   of S.
3. S and its maximal proper closed subsets are not affine: the medial law
   (w*x)*(y*z) = (w*y)*(x*z) fails in each, and each needs fewer generators
   than the affine quasigroup of the same order.  T_0(S) and T_1(S) are not
   medial either: a failure in S is lifted to them and evaluated directly.
4. T_1(S) has rank 4 and T_0(S) has rank 5.  No list of subsets is made at
   order 243.  The upper bounds come from explicit generators.  The lower
   bounds come from maps onto smaller quasigroups whose rank is known from
   step 2, using the remark that a generating set is sent to a generating
   set by any product-preserving map onto another quasigroup:
       T_1(S) -> S        forget the last coordinate,
       T_0(S) -> F3^4     forget the middle coordinate.
5. Controls: the same routines give the known answers for F3^3 and F3^4.

Scope
-----
These are finite computations about the specific tables above.  They do not
prove any statement about other orders, and they are not a proof of a general
theorem.

Run with Python 3.10 or later:  python3 verify.py
The exit status is 0 when every check passes and 1 otherwise.
"""

import sys

# The statements under test.
S_ORDER = 81
S_RANK = 4
S_MAXIMAL_COUNT = 39
S_MAXIMAL_RANK = 3
T0_ORDER = 243
T0_RANK = 5
T1_ORDER = 243
T1_RANK = 4

# Known facts about affine spaces over F3, used as controls.
AFFINE3_RANK = 4
AFFINE4_RANK = 5
AFFINE4_FLATS = {1: 81, 3: 1080, 9: 1170, 27: 120, 81: 1}


# ---------------------------------------------------------------------------
# Tables
# ---------------------------------------------------------------------------
# A quasigroup on the points 0 .. n-1 is stored as a list of rows:
# table[x][y] is the point x*y.

def affine(dim):
    """Table of F3^dim with x*y = -x-y.  Vectors are base-3 integers."""
    size = 3 ** dim

    def product(x, y):
        z, place = 0, 1
        for _ in range(dim):
            z += (-(x + y)) % 3 * place
            x, y, place = x // 3, y // 3, place * 3
        return z

    return [[product(x, y) for y in range(size)] for x in range(size)]


def tripling(base, c):
    """Table of T_c(X) for the table of X.  The point (x, a) is 3*x + a."""
    size = len(base)
    table = []
    for x in range(size):
        for a in range(3):
            row = []
            for y in range(size):
                first = 3 * base[x][y]
                twist = c if x != y else 0
                for b in range(3):
                    row.append(first + (twist - a - b) % 3)
            table.append(row)
    return table


# ---------------------------------------------------------------------------
# Identities
# ---------------------------------------------------------------------------

def law_failure(table):
    """Describe the first failure of the three laws, or return None."""
    size = len(table)
    for x, row in enumerate(table):
        if len(row) != size:
            return f"row {x} has {len(row)} entries, not {size}"
        for z in row:
            if not (type(z) is int and 0 <= z < size):
                return f"row {x} contains {z!r}, which is not a point"
    for x, row in enumerate(table):
        if row[x] != x:
            return f"{x}*{x} = {row[x]}, not {x}"
        for y, z in enumerate(row):
            if table[y][x] != z:
                return f"{x}*{y} = {z} but {y}*{x} = {table[y][x]}"
            if row[z] != y:
                return f"{x}*({x}*{y}) = {row[z]}, not {y}"
    return None


def medial_failure(table, points=None):
    """First (w, x, y, z) with (w*x)*(y*z) != (w*y)*(x*z), or None."""
    if points is None:
        points = range(len(table))
    for w in points:
        row_w = table[w]
        for x in points:
            row_wx = table[row_w[x]]
            row_x = table[x]
            for y in points:
                row_wy = table[row_w[y]]
                row_y = table[y]
                for z in points:
                    if row_wx[row_y[z]] != row_wy[row_x[z]]:
                        return (w, x, y, z)
    return None


def map_failure(source, target, image):
    """Check that image[] preserves products and hits every target point.

    Returns a description of the first problem, or None.
    """
    for p, row in enumerate(source):
        target_row = target[image[p]]
        for q, r in enumerate(row):
            if target_row[image[q]] != image[r]:
                return (f"{p}*{q} = {r} is sent to {image[r]}, but the "
                        f"images {image[p]} and {image[q]} multiply to "
                        f"{target_row[image[q]]}")
    missed = sorted(set(range(len(target))) - set(image))
    if missed:
        return f"{len(missed)} target points are not hit, first {missed[0]}"
    return None


# ---------------------------------------------------------------------------
# Closed sets
# ---------------------------------------------------------------------------
# A set is held twice: as a list of its points and as a bit mask, where bit x
# is set when x belongs to the set.  The routines below use x*y = y*x, which
# is checked before they are called.

def extend(table, members, mask, x):
    """Closure of a closed set together with one more point x."""
    members = members + [x]
    inside = set(members)
    mask |= 1 << x
    i = len(members) - 1
    while i < len(members):
        row = table[members[i]]
        for y in members[:i + 1]:
            z = row[y]
            if z not in inside:
                inside.add(z)
                members.append(z)
                mask |= 1 << z
        i += 1
    return members, mask


def closure(table, generators):
    """Closure of a list of points."""
    members, mask = [], 0
    for x in generators:
        if not mask >> x & 1:
            members, mask = extend(table, members, mask, x)
    return members, mask


def orbit(table, members, x):
    """Bit mask of the points reached from x by repeatedly multiplying by
    points of the given set."""
    reached = [x]
    inside = {x}
    mask = 1 << x
    for p in reached:
        row = table[p]
        for y in members:
            q = row[y]
            if q not in inside:
                inside.add(q)
                reached.append(q)
                mask |= 1 << q
    return mask


def closed_sets(table):
    """Every nonempty closed subset, with a shortest list of generators.

    Returns a dictionary from bit mask to a tuple of generators.  The length
    of that tuple is the rank of the set.

    The search goes rank by rank.  Every closed set of rank k+1 is the
    closure of a closed set C of rank k and a point x outside C, so extending
    each set of rank k by each outside point finds all of rank k+1.

    One shortcut is used.  If y is in C then x and x*y give the same
    extension of C, because x*y lies in the extension by x and x = (x*y)*y
    lies in the extension by x*y.  Repeating this, every point of the orbit
    of x gives the same extension, so the orbit is skipped once x is tried.
    """
    size = len(table)
    everything = (1 << size) - 1
    found = {}
    level = []
    for x in range(size):
        members, mask = extend(table, [], 0, x)
        if mask not in found:
            found[mask] = (x,)
            level.append((members, mask))
    while level:
        next_level = []
        for members, mask in level:
            generators = found[mask]
            todo = everything & ~mask
            while todo:
                x = (todo & -todo).bit_length() - 1
                bigger, bigger_mask = extend(table, members, mask, x)
                if bigger_mask not in found:
                    found[bigger_mask] = generators + (x,)
                    next_level.append((bigger, bigger_mask))
                todo &= ~orbit(table, members, x)
        level = next_level
    return found


def maximal_proper(found, size):
    """Masks of the closed sets that are maximal among the proper ones.

    Sets are visited from large to small.  A proper closed set that is not
    maximal lies inside a larger maximal one, which was visited earlier.
    """
    everything = (1 << size) - 1
    proper = sorted((m for m in found if m != everything),
                    key=lambda m: (-m.bit_count(), m))
    top = []
    for m in proper:
        if not any(m & t == m for t in top):
            top.append(m)
    return top


def points_of(mask):
    """List the points of a bit mask in increasing order."""
    points = []
    while mask:
        low = mask & -mask
        points.append(low.bit_length() - 1)
        mask ^= low
    return points


def size_counts(masks):
    """Number of sets of each size, as a dictionary size -> count."""
    counts = {}
    for m in masks:
        counts[m.bit_count()] = counts.get(m.bit_count(), 0) + 1
    return dict(sorted(counts.items()))


# ---------------------------------------------------------------------------
# Reporting
# ---------------------------------------------------------------------------

class Report:
    """Prints one line per check and counts the failures."""

    def __init__(self, out):
        self.out = out
        self.checks = 0
        self.failures = 0

    def section(self, title):
        print(f"\n{title}", file=self.out)

    def check(self, label, problem):
        """Record a check.  `problem` is None on success, else a message."""
        self.checks += 1
        if problem is None:
            print(f"  ok    {label}", file=self.out)
        else:
            self.failures += 1
            print(f"  FAIL  {label}\n        {problem}", file=self.out)

    def equal(self, label, found, wanted):
        problem = None
        if found != wanted:
            problem = f"expected {wanted}, found {found}"
        self.check(label, problem)

    def note(self, text):
        print(f"        {text}", file=self.out)


def laws_and_order(report, name, table, order):
    report.equal(f"{name} has {order} points", len(table), order)
    report.check(f"{name}: x*x = x, x*y = y*x, x*(x*y) = y",
                 law_failure(table))


def medial_sides(table, w, x, y, z):
    """The two sides (w*x)*(y*z) and (w*y)*(x*z) of the medial law."""
    return table[table[w][x]][table[y][z]], table[table[w][y]][table[x][z]]


def not_medial(report, name, table):
    """Search the whole table for a failure of the medial law.

    Returns the failing (w, x, y, z), or None when the law holds.
    """
    witness = medial_failure(table)
    if witness is None:
        report.check(f"{name} is not medial",
                     "the medial law holds for every (w, x, y, z)")
    else:
        left, right = medial_sides(table, *witness)
        report.check(f"{name} is not medial", None)
        report.note(f"(w, x, y, z) = {witness}: "
                    f"(w*x)*(y*z) = {left}, (w*y)*(x*z) = {right}")
    return witness


def not_medial_at(report, name, table, witness):
    """Evaluate the medial law at one given (w, x, y, z); it must fail there.

    This costs four lookups, so it stays cheap at order 243.
    """
    label = f"{name} is not medial"
    if witness is None:
        report.check(label, "S gave no failing (w, x, y, z) to lift")
        return
    left, right = medial_sides(table, *witness)
    report.check(label, None if left != right else
                 f"both sides equal {left} at (w, x, y, z) = {witness}")
    report.note(f"(w, x, y, z) = {witness}: "
                f"(w*x)*(y*z) = {left}, (w*y)*(x*z) = {right}")


def generates(report, name, table, generators, count):
    """Check that `count` listed points generate the whole table."""
    members, _ = closure(table, generators)
    problem = None
    if len(set(generators)) != count:
        problem = f"expected {count} distinct generators, got {generators}"
    elif len(members) != len(table):
        problem = (f"{generators} generate only {len(members)} of "
                   f"{len(table)} points")
    report.check(f"{name} is generated by the {count} points "
                 f"{list(generators)}", problem)


# ---------------------------------------------------------------------------
# The checks
# ---------------------------------------------------------------------------

def run(out=sys.stdout):
    """Run every check, print the results, return the number of failures."""
    report = Report(out)

    # -- H = F3^3 ----------------------------------------------------------
    report.section("H = F3^3 with x*y = -x-y")
    h = affine(3)
    laws_and_order(report, "H", h, 27)
    witness = medial_failure(h)
    report.check("H is medial (control for the medial test)",
                 None if witness is None
                 else f"the medial law fails at (w, x, y, z) = {witness}")
    h_sets = closed_sets(h)
    report.equal("H has rank 4 (control: affine rank at order 27)",
                 len(h_sets.get((1 << 27) - 1, ())), AFFINE3_RANK)

    # -- F3^4 --------------------------------------------------------------
    report.section("F3^4 with x*y = -x-y (control and rank reference)")
    f4 = affine(4)
    laws_and_order(report, "F3^4", f4, 81)
    report.check("T_0(H) is the same table as F3^4",
                 None if tripling(h, 0) == f4 else "the two tables differ")
    f4_sets = closed_sets(f4)
    report.equal("closed subsets of F3^4 by size are the affine flats",
                 size_counts(f4_sets), AFFINE4_FLATS)
    report.equal("F3^4 has rank 5",
                 len(f4_sets.get((1 << 81) - 1, ())), AFFINE4_RANK)

    # -- S = T_1(H) --------------------------------------------------------
    report.section("S = T_1(H)")
    s = tripling(h, 1)
    laws_and_order(report, "S", s, S_ORDER)
    s_sets = closed_sets(s)
    s_all = (1 << len(s)) - 1
    s_generators = s_sets.get(s_all, ())
    report.note(f"closed subsets of S by size: {size_counts(s_sets)}")
    report.equal(f"S has rank {S_RANK}", len(s_generators), S_RANK)
    generates(report, "S", s, s_generators, S_RANK)

    top = maximal_proper(s_sets, len(s))
    report.equal(f"S has {S_MAXIMAL_COUNT} maximal proper closed subsets",
                 len(top), S_MAXIMAL_COUNT)
    report.note(f"their sizes: {size_counts(top)}")
    wrong_rank = [m for m in top if len(s_sets[m]) != S_MAXIMAL_RANK]
    problem = None
    if wrong_rank:
        m = wrong_rank[0]
        problem = (f"{len(wrong_rank)} of them have another rank, e.g. "
                   f"{points_of(m)} has rank {len(s_sets[m])}")
    report.check(f"each of them has rank {S_MAXIMAL_RANK}", problem)
    regenerated = [m for m in top if closure(s, s_sets[m])[1] != m]
    report.check("each of them is the closure of its listed generators",
                 None if not regenerated else
                 f"{len(regenerated)} are not, "
                 f"e.g. {points_of(regenerated[0])}")
    not_closed = [m for m in top
                  if any(not m >> s[x][y] & 1
                         for x in points_of(m) for y in points_of(m))]
    report.check("each of them is closed and proper (direct test)",
                 None if not not_closed and s_all not in top else
                 f"{len(not_closed)} are not closed")

    report.section("S and its maximal proper closed subsets are not affine")
    s_witness = not_medial(report, "S", s)
    lifted_witness = None
    if s_witness is not None:
        lifted_witness = tuple(3 * p for p in s_witness)
    report.check(f"S has order 3^4 but rank below {AFFINE4_RANK}",
                 None if len(s_generators) < AFFINE4_RANK else
                 f"S has rank {len(s_generators)}")
    medial_inside = [m for m in top
                     if medial_failure(s, points_of(m)) is None]
    report.check("the medial law fails inside each maximal subset",
                 None if not medial_inside else
                 f"it holds inside {len(medial_inside)} of them, e.g. "
                 f"{points_of(medial_inside[0])}")
    affine_like = [m for m in top
                   if m.bit_count() != 27 or len(s_sets[m]) >= AFFINE3_RANK]
    report.check(f"each maximal subset has order 27 but rank below "
                 f"{AFFINE3_RANK}",
                 None if not affine_like else
                 f"{len(affine_like)} do not, "
                 f"e.g. {points_of(affine_like[0])}")

    # -- T_1(S) ------------------------------------------------------------
    report.section("T_1(S)")
    t1 = tripling(s, 1)
    laws_and_order(report, "T_1(S)", t1, T1_ORDER)
    not_medial_at(report, "T_1(S)", t1, lifted_witness)
    forget_last = [p // 3 for p in range(len(t1))]
    report.check(f"forgetting the last coordinate maps T_1(S) onto S, "
                 f"so rank >= rank of S = {len(s_generators)}",
                 map_failure(t1, s, forget_last))
    report.equal(f"this lower bound equals {T1_RANK}",
                 len(s_generators), T1_RANK)
    generates(report, "T_1(S)", t1, [3 * g for g in s_generators], T1_RANK)

    # -- T_0(S) ------------------------------------------------------------
    report.section("T_0(S)")
    t0 = tripling(s, 0)
    laws_and_order(report, "T_0(S)", t0, T0_ORDER)
    not_medial_at(report, "T_0(S)", t0, lifted_witness)
    forget_middle = [3 * (p // 9) + p % 3 for p in range(len(t0))]
    f4_rank = len(f4_sets.get((1 << 81) - 1, ()))
    report.check(f"forgetting the middle coordinate maps T_0(S) onto F3^4, "
                 f"so rank >= rank of F3^4 = {f4_rank}",
                 map_failure(t0, f4, forget_middle))
    report.equal(f"this lower bound equals {T0_RANK}", f4_rank, T0_RANK)
    lifted = [3 * g for g in s_generators]
    extra = [3 * g + 1 for g in s_generators[:1]]
    generates(report, "T_0(S)", t0, lifted + extra, T0_RANK)

    # -- Controls ----------------------------------------------------------
    report.section("Controls (each must reject a wrong statement)")
    report.check("forgetting the middle coordinate of T_1(S) is not a map "
                 "onto F3^4",
                 None if map_failure(t1, f4, forget_middle) is not None
                 else "the map was accepted")
    report.check("the lifted generators of S do not generate T_0(S)",
                 None if len(closure(t0, lifted)[0]) < len(t0)
                 else "they generate everything")
    damaged = [row[:] for row in s]
    damaged[5][7], damaged[5][8] = damaged[5][8], damaged[5][7]
    report.check("a table with two swapped entries fails the laws",
                 None if law_failure(damaged) is not None
                 else "the damaged table was accepted")

    print(f"\n{report.checks - report.failures} of {report.checks} checks "
          f"passed.", file=out)
    print("These are finite checks of the tables above, not a proof of a "
          "general theorem.", file=out)
    return report.failures


if __name__ == "__main__":
    sys.exit(1 if run() else 0)
