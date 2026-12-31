#!/usr/bin/env python3
"""Exact finite projection reduction in OVERLAP.md; Python 3.10+, stdlib.

Run one short job at a time, for example::

    python3 -IB verify_projection_alt.py --classify-only
    python3 -IBO verify_projection_alt.py --dimension 5 --model 1
    python3 -IB verify_projection_alt.py --dimension 6 --model 3

Without a selection, all 19 rows are checked. The default wall limit is
1800 seconds for the whole invocation. Use --seconds to change it. An unfinished
job exits 2, never reports PASS, and supplies no evidence for omitted rows.
--stop-file PATH can be repeated.

Vectors are integers, vector addition is XOR, and character pairing is
parity of bitwise AND. All arithmetic, including inversion, is integral.
Only the finite reductions are checked, not the later prose arguments.
"""

import argparse
from collections import deque
from itertools import combinations, product
from pathlib import Path
import signal
import sys
from time import monotonic


class VerificationError(Exception):
    """A mathematical or implementation check failed."""


class Incomplete(Exception):
    """The bounded verification was interrupted."""


def ensure(condition, detail):
    # Explicit exceptions are essential: the checks must survive python -O.
    if not condition:
        raise VerificationError(str(detail))


class Guard:
    def __init__(self, seconds, stop_files):
        self.started = monotonic()
        self.seconds = seconds
        paths = set(map(Path, stop_files))
        self.stop_files = tuple(sorted(paths))

    def check(self):
        for path in self.stop_files:
            if path.exists():
                raise Incomplete(f"stop file present: {path}")
        if monotonic() - self.started >= self.seconds:
            raise Incomplete(f"wall limit of {self.seconds:g}s reached")


def character(vector):
    return -1 if vector.bit_count() % 2 else 1


def span(basis):
    points = [0]
    for vector in basis:
        points += [point ^ vector for point in points]
    return tuple(sorted(points))


def rref_spaces():
    """Every subspace of F_2^6 exactly once, by its unique RREF basis."""
    columns = range(6)
    for dimension in range(7):
        for pivots in combinations(columns, dimension):
            free = tuple(c for c in columns if c not in pivots)
            positions = [tuple(c for c in free if c > p) for p in pivots]
            for fillings in product(*(range(1 << len(q)) for q in positions)):
                basis = []
                for pivot, places, bits in zip(pivots, positions, fillings):
                    row = 1 << pivot
                    for bit, column in enumerate(places):
                        row |= ((bits >> bit) & 1) << column
                    basis.append(row)
                yield span(basis)


def block_generators():
    """Two generators of each GL(2,2), and adjacent block swaps."""
    tables = []
    for offset in (0, 2, 4):
        for action in (lambda a, b: (b, a), lambda a, b: (a ^ b, b)):
            table = []
            for vector in range(64):
                a, b = (vector >> offset) & 1, (vector >> (offset + 1)) & 1
                c, d = action(a, b)
                table.append((vector & ~(3 << offset)) | ((c + 2*d) << offset))
            tables.append(tuple(table))
    for offset in (0, 2):
        tables.append(tuple(
            (vector & ~(15 << offset))
            | (((vector >> offset) & 3) << (offset + 2))
            | (((vector >> (offset + 2)) & 3) << offset)
            for vector in range(64)
        ))
    return tuple(tables)


def quotient_planes(kernel):
    """Compute images of the coordinate pairs in F_2^6/kernel."""
    rows = {}
    for point in kernel:
        vector = point
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in rows:
                rows[pivot] = vector
                break
            vector ^= rows[pivot]
    free = tuple(c for c in range(6) if c not in rows)

    def image(vector):
        for pivot in sorted(rows, reverse=True):
            if (vector >> pivot) & 1:
                vector ^= rows[pivot]
        return sum(((vector >> c) & 1) << j for j, c in enumerate(free))

    planes = tuple((image(1 << c), image(1 << (c + 1))) for c in (0, 2, 4))
    ensure(all(len(set(span(p))) == 4 for p in planes), "collapsed plane")
    return len(free), planes


def geometry(rank, planes):
    nonzero = [frozenset(span(p)) - {0} for p in planes]
    intersections = tuple(sorted(len(a & b) for a, b in combinations(nonzero, 2)))
    return rank, len(set(nonzero)), intersections, len(set.intersection(*map(set, nonzero)))


# Names match the model indices of OVERLAP.md's table. These intrinsic
# signatures name the orbits; no input representatives are used to find them.
# Fields: span dimension, distinct planes, pair intersection sizes off zero,
# common intersection size off zero.
MODEL_NAMES = {
    (2, 1, (3, 3, 3), 3): 0,
    (3, 2, (1, 1, 3), 1): 1,
    (4, 2, (0, 0, 3), 0): 2,
    (3, 3, (1, 1, 1), 1): 3,
    (3, 3, (1, 1, 1), 0): 4,
    (4, 3, (1, 1, 1), 1): 5,
    (4, 3, (0, 1, 1), 0): 6,
    (4, 3, (0, 0, 1), 0): 7,
    (4, 3, (0, 0, 0), 0): 8,
    (5, 3, (0, 0, 1), 0): 9,
    (5, 3, (0, 0, 0), 0): 10,
    (6, 3, (0, 0, 0), 0): 11,
}


def classify(guard):
    axes = {value << offset for offset in (0, 2, 4) for value in (1, 2, 3)}
    spaces = set()
    total = 0
    for kernel in rref_spaces():
        total += 1
        if axes.isdisjoint(kernel):
            spaces.add(kernel)
        if total % 256 == 0:
            guard.check()
    ensure(total == 2825, ("RREF subspace count", total))
    ensure(len(spaces) == 928, ("admissible kernel count", len(spaces)))
    remaining = set(spaces)
    actions = block_generators()
    models = {}
    while remaining:
        representative = min(remaining)
        orbit = {representative}
        queue = deque([representative])
        rank, planes = quotient_planes(representative)
        signature = geometry(rank, planes)
        ensure(signature in MODEL_NAMES, ("unexpected geometry", signature))
        name = MODEL_NAMES[signature]
        ensure(name not in models, ("signature names two different orbits", signature))
        while queue:
            kernel = queue.popleft()
            for table in actions:
                neighbor = tuple(sorted(table[v] for v in kernel))
                ensure(neighbor in spaces, ("action leaves admissible kernels", neighbor))
                if neighbor not in orbit:
                    orbit.add(neighbor)
                    queue.append(neighbor)
            if len(orbit) % 64 == 0:
                guard.check()
        ensure(orbit <= remaining, ("orbit intersects previous component", name))
        remaining.difference_update(orbit)
        models[name] = rank, planes, len(orbit), signature
    ensure(set(models) == set(range(12)), ("missing model names", sorted(models)))
    ensure(sum(row[2] for row in models.values()) == 928, "orbit partition size")
    return models


def fiber_choices(planes, frequency):
    labels = [label for label, basis in enumerate(planes, 1)
              if all(character(frequency & v) == 1 for v in basis)]
    contributions = [sum(character(e & label) for label in labels) for e in range(4)]
    choices = []
    # Mass 20 and nonnegativity give |d| <= 5. Test every integer in that
    # interval against all four coefficients, deriving the proof's table.
    for value in range(-5, 6):
        coefficients = tuple(value + c for c in contributions)
        if 0 in coefficients and all(c in {0, -4, -2, 2, 4} for c in coefficients):
            mask = sum((c != 0) << e for e, c in enumerate(coefficients))
            choices.append((value, mask))
    ensure(bool(choices), ("empty initial fiber", frequency))
    return len(labels), tuple(choices)


def forbidden_lifted_span(masks):
    """A three-space whose projection is {0,x,y,x+y}, of rank two.

    Use abstract projected basis bits 4 and 8. For a label direction t,
    the three independent generators are t, 4+a, 8+b. Their six sums
    outside the label plane are tested directly against the three masks.
    """
    for direction in (1, 2, 3):
        for a in range(4):
            for b in range(4):
                generators = (direction, 4 + a, 8 + b)
                supported = True
                for point in span(generators):
                    projected, label = point >> 2, point & 3
                    if projected and not (masks[projected - 1] >> label) & 1:
                        supported = False
                        break
                if supported:
                    return True
    return False


class Relation:
    """One small ternary table; memoized generalized arc consistency."""
    def __init__(self, masks, forbidden_cache):
        self.allowed = []
        self.cache = {}
        for values in product(*(range(len(m)) for m in masks)):
            triple = tuple(m[v] for m, v in zip(masks, values))
            if triple not in forbidden_cache:
                forbidden_cache[triple] = forbidden_lifted_span(triple)
            if not forbidden_cache[triple]:
                self.allowed.append(tuple(1 << v for v in values))

    def revise(self, domains):
        result = self.cache.get(domains)
        if result is None:
            a, b, c = domains
            x = y = z = 0
            for p, q, r in self.allowed:
                if a & p and b & q and c & r:
                    x |= p
                    y |= q
                    z |= r
            result = x, y, z
            self.cache[domains] = result
        return result


def walsh(values):
    """Unnormalized binary transform, using integer butterfly operations."""
    result = list(values)
    width = 1
    while width < len(result):
        for start in range(0, len(result), 2 * width):
            for i in range(start, start + width):
                a, b = result[i], result[i + width]
                result[i], result[i + width] = a + b, a - b
        width *= 2
    return result


def supported_three_space(support):
    """Return explicit independent generators, or exhaust all triples."""
    points = sorted(support - {0})
    if 0 not in support:
        return None
    for i, a in enumerate(points):
        for j in range(i + 1, len(points)):
            b = points[j]
            ab = a ^ b
            if ab not in support:
                continue
            for c in points[j + 1:]:
                if c != ab and all(v in support for v in (a ^ c, b ^ c, ab ^ c)):
                    return a, b, c
    return None


# Before inversion, after inversion: these are the claimed integers in
# OVERLAP.md. Exhaustive counts are compared explicitly, even under -O.
EXPECTED = {
    6: dict(enumerate(((672, 0), (672, 0), (4464, 0), (1024, 0),
                      (448, 0), (192, 0), (1088, 0), (512, 0), (1152, 0)), 3)),
    5: dict(enumerate(((888, 16), (232, 0), (224, 12), (224, 0),
                      (3032, 0), (1936, 0), (736, 0), (576, 0),
                      (1248, 0), (1216, 0)), 1)),
}


def solve(dimension, planes, guard):
    size = 1 << dimension
    fibers = []
    choices = []
    for frequency in range(1, size):
        level, options = fiber_choices(planes, frequency)
        if level:
            fibers.append(frequency)
            choices.append(options)
        else:
            ensure(options == ((0, 0),), ("off-union fiber", frequency, options))
    positions = {f: i for i, f in enumerate(fibers)}
    constraints = []
    incident = [[] for _ in fibers]
    relations = {}
    forbidden_cache = {}
    for i, j in combinations(range(len(fibers)), 2):
        k = positions.get(fibers[i] ^ fibers[j])
        if k is None or k <= j:
            continue
        indices = (i, j, k)
        key = tuple(tuple(mask for _, mask in choices[p]) for p in indices)
        if key not in relations:
            relations[key] = Relation(key, forbidden_cache)
        index = len(constraints)
        constraints.append((indices, relations[key]))
        for p in indices:
            incident[p].append(index)
    lower = []
    upper = []
    members = []
    for options in choices:
        lo, hi, states = [0], [0], [()]
        for domain in range(1, 1 << len(options)):
            indices = tuple(j for j in range(len(options)) if domain & (1 << j))
            squares = [options[j][0] ** 2 for j in indices]
            lo.append(min(squares))
            hi.append(max(squares))
            states.append(indices)
        lower.append(lo)
        upper.append(hi)
        members.append(states)
    minimum_energy = 80 if dimension == 6 else 44
    modulus = 1 << (dimension - 2)
    allowed_inverse = {0, modulus} if dimension == 6 else {0, modulus, 2 * modulus}
    before = after = nodes = 0
    witnesses = []

    def propagate(domains, queue):
        waiting = set(queue)
        while queue:
            ci = queue.popleft()
            waiting.discard(ci)
            indices, relation = constraints[ci]
            old = tuple(domains[p] for p in indices)
            new = relation.revise(old)
            if 0 in new:
                return False
            for p, previous, current in zip(indices, old, new):
                if previous != current:
                    domains[p] = current
                    for neighbor in incident[p]:
                        if neighbor not in waiting:
                            waiting.add(neighbor)
                            queue.append(neighbor)
        return True

    def visit(domains, queue):
        nonlocal before, after, nodes
        nodes += 1
        if nodes % 128 == 1:
            guard.check()
        if not propagate(domains, queue):
            return
        least = 25 + sum(lower[p][d] for p, d in enumerate(domains))
        most = 25 + sum(upper[p][d] for p, d in enumerate(domains))
        if least > 80 or most < minimum_energy:
            return
        unresolved = [p for p, d in enumerate(domains) if d & (d - 1)]
        if unresolved:
            p = min(unresolved, key=lambda p: (domains[p].bit_count(), -len(incident[p]), fibers[p]))
            for value in members[p][domains[p]]:
                child = domains.copy()
                child[p] = 1 << value
                visit(child, deque(incident[p]))
            return
        ensure(minimum_energy <= least == most <= 80, ("leaf energy", least, most))
        before += 1
        coefficients = [0] * size
        masks = [0] * size
        coefficients[0], masks[0] = 5, 15
        for p, frequency in enumerate(fibers):
            value, mask = choices[p][domains[p].bit_length() - 1]
            coefficients[frequency], masks[frequency] = value, mask
        numerators = walsh(coefficients)
        if any(v not in allowed_inverse for v in numerators):
            return
        after += 1
        multiplicities = [v // modulus for v in numerators]
        ensure(sum(multiplicities) == 20, ("inverse mass", multiplicities))
        ensure(walsh(multiplicities) == [4 * v for v in coefficients], "inverse round trip")
        if dimension == 5:
            ensure(2 in multiplicities, ("missing double point", multiplicities))
        support = {4*y + e for y in range(size) for e in range(4) if masks[y] & (1 << e)}
        witness = supported_three_space(support)
        if witness is None:
            raise VerificationError(
                f"counterexample: n={dimension}, planes={planes}, "
                f"d={coefficients}, f={multiplicities}, support={sorted(support)}"
            )
        ensure(len(span(witness)) == 8 and set(span(witness)) <= support,
               ("invalid supported-space witness", witness))
        witnesses.append({"d": coefficients, "generators": witness})

    visit([(1 << len(c)) - 1 for c in choices], deque(range(len(constraints))))
    guard.check()
    return (before, after), nodes, witnesses


def self_test(guard):
    # Check the fast transform against its defining sum, including signs.
    sample = [3, -1, 2, 7, 0, -4, 5, 1]
    direct = [sum(v * character(x & y) for x, v in enumerate(sample)) for y in range(8)]
    ensure(walsh(sample) == direct, "transform disagrees with character sums")
    ensure(walsh(walsh(sample)) == [8 * v for v in sample], "transform square")
    ensure(supported_three_space(set(range(8))) is not None, "missed complete three-space")
    ensure(supported_three_space(set(range(7))) is None, "false three-space in seven points")
    ensure(forbidden_lifted_span((15, 15, 15)), "missed full lifted support")
    ensure(not forbidden_lifted_span((0, 15, 15)), "false lifted support")
    # Explicit failures must remain active under optimized Python.
    try:
        ensure(False, "negative-test marker")
    except VerificationError as error:
        ensure(str(error) == "negative-test marker", "wrong explicit failure")
    else:
        raise VerificationError("failure checks were disabled")
    guard.check()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dimension", type=int, choices=(5, 6))
    parser.add_argument("--model", type=int, choices=range(12))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--classify-only", action="store_true")
    mode.add_argument("--self-test", action="store_true")
    parser.add_argument("--seconds", type=float, default=1800.0)
    parser.add_argument("--stop-file", action="append", default=[])
    parser.add_argument("--witnesses", action="store_true", help="print all inversion survivors and space generators")
    args = parser.parse_args()
    if not 0 < args.seconds < float("inf"):
        parser.error("--seconds must be finite and positive")
    if (args.dimension is None) != (args.model is None):
        parser.error("select both --dimension and --model, or neither")
    if (args.classify_only or args.self_test) and args.dimension is not None:
        parser.error("a mode selection cannot be combined with a row selection")
    if args.dimension is not None and args.model not in EXPECTED[args.dimension]:
        parser.error("that model is outside the reduction for this dimension")
    guard = Guard(args.seconds, args.stop_file)
    old_handler = None
    try:
        # On platforms supporting it, also interrupt a single slow operation.
        # Other platforms retain cooperative checks at bounded search steps.
        if hasattr(signal, "setitimer"):
            def alarm_handler(signum, frame):
                raise Incomplete(f"wall limit of {args.seconds:g}s reached")
            old_handler = signal.signal(signal.SIGALRM, alarm_handler)
            signal.setitimer(signal.ITIMER_REAL, args.seconds)
        guard.check()
        if args.self_test:
            self_test(guard)
            print("PASS self-test", flush=True)
            return 0
        models = classify(guard)
        print("kernels 928; orbits 12; orbit sizes by model:",
              " ".join(f"{i}:{models[i][2]}" for i in range(12)), flush=True)
        if args.classify_only:
            guard.check()
            print("PASS kernel classification", flush=True)
            return 0
        rows = ([(args.dimension, args.model)] if args.dimension is not None else
                [(n, m) for n in (6, 5) for m in EXPECTED[n]])
        for dimension, model in rows:
            guard.check()
            rank, planes, _, signature = models[model]
            ensure(rank <= dimension, ("ambient dimension too small", dimension, model, rank))
            ensure(signature[1] == 3 if dimension == 6 else signature[1] > 1,
                   ("invalid plane repetition for reduction", dimension, model))
            counts, nodes, witnesses = solve(dimension, planes, guard)
            ensure(counts == EXPECTED[dimension][model],
                   ("count mismatch", dimension, model, counts, EXPECTED[dimension][model]))
            print(f"n={dimension} model={model}: before={counts[0]} inverse={counts[1]} "
                  f"without_three_space=0 nodes={nodes}", flush=True)
            if args.witnesses:
                for number, witness in enumerate(witnesses, 1):
                    print(f"  survivor {number}: {witness}", flush=True)
        guard.check()
        print(f"PASS {len(rows)} selected row(s); elapsed={monotonic() - guard.started:.3f}s", flush=True)
        return 0
    except VerificationError as error:
        print(f"FAIL: {error}", file=sys.stderr, flush=True)
        return 1
    except (Incomplete, KeyboardInterrupt) as error:
        print(f"INCOMPLETE: {error or 'interrupted'}; no PASS for the selected job", file=sys.stderr, flush=True)
        return 2
    finally:
        if old_handler is not None:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, old_handler)


if __name__ == "__main__":
    sys.exit(main())
