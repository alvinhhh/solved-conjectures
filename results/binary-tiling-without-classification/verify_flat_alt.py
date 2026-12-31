#!/usr/bin/env python3
"""Exact independent finite check for the reduction in FLAT.md.

Python standard library only.  All mathematical checks raise explicit errors;
none depends on assertions.  Run: python3 -IB verify_flat_alt.py

Checks the finite projected-spectrum, orbit, refinement, and matching steps.
The written reduction from a 32-point set to this finite problem is assumed.
Output is JSON; case indices are zero-based and frequency masks are integers.
Use --case 0 through --case 7 for separate bounded checks if needed.
"""

import argparse
import itertools
import json
import sys
import time
from pathlib import Path


class VerificationError(Exception):
    """An exact check failed."""


def require(condition, message):
    if not condition:
        raise VerificationError(message)


DEADLINE = None
STOP_FILE = None


def checkpoint():
    if STOP_FILE is not None:
        require(not STOP_FILE.exists(), "stop sentinel exists")
    if DEADLINE is not None:
        require(time.monotonic() < DEADLINE,
                "wall-clock budget exhausted; verification incomplete")


def parity(n):
    return n.bit_count() & 1


def walsh(values):
    """Unnormalized integer Sylvester transform, in binary mask order."""
    out = list(values)
    size = len(out)
    require(size > 0 and size & (size - 1) == 0, "bad transform length")
    step = 1
    while step < size:
        for start in range(0, size, 2 * step):
            for j in range(start, start + step):
                a, b = out[j], out[j + step]
                out[j], out[j + step] = a + b, a - b
        step *= 2
    return tuple(out)


LABELS = (0, 1, 2, 4, 8, 16)
EVEN = tuple(i for i in range(1, 32) if not parity(i))
TRIPLES = tuple(i for i in range(32) if i.bit_count() == 3)
FIXED = (3, 5, 9, 17)
CHARACTERS = tuple(tuple(1 - 2 * parity(i & z) for z in range(32))
                   for i in range(32))
C = tuple(12 - 4 * i.bit_count() for i in range(32))


def subspaces3(dimension):
    """All dimension-three subspaces, deduplicated by their nonzero sets."""
    spaces = set()
    for a in range(1, 1 << dimension):
        checkpoint()
        for b in range(a + 1, 1 << dimension):
            plane = (a, b, a ^ b)
            for c in range(b + 1, 1 << dimension):
                if c in plane:
                    continue
                spaces.add(tuple(sorted((*plane, c, a ^ c, b ^ c,
                                         a ^ b ^ c))))
    return tuple(sorted(spaces))


def projection_clauses(d, spaces):
    """A clause forbids enabling every listed weight-three frequency.

    All 1395 three-subspaces of F_2^6 are considered, including ones
    unrelated to the special triples used to explain the paper's pruning.
    A weight-three d coefficient enables both of its cut-bit lifts.
    """
    unknown = {t: 1 << j for j, t in enumerate(TRIPLES)}
    clauses = set()
    for space in spaces:
        needed = 0
        for frequency in space:
            i, cut = frequency & 31, frequency >> 5
            if i in unknown:
                needed |= unknown[i]
            elif d[i] + (-C[i] if cut else C[i]) == 0:
                break
        else:
            clauses.add(needed)
    # Only inclusion-minimal clauses matter.
    return tuple(q for q in sorted(clauses, key=int.bit_count)
                 if not any(p != q and p & q == p for p in clauses))


def projections():
    """Enumerate spectra, then invert; no original-checker functions used."""
    spaces = subspaces3(6)
    require(len(spaces) == 1395, "three-subspace enumeration is incomplete")
    free_even = tuple(i for i in EVEN if i not in FIXED)
    images = set()
    even_survivors = 0
    spectral_trials = 0
    for signs in itertools.product((-4, 4), repeat=len(free_even)):
        checkpoint()
        d = [0] * 32
        d[0] = 20
        for i in FIXED:
            d[i] = 4
        for i, value in zip(free_even, signs):
            d[i] = value
        # With odd coefficients zero, this is 16 times the antipodal total.
        totals = walsh(d)
        if any(value < 0 or value % 16 for value in totals):
            continue
        even_survivors += 1
        clauses = projection_clauses(d, spaces)
        if 0 in clauses:
            continue
        forced = {q.bit_length() - 1 for q in clauses if q.bit_count() == 1}
        free = tuple(j for j in range(10) if j not in forced)
        for trial, odd_values in enumerate(itertools.product((0, -8, 8),
                                                           repeat=len(free))):
            if trial % 256 == 0:
                checkpoint()
            enabled = 0
            for j, value in zip(free, odd_values):
                d[TRIPLES[j]] = value
                if value:
                    enabled |= 1 << j
            if any(q & enabled == q for q in clauses):
                continue
            spectral_trials += 1
            numerator = walsh(d)
            if any(value < 0 or value % 32 for value in numerator):
                continue
            n = tuple(value // 32 for value in numerator)
            require(sum(n) == 20, "projection has incorrect mass")
            require(walsh(n) == tuple(d), "projection inversion failed")
            images.add(n)
    return images, {"even_survivors": even_survivors,
                    "spectral_trials": spectral_trials}


def affine_maps():
    """List all 720 affine symmetries of the six labels directly."""
    maps = []
    for target in itertools.permutations(LABELS):
        base = target[0]
        columns = tuple(x ^ base for x in target[1:])
        mapping = []
        for z in range(32):
            value = base
            for j in range(5):
                if z & (1 << j):
                    value ^= columns[j]
            mapping.append(value)
        require(len(set(mapping)) == 32, "label permutation was not affine")
        maps.append(tuple(mapping))
    require(len(set(maps)) == 720, "affine symmetry enumeration failed")
    return tuple(maps)


def orbit_representatives(images):
    """Intersect full affine/translation orbits with the normalized list.

    Enumerate every label permutation rather than traversing generators.
    Only two of the 32 D translations normalize its four chosen signs.
    """
    maps = affine_maps()
    todo = set(images)
    representatives = []
    orbit_sizes = []
    while todo:
        checkpoint()
        seed = min(todo)
        orbit = set()
        for mapping in maps:
            moved = [0] * 32
            for z, value in enumerate(seed):
                moved[mapping[z]] = value
            signs = tuple(sum(value * CHARACTERS[i][z]
                              for z, value in enumerate(moved)) for i in FIXED)
            require(all(abs(value) == 4 for value in signs),
                    "affine symmetry lost an even-frequency magnitude")
            translations = [t for t in range(32)
                            if all(value * CHARACTERS[i][t] == 4
                                   for i, value in zip(FIXED, signs))]
            require(len(translations) == 2, "normalizing translations not two")
            for t in translations:
                candidate = tuple(moved[z ^ t] for z in range(32))
                require(candidate in images, "normalized orbit escaped enumeration")
                orbit.add(candidate)
        require(seed in orbit, "orbit omitted its seed")
        require(orbit <= todo, "distinct computed orbits overlap")
        todo.difference_update(orbit)
        representatives.append(seed)
        orbit_sizes.append(len(orbit))
    return tuple(representatives), tuple(orbit_sizes)


def independent_row(row, pivots):
    """Insert an F_2 row if independent, leaving pivots in echelon form."""
    while row:
        pivot = row.bit_length() - 1
        if pivot not in pivots:
            pivots[pivot] = row
            return True
        row ^= pivots[pivot]
    return False


def multiplicity_refinements(n, v):
    """Yield t_z = n_z - 2m_z using suffix congruence reachability.

    This is a depth-first enumeration, with no two-half join.  The state is
    (sum m mod 4, XOR of labels with odd m).  Singleton bits are fixed by
    row independence modulo the flip constraint u.v = 0.
    """
    pivots = {}
    independent_row(v, pivots)
    fixed = set()
    for z, value in enumerate(n):
        if value == 1 and independent_row(32 | z, pivots):
            fixed.add(z)
    active = tuple(z for z, value in enumerate(n) if value and z not in fixed)
    suffix = [None] * (len(active) + 1)
    suffix[-1] = {(0, 0)}
    for j in range(len(active) - 1, -1, -1):
        z = active[j]
        suffix[j] = {((r + m) & 3, x ^ (z if m & 1 else 0))
                     for r, x in suffix[j + 1] for m in range(n[z] + 1)}
    t = list(n)

    def visit(j, residue, xor):
        if (residue, xor) not in suffix[j]:
            return
        if j == len(active):
            yield tuple(t)
            return
        z = active[j]
        for m in range(n[z] + 1):
            t[z] = n[z] - 2 * m
            yield from visit(j + 1, (residue - m) & 3,
                             xor ^ (z if m & 1 else 0))

    yield from visit(0, 0, 31 ^ v)


def old_support(n):
    d = walsh(n)
    support = set()
    for i in range(32):
        for cut in range(2):
            value = d[i] + (-C[i] if cut else C[i])
            require((i == cut == 0 and value == 32)
                    or value in (0, -8, 8), "invalid old Walsh magnitude")
            if value:
                support.add(i | (cut << 5))
    return support


def supported_planes(support):
    """All supported old two-subspaces, listed by their nonzero points.

    A new three-subspace meets the old frequency hyperplane in one of
    these two-subspaces. Its other four points form a coset in the new
    half. The test below checks all those cosets simultaneously.
    """
    nonzero = sorted(support - {0})
    planes = set()
    for j, u in enumerate(nonzero):
        for v in nonzero[j + 1:]:
            if u ^ v in support:
                planes.add(tuple(sorted((u, v, u ^ v))))
    return tuple(sorted(planes))


LOW_MASKS = tuple(sum(1 << i for i in range(64) if not i & (1 << j))
                  for j in range(6))


def extends_three_space(support, planes):
    """Bit-parallel inclusion test for every translate of every plane."""
    translated = [support]
    for j, low in enumerate(LOW_MASKS):
        shift = 1 << j
        for k in range(1 << j):
            bits = translated[k]
            translated.append(((bits & low) << shift) | ((bits >> shift) & low))
    return any(support & translated[u] & translated[v] & translated[w]
               for u, v, w in planes)


def pair_edge(n, a, b, planes):
    """Return a feasible refinement witness, or None after exhaustion."""
    c = tuple(2 * (CHARACTERS[i][a] + CHARACTERS[i][b]) for i in range(32))
    refinements = 0
    spectral_passes = 0
    for t in multiplicity_refinements(n, a ^ b):
        refinements += 1
        if refinements % 256 == 1:
            checkpoint()
        d = walsh(t)
        if any((abs(di) != 4 if ci else di not in (0, -8, 8))
               for ci, di in zip(c, d)):
            continue
        spectral_passes += 1
        new_support = 0
        for i, (ci, di) in enumerate(zip(c, d)):
            if di + ci:
                new_support |= 1 << i
            if di - ci:
                new_support |= 1 << (i | 32)
        if extends_three_space(new_support, planes):
            continue
        m = tuple((nz - tz) // 2 for nz, tz in zip(n, t))
        return m, refinements, spectral_passes
    return None, refinements, spectral_passes


def perfect_matchings(vertices):
    """All matchings, without assuming that an isolated vertex exists."""
    if not vertices:
        yield ()
        return
    a = vertices[0]
    for j, b in enumerate(vertices[1:], 1):
        rest = vertices[1:j] + vertices[j + 1:]
        for tail in perfect_matchings(rest):
            yield ((min(a, b), max(a, b)),) + tail


def verify_case(n, index):
    planes = supported_planes(old_support(n))
    edges = []
    witnesses = []
    tried = passed = 0
    for a, b in itertools.combinations(LABELS, 2):
        checkpoint()
        witness, count, spectral_count = pair_edge(n, a, b, planes)
        tried += count
        passed += spectral_count
        if witness is not None:
            edges.append((a, b))
            witnesses.append({"pair": (a, b), "m": witness})
    edge_set = set(edges)
    matchings = tuple(perfect_matchings(LABELS))
    require(len(matchings) == 15, "six-label matching enumeration failed")
    require(not any(all(edge in edge_set for edge in matching)
                    for matching in matchings),
            f"case {index}: feasible-pair graph has a perfect matching")
    isolated = tuple(a for a in LABELS if all(a not in edge for edge in edges))
    require(bool(isolated), f"case {index}: no isolated vertex")
    return {"case": index, "projection": n, "edges": edges,
            "isolated": isolated, "witnesses": witnesses,
            "refinements_tested": tried, "spectral_passes": passed}


def main():
    global DEADLINE, STOP_FILE
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=("projections", "all"), default="all")
    parser.add_argument("--case", type=int, choices=range(8),
                        help="verify one orbit only (zero-based)")
    parser.add_argument("--seconds", type=float, default=1800.0,
                        help="positive wall-clock budget, default 1800 seconds")
    parser.add_argument("--stop-file", help="halt if this sentinel exists")
    args = parser.parse_args()
    require(0 < args.seconds < float("inf"), "wall-clock budget must be finite and positive")
    require(args.case is None or args.stage == "all", "--case requires the full matching stage")
    start = time.monotonic()
    DEADLINE = start + args.seconds
    STOP_FILE = Path(args.stop_file) if args.stop_file else None
    checkpoint()
    images, counts = projections()
    require(len(images) == 370, f"expected 370 projections, got {len(images)}")
    reps, sizes = orbit_representatives(images)
    require(len(reps) == 8, f"expected eight orbits, got {len(reps)}")
    result = {"projections": len(images), "orbits": len(reps),
              "orbit_sizes": sizes, "statistics": counts}
    if args.stage == "all":
        indices = range(8) if args.case is None else (args.case,)
        cases = []
        for index in indices:
            checkpoint()
            cases.append(verify_case(reps[index], index))
        result["cases"] = cases
        if args.case is None:
            require(sorted(len(case["edges"]) for case in cases)
                    == [0, 0, 0, 0, 0, 0, 1, 4],
                    "edge counts disagree with the claimed graph distribution")
            cycle = next(case for case in cases if len(case["edges"]) == 4)
            degrees = [sum(a in edge for edge in cycle["edges"]) for a in LABELS]
            require(sorted(degrees) == [0, 0, 2, 2, 2, 2],
                    "four-edge graph is not a four-cycle")
    else:
        result["representatives"] = reps
    result["seconds"] = round(time.monotonic() - start, 6)
    result["status"] = "PASS"
    checkpoint()
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except VerificationError as error:
        print(f"FAIL: {error}", file=sys.stderr)
        raise SystemExit(1)
