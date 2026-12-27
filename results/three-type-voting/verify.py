#!/usr/bin/env python3
"""Exact, type-preserving certificates for Freixas--Kurz, arXiv:1103.0868v2, p.27.

Python 3.10+, standard library only. Run: python3 -B verify_examples.py
All checks use explicit exceptions, so optimization (-O) cannot disable them.
No solver, floating point, subprocess, network access, or file writes are used.
"""

from dataclasses import dataclass, replace
from fractions import Fraction as F
from itertools import product
from math import lcm, prod
from typing import Callable

V = tuple[int, int, int]
Q = tuple[F, F, F]
Pair = tuple[V, V]


class VerificationError(ValueError):
    pass


def need(condition: bool, message: str) -> None:
    if not condition:
        raise VerificationError(message)


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def fmt(values) -> str:
    return "(" + ",".join(map(str, values)) + ")"


@dataclass(frozen=True)
class Example:
    counts: V
    integer: tuple[int, int, int, int]  # quota first
    real: tuple[str, str, str, str]    # exact source values, quota first
    pairs: tuple[Pair, Pair, Pair]    # authenticated winning/losing types


EXAMPLES = (
    Example((9, 62, 71), (185, 46, 27, 8),
            ("463/3", "115/3", "68/3", "20/3"),
            (((1, 1, 14), (4, 0, 0)), ((1, 1, 14), (0, 5, 6)),
             ((1, 1, 14), (0, 0, 23)))),
    Example((19, 52, 65), (5617, 282, 155, 108),
            ("19921/5", "200", "110", "383/5"),
            (((3, 5, 37), (12, 13, 2)), ((3, 5, 37), (1, 33, 2)),
             ((3, 5, 37), (0, 0, 52)))),
    Example((30, 93, 30), (131, 24, 17, 10),
            ("367/3", "67/3", "16", "28/3"),
            (((1, 1, 9), (4, 2, 0)), ((1, 1, 9), (0, 7, 1)),
             ((1, 1, 9), (0, 0, 13)))),
    Example((8, 99, 10), (57, 19, 12, 5),
            ("51", "17", "21/2", "9/2"),
            (((0, 1, 9), (1, 1, 5)), ((0, 4, 2), (1, 1, 5)),
             ((3, 0, 0), (1, 1, 5)))),
    Example((3, 71, 37), (441, 127, 40, 19),
            ("695/2", "100", "63/2", "15"),
            (((1, 5, 6), (3, 1, 1)), ((1, 5, 6), (0, 11, 0)),
             ((1, 5, 6), (0, 1, 21)))),
)


@dataclass(frozen=True)
class Profiles:
    counts: V
    reference: tuple[int, int, int, int]
    winning: tuple[V, ...]
    losing: tuple[V, ...]


def profiles(example: Example) -> Profiles:
    n = example.counts
    q, a, b, c = example.integer
    need(all(type(x) is int and x > 0 for x in n), "invalid counts")
    need(all(type(x) is int for x in example.integer), "noninteger reference")
    need(q > 0 and a > b > c > 0 and dot(n, (a, b, c)) >= q,
         "invalid reference game")
    wins, losses = [], []
    for x in range(n[0] + 1):
        for y in range(n[1] + 1):
            # First winning height, with sentinels 0 and n[2]+1.
            k = min(n[2] + 1, max(0, (q - a*x - b*y + c - 1) // c))
            if k <= n[2]:
                wins.append((x, y, k))
            if k > 0:
                losses.append((x, y, k - 1))
    return Profiles(n, example.integer, tuple(wins), tuple(losses))


@dataclass(frozen=True)
class Envelope:
    low: F      # maximum losing score + 1
    high: F     # minimum winning score
    losing: V
    winning: V


def envelope(p: Profiles, weights) -> Envelope:
    z = tuple(map(F, weights))
    need(len(z) == 3 and min(z) >= 0, "invalid candidate weights")
    d = lcm(*(x.denominator for x in z))
    a, b, c = (int(x*d) for x in z)
    score = lambda x: a*x[0] + b*x[1] + c*x[2]
    u = min(p.winning, key=score)
    v = max(p.losing, key=score)
    return Envelope(F(score(v), d) + 1, F(score(u), d), v, u)


def representation(p: Profiles, quota, weights) -> Envelope:
    e = envelope(p, weights)
    need(e.low <= F(quota) <= e.high, "candidate changes the game or its unit margin")
    return e


def authenticate(p: Profiles, pairs) -> tuple[V, V, V]:
    need(len(pairs) == 3, "three tight pairs required")
    wins, losses = set(p.winning), set(p.losing)
    need(all(u in wins and v in losses for u, v in pairs),
         "tight pair is not an extreme winning/losing profile")
    return tuple(tuple(u[j] - v[j] for j in range(3)) for u, v in pairs)


def check_inverse(m, b) -> None:
    need(all(dot(row, tuple(b[k][j] for k in range(3))) == int(i == j)
             for i, row in enumerate(m) for j in range(3)), "incorrect inverse")
    need(all(x >= 0 for row in b for x in row), "inverse is not nonnegative")


def inverse(m) -> tuple[Q, Q, Q]:
    a = [[F(x) for x in row] + [F(i == j) for j in range(3)]
         for i, row in enumerate(m)]
    for j in range(3):
        pivot = next((i for i in range(j, 3) if a[i][j]), None)
        need(pivot is not None, "singular tight matrix")
        a[j], a[pivot] = a[pivot], a[j]
        scale = a[j][j]
        a[j] = [x / scale for x in a[j]]
        for i in range(3):
            if i != j:
                scale = a[i][j]
                a[i] = [x - scale*y for x, y in zip(a[i], a[j])]
    b = tuple(tuple(row[3:]) for row in a)
    check_inverse(m, b)
    return b


def witnesses(p: Profiles):
    q, *z = p.reference
    pivotal, exchanges = [], []
    for j in range(3):
        u = next((u for u in p.winning if u[j] and dot(u, z) - z[j] < q), None)
        need(u is not None, "type is not pivotal")
        v = tuple(u[k] - int(k == j) for k in range(3))
        need(dot(v, z) < q <= dot(u, z), "invalid pivotal witness")
        pivotal.append((v, u))
    for i, j in ((0, 1), (0, 2), (1, 2)):
        u = next((u for u in p.winning if u[i] and u[j] < p.counts[j]
                  and dot(u, z) - z[i] + z[j] < q), None)
        need(u is not None, "types are not strictly distinguished")
        v = tuple(u[k] - int(k == i) + int(k == j) for k in range(3))
        need(all(0 <= v[k] <= p.counts[k] for k in range(3))
             and dot(v, z) < q <= dot(u, z), "invalid exchange witness")
        exchanges.append((i + 1, j + 1, u, v))
    return pivotal, exchanges


def integer_lower_bounds(p: Profiles, b, base: Q, target: V):
    """Exclude every integer vector smaller than target in any coordinate."""
    need(all(x > 0 for row in b for x in row), "finite score bounds need positivity")
    records, blockers = [], {}
    for j in range(3):
        cap = target[j] - 1 - base[j]
        if cap < 0:
            records.append((None, 0, 0, 0))
            continue
        bounds = tuple(int(cap // x) for x in b[j])
        inside = integral = 0
        for t in product(*(range(h + 1) for h in bounds)):
            if dot(b[j], t) > cap:
                continue
            inside += 1
            z = tuple(base[k] + dot(b[k], t) for k in range(3))
            if any(x.denominator != 1 for x in z):
                continue
            integral += 1
            z = tuple(map(int, z))
            e = envelope(p, z)
            need(e.low > e.high, "integer leastness counterexample: " + fmt(z))
            blockers[z] = (t, e)
        records.append((bounds, prod(h + 1 for h in bounds), inside, integral))
    return records, blockers


def expect_rejection(action: Callable[[], object]) -> None:
    try:
        action()
    except VerificationError:
        return
    raise VerificationError("mutation was accepted")


def mutation_tests(example: Example, p: Profiles, m, b, real) -> int:
    count = 0
    for vector in (tuple(map(F, example.integer)), real):
        step = F(1, lcm(*(x.denominator for x in vector)))
        for j in range(4):
            for sign in (-1, 1):
                changed = list(vector)
                changed[j] += sign*step
                expect_rejection(lambda: representation(p, changed[0], changed[1:]))
                count += 1
    swapped = ((example.pairs[0][1], example.pairs[0][0]),) + example.pairs[1:]
    expect_rejection(lambda: authenticate(p, swapped))
    bad_inverse = [list(row) for row in b]
    bad_inverse[0][0] += 1
    expect_rejection(lambda: check_inverse(m, bad_inverse))
    expect_rejection(lambda: profiles(replace(example, counts=(0, *example.counts[1:]))))
    return count + 3


def verify(number: int, example: Example) -> tuple[int, int]:
    p = profiles(example)
    m = authenticate(p, example.pairs)
    b = inverse(m)
    base = tuple(sum(row) for row in b)  # B * (1,1,1)
    e = envelope(p, base)
    need(e.low == e.high, "real optimum does not have unit separation")
    real = (e.low, *base)
    need(real == tuple(map(F, example.real)), "source/exact-real discrepancy")
    representation(p, real[0], base)
    for u, v in example.pairs:
        need(dot(u, base) == real[0] and dot(v, base) == real[0] - 1,
             "claimed pair is not tight")
    q, *z = example.integer
    ei = representation(p, q, z)
    need(ei.low == ei.high == q, "integer quota not uniquely pinned")
    pivotal, exchanges = witnesses(p)
    records, blockers = integer_lower_bounds(p, b, base, tuple(z))
    mutations = mutation_tests(example, p, m, b, real)
    print(f"Example {number}: n={fmt(example.counts)}")
    print(f"  vertical profiles: winning={len(p.winning)}, losing={len(p.losing)}")
    for j, (v, u) in enumerate(pivotal, 1):
        print(f"  pivotal type {j}: {fmt(v)} -> {fmt(u)}")
    for i, j, u, v in exchanges:
        print(f"  strict exchange {i}->{j}: {fmt(u)} -> {fmt(v)}")
    for i, ((u, v), row) in enumerate(zip(example.pairs, m), 1):
        print(f"  tight pair {i}: {fmt(u)} - {fmt(v)} = {fmt(row)}")
    print("  inverse rows: " + " ".join(fmt(row) for row in b))
    print(f"  real least (q,w): {fmt(real)}; denominator={lcm(*(x.denominator for x in real))}")
    print(f"  integer least (q,w): {fmt(example.integer)}; tight scores={fmt(dot(row, z) for row in m)}")
    print(f"  separation gaps: real={e.high - e.low + 1}, integer={ei.high - ei.low + 1}")
    print(f"  quota lower witnesses: real={fmt(e.losing)}, integer={fmt(ei.losing)}")
    print(f"  coordinate gaps integer-real: {fmt(F(x)-y for x, y in zip(example.integer, real))}")
    for j, (bounds, box, inside, integral) in enumerate(records, 1):
        bound_text = "empty (real lower bound)" if bounds is None else fmt(bounds)
        print(f"  smaller w{j}: score-excess bounds={bound_text}; box={box}, simplex={inside}, integral={integral}, feasible=0")
    for zbad, (t, ebad) in sorted(blockers.items()):
        print(f"  rejected integer {fmt(zbad)}: t={fmt(t)}, quota interval=[{ebad.low},{ebad.high}]")
        print(f"    losing {fmt(ebad.losing)} scores {ebad.low - 1}; winning {fmt(ebad.winning)} scores {ebad.high}")
    total_real, total_integer = dot(example.counts, base), dot(example.counts, z)
    print(f"  total voter weight: real={total_real}, integer={total_integer}, gap={total_integer-total_real}")
    print(f"  mutations rejected: {mutations}; unique minimum total weight: certified")
    return sum(row[1] for row in records), mutations


def main() -> None:
    print("Freixas--Kurz arXiv:1103.0868v2, section 6, author page 27")
    print("Exact unit-margin, type-preserving verification; quota first.")
    totals = [verify(i, example) for i, example in enumerate(EXAMPLES, 1)]
    print(f"PASS: 5 simultaneous real and integer least representations; {sum(x[0] for x in totals)} bounded score triples; {sum(x[1] for x in totals)} mutations rejected.")


if __name__ == "__main__":
    try:
        main()
    except VerificationError as error:
        raise SystemExit("FAIL: " + str(error)) from error
