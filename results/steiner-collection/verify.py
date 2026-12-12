#!/usr/bin/env python3
"""Exact finite-design collection times; Python 3.10+, standard library only.

Draw one block independently and uniformly at each positive integer time.
The stopping time is the first draw by which every point has appeared.
All comparisons and identities below use integers or fractions.Fraction.
"""

from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb


class VerificationError(RuntimeError):
    """A finite-field, incidence, or exact-probability identity failed."""


def check(condition: bool, message: str) -> None:
    if not condition:
        raise VerificationError(message)


def choose(n: int, k: int) -> int:
    return comb(n, k) if 0 <= k <= n else 0


class Field:
    """F_2, F_3, or F_2[x]/(x^2+x+1), with polynomial bits for F_4."""

    def __init__(self, q: int) -> None:
        check(q in (2, 3, 4), "The field order must be 2, 3, or 4.")
        self.q = q

    def add(self, a: int, b: int) -> int:
        return a ^ b if self.q == 4 else (a + b) % self.q

    def mul(self, a: int, b: int) -> int:
        if self.q != 4:
            return a * b % self.q
        result = 0
        while b:
            if b & 1:
                result ^= a
            a <<= 1
            if a & 4:
                a ^= 7
            b >>= 1
        return result

    def inv(self, a: int) -> int:
        check(0 < a < self.q, "A field inverse requires a nonzero element.")
        for b in range(1, self.q):
            if self.mul(a, b) == 1:
                return b
        raise VerificationError("A nonzero element has no multiplicative inverse.")

    def dot(self, a: tuple[int, ...], b: tuple[int, ...]) -> int:
        check(len(a) == len(b), "Dot-product dimensions differ.")
        result = 0
        for x, y in zip(a, b):
            result = self.add(result, self.mul(x, y))
        return result

    def verify(self) -> None:
        elements = range(self.q)
        for a in elements:
            check(self.add(a, 0) == a, "Additive identity failed.")
            check(self.mul(a, 1) == a, "Multiplicative identity failed.")
            check(self.mul(a, 0) == 0, "Multiplication by zero failed.")
            check(sum(self.add(a, b) == 0 for b in elements) == 1,
                  "Additive inverses are not unique.")
            if a:
                check(sum(self.mul(a, b) == 1 for b in elements) == 1,
                      "Multiplicative inverses are not unique.")
                check(self.mul(a, self.inv(a)) == 1, "Field inverse failed.")
        for a, b in product(elements, repeat=2):
            check(0 <= self.add(a, b) < self.q, "Addition is not closed.")
            check(0 <= self.mul(a, b) < self.q, "Multiplication is not closed.")
            check(self.add(a, b) == self.add(b, a), "Addition is not commutative.")
            check(self.mul(a, b) == self.mul(b, a), "Multiplication is not commutative.")
        for a, b, c in product(elements, repeat=3):
            check(self.add(self.add(a, b), c) == self.add(a, self.add(b, c)),
                  "Addition is not associative.")
            check(self.mul(self.mul(a, b), c) == self.mul(a, self.mul(b, c)),
                  "Multiplication is not associative.")
            check(self.mul(a, self.add(b, c)) ==
                  self.add(self.mul(a, b), self.mul(a, c)),
                  "Distributivity failed.")
        if self.q == 4:
            check(self.mul(2, 2) == self.add(2, 1), "The F_4 polynomial failed.")
            check(self.mul(self.mul(2, 2), 2) == 1, "The F_4 generator failed.")


@dataclass(frozen=True)
class Design:
    name: str
    n: int
    s: int
    blocks: tuple[int, ...]


def projective_plane(field: Field) -> Design:
    # Representatives have first nonzero coordinate 1; lines are normal kernels.
    points = []
    for vector in product(range(field.q), repeat=3):
        pivot = next((x for x in vector if x), None)
        if pivot == 1:
            points.append(vector)
    check(len(points) == field.q**2 + field.q + 1,
          "The number of projective points is incorrect.")
    for vector in product(range(field.q), repeat=3):
        pivot = next((x for x in vector if x), None)
        if pivot is not None:
            normalized = tuple(field.mul(x, field.inv(pivot)) for x in vector)
            check(normalized in points, "A projective class has no representative.")
    blocks = tuple(sorted(sum(1 << i for i, point in enumerate(points)
                              if field.dot(normal, point) == 0)
                          for normal in points))
    return Design(f"PG(2,{field.q})", len(points), field.q + 1, blocks)


def affine_plane(field: Field) -> Design:
    # Vertical lines and y=m*x+c give each affine direction exactly once.
    points = tuple(product(range(field.q), repeat=2))
    blocks = [sum(1 << i for i, (x, y) in enumerate(points) if x == c)
              for c in range(field.q)]
    for m, c in product(range(field.q), repeat=2):
        blocks.append(sum(1 << i for i, (x, y) in enumerate(points)
                          if y == field.add(field.mul(m, x), c)))
    return Design(f"AG(2,{field.q})", len(points), field.q, tuple(sorted(blocks)))


def cyclic_sts13() -> Design:
    blocks = tuple(sorted(sum(1 << ((x + shift) % 13) for x in base)
                          for base in ((0, 1, 4), (0, 2, 7))
                          for shift in range(13)))
    return Design("STS(13)", 13, 3, blocks)


def validate_family(n: int, blocks: tuple[int, ...]) -> None:
    check(n > 0 and len(blocks) > 0, "The point set and block family must be nonempty.")
    full = (1 << n) - 1
    union = 0
    for block in blocks:
        check(isinstance(block, int) and 0 < block <= full, "A block is invalid.")
        union |= block
    check(union == full, "Some point has zero probability of being collected.")


def verify_design(design: Design) -> tuple[int, int]:
    n, s, blocks = design.n, design.s, design.blocks
    validate_family(n, blocks)
    check(2 <= s < n, f"{design.name}: invalid block size.")
    check((n - 1) % (s - 1) == 0, f"{design.name}: replication is not integral.")
    check(n * (n - 1) % (s * (s - 1)) == 0,
          f"{design.name}: block count is not integral.")
    r = (n - 1) // (s - 1)
    b = n * (n - 1) // (s * (s - 1))
    check(len(blocks) == b, f"{design.name}: incorrect block count.")
    check(len(set(blocks)) == b, f"{design.name}: repeated block.")
    replication = [0] * n
    pairs = [[0] * n for _ in range(n)]
    for block in blocks:
        check(block.bit_count() == s, f"{design.name}: incorrect block size.")
        points = [i for i in range(n) if block >> i & 1]
        for i in points:
            replication[i] += 1
        for i, j in combinations(points, 2):
            pairs[i][j] += 1
    check(replication == [r] * n, f"{design.name}: incorrect point replication.")
    check(all(pairs[i][j] == 1 for i, j in combinations(range(n), 2)),
          f"{design.name}: a pair does not lie in exactly one block.")
    intersections = [(a & c).bit_count() for a, c in combinations(blocks, 2)]
    check(all(t in (0, 1) for t in intersections),
          f"{design.name}: distinct blocks share two points.")
    check(intersections.count(1) == n * choose(r, 2),
          f"{design.name}: incorrect number of intersecting block pairs.")
    return b, r


def hit_histogram(n: int, blocks: tuple[int, ...]) -> list[list[int]]:
    """H[k][h] counts k-subsets meeting exactly h blocks, by Gray enumeration."""
    validate_family(n, blocks)
    b = len(blocks)
    through = [tuple(j for j, block in enumerate(blocks) if block >> i & 1)
               for i in range(n)]
    histogram = [[0] * (b + 1) for _ in range(n + 1)]
    histogram[0][0] = 1
    multiplicity = [0] * b
    subset = cardinality = hits = 0
    for step in range(1, 1 << n):
        bit = step & -step
        point = bit.bit_length() - 1
        if subset & bit:
            cardinality -= 1
            for j in through[point]:
                multiplicity[j] -= 1
                if multiplicity[j] == 0:
                    hits -= 1
        else:
            cardinality += 1
            for j in through[point]:
                if multiplicity[j] == 0:
                    hits += 1
                multiplicity[j] += 1
        subset ^= bit
        histogram[cardinality][hits] += 1
    for k, row in enumerate(histogram):
        check(sum(row) == choose(n, k), "A subset slice has incorrect cardinality.")
        if k:
            check(row[0] == 0, "A nonempty subset meets no blocks.")
    return histogram


def verify_slice_moments(design: Design, histogram: list[list[int]]) -> Fraction:
    n, s, b = design.n, design.s, len(design.blocks)
    r = (n - 1) // (s - 1)
    intersecting = n * choose(r, 2)
    disjoint = choose(b, 2) - intersecting
    for k, row in enumerate(histogram):
        total = choose(n, k)
        misses = choose(n - s, k)
        first = b * (total - misses)
        second = (intersecting * (total - 2 * misses + choose(n - 2 * s + 1, k))
                  + disjoint * (total - 2 * misses + choose(n - 2 * s, k)))
        check(sum(h * count for h, count in enumerate(row)) == first,
              f"{design.name}: first slice moment failed at k={k}.")
        check(sum(choose(h, 2) * count for h, count in enumerate(row)) == second,
              f"{design.name}: second slice moment failed at k={k}.")
    row = histogram[3]
    total = choose(n, 3)
    mean = Fraction(sum(h * count for h, count in enumerate(row)), total * b)
    second_moment = Fraction(sum(h * h * count for h, count in enumerate(row)),
                             total * b * b)
    variance = second_moment - mean * mean
    check(variance >= 0, f"{design.name}: negative slice variance.")
    return variance


def expectation_ie(n: int, blocks: tuple[int, ...],
                   histogram: list[list[int]] | None = None) -> Fraction:
    """Sum_{A nonempty} (-1)^(|A|+1) b/h(A), h(A)=#{B:B meets A}."""
    if histogram is None:
        histogram = hit_histogram(n, blocks)
    b = len(blocks)
    coefficients = [0] * (b + 1)
    for k in range(1, n + 1):
        sign = 1 if k & 1 else -1
        for h, count in enumerate(histogram[k]):
            coefficients[h] += sign * count
    check(coefficients[0] == 0, "Inclusion-exclusion has a zero denominator.")
    check(sum(coefficients) == 1, "The alternating subset count is incorrect.")
    return sum((Fraction(b * coefficients[h], h) for h in range(1, b + 1)),
               Fraction(0))


def expectation_recurrence(n: int, blocks: tuple[int, ...]) -> tuple[Fraction, int]:
    """Solve E(C)=[b+sum_{B not subset C} E(C union B)]/(b-#{B subset C})."""
    validate_family(n, blocks)
    full, b = (1 << n) - 1, len(blocks)

    @lru_cache(maxsize=None)
    def remaining(collected: int) -> Fraction:
        if collected == full:
            return Fraction(0)
        numerator = Fraction(b)
        progress = 0
        for block in blocks:
            successor = collected | block
            if successor != collected:
                progress += 1
                numerator += remaining(successor)
        check(progress > 0, "A proper collection state is absorbing.")
        return numerator / progress

    value = remaining(0)
    states = remaining.cache_info().currsize
    remaining.cache_clear()
    return value, states


def full_expectation_ie(n: int, s: int) -> Fraction:
    b = choose(n, s)
    check(1 <= s <= n, "Invalid uniform-subset size.")
    return sum((Fraction((1 if k & 1 else -1) * choose(n, k) * b,
                         b - choose(n - k, s)) for k in range(1, n + 1)),
               Fraction(0))


def full_expectation_recurrence(n: int, s: int) -> Fraction:
    # Conditional on k collected points, j new points have hypergeometric counts.
    check(1 <= s <= n, "Invalid uniform-subset size.")
    b = choose(n, s)
    remaining = [Fraction(0)] * (n + 1)
    for k in range(n - 1, -1, -1):
        numerator = Fraction(b)
        for j in range(1, min(s, n - k) + 1):
            numerator += choose(n - k, j) * choose(k, s - j) * remaining[k + j]
        remaining[k] = numerator / (b - choose(k, s))
    return remaining[0]


def decimal(value: Fraction) -> str:
    with localcontext() as context:
        context.prec = 36
        return format(Decimal(value.numerator) / Decimal(value.denominator), ".15f")


def verify_negative_checks() -> int:
    tests = (
        (lambda: Field(6), "field order"),
        (lambda: Field(4).inv(0), "nonzero element"),
        (lambda: validate_family(3, (1, 2)), "zero probability"),
        (lambda: validate_family(3, (1, 2, 8)), "block is invalid"),
        (lambda: validate_family(3, ()), "must be nonempty"),
        (lambda: full_expectation_ie(3, 0), "uniform-subset size"),
        (lambda: full_expectation_recurrence(3, 4), "uniform-subset size"),
        (lambda: verify_design(Design("Repeated triple", 7, 3,
                                      (7, 25, 97, 42, 82, 76, 76))), "repeated block"),
        (lambda: verify_design(Design("Incorrect sizes", 7, 3,
                                      (3, 25, 97, 42, 82, 76, 52))), "incorrect block size"),
        (lambda: verify_design(Design("Incorrect replication", 7, 3,
                                      (7, 25, 97, 42, 82, 76, 56))), "point replication"),
        (lambda: verify_design(Design("Incorrect pairs", 7, 3,
                                      (7, 14, 28, 56, 112, 97, 67))), "exactly one block"),
    )
    for test, expected_message in tests:
        try:
            test()
        except VerificationError as error:
            check(expected_message in str(error), "An invalid example failed at the wrong check.")
            continue
        raise VerificationError("An invalid finite example was accepted.")
    return len(tests)


def verify_small_models() -> int:
    cases = (
        (1, (1,), Fraction(1)),
        (3, (7,), Fraction(1)),
        (3, (1, 2, 4), Fraction(11, 2)),
        (3, (3, 6), Fraction(3)),
        (3, (1, 2, 4, 7), Fraction(3)),
    )
    for n, blocks, expected in cases:
        ie = expectation_ie(n, blocks)
        recurrence, _ = expectation_recurrence(n, blocks)
        check(ie == recurrence == expected, "An elementary stopping-time identity failed.")
    return len(cases)


def main() -> None:
    fields = tuple(Field(q) for q in (2, 3, 4))
    for field in fields:
        field.verify()
    negative_count = verify_negative_checks()
    elementary_count = verify_small_models()
    designs = (tuple(projective_plane(field) for field in fields)
               + tuple(affine_plane(field) for field in fields) + (cyclic_sts13(),))
    print("Exact collection times under iid uniform draws with replacement")
    print("T = first positive draw by which all n points have appeared")
    print("Finite-field axioms: PASS (orders 2, 3, 4)")
    print(f"Elementary stopping-time identities: PASS ({elementary_count})")
    print(f"Explicit rejection checks: PASS ({negative_count}; independent of optimization)")
    results = {}
    design_crosschecks = full_state_crosschecks = 0
    for design in designs:
        b, r = verify_design(design)
        histogram = hit_histogram(design.n, design.blocks)
        variance = verify_slice_moments(design, histogram)
        design_time = expectation_ie(design.n, design.blocks, histogram)
        full_time = full_expectation_ie(design.n, design.s)
        check(full_time == full_expectation_recurrence(design.n, design.s),
              f"{design.name}: the uniform-subset expectations disagree.")
        recurrence, states = expectation_recurrence(design.n, design.blocks)
        check(recurrence == design_time,
              f"{design.name}: the design expectations disagree.")
        design_scope = f"PASS ({states} reachable states)"
        design_crosschecks += 1
        full_scope = "not evaluated (n > 9)"
        if design.n <= 9:
            full_blocks = tuple(sum(1 << i for i in subset)
                                for subset in combinations(range(design.n), design.s))
            recurrence, states = expectation_recurrence(design.n, full_blocks)
            check(recurrence == full_time,
                  f"{design.name}: the full collection-state recurrence disagrees.")
            full_scope = f"PASS ({states} reachable states)"
            full_state_crosschecks += 1
        delta = design_time - full_time
        results[design.name] = delta
        relation = ">" if delta > 0 else "<" if delta < 0 else "="
        print()
        print(f"{design.name}: n={design.n}, s={design.s}, b={b}, r={r}, lambda=1")
        print("  Block sizes, replication, pair coverage: PASS")
        print(f"  Inclusion-exclusion: {1 << design.n} point subsets")
        print(f"  Slice cardinalities and first two moments: PASS (k=0,...,{design.n})")
        print(f"  Var(h(A)/b | |A|=3) = {variance}")
        print(f"  E_design = {design_time} = {decimal(design_time)}")
        print(f"  E_full   = {full_time} = {decimal(full_time)}")
        print(f"  Delta    = {delta} = {decimal(delta)}; E_design {relation} E_full")
        print(f"  Design collection-state recurrence: {design_scope}")
        print("  Full cardinality recurrence: PASS")
        print(f"  Full collection-state recurrence: {full_scope}")
    check(results["AG(2,2)"] == 0, "AG(2,2) must equal the full pair model.")
    check(results["AG(2,3)"] < 0, "The AG(2,3) sign reversal failed.")
    check(all(delta > 0 for name, delta in results.items()
              if name not in ("AG(2,2)", "AG(2,3)")),
          "An expected positive finite comparison failed.")
    check(design_crosschecks == 7 and full_state_crosschecks == 3,
          "The recurrence cross-check scope is incorrect.")
    print()
    print("PASS: seven exact comparisons; AG(2,3) has negative excess.")
    print("Cross-checks: design states 7/7; full cardinalities 7/7; full states 3/7.")
    print("These finite examples do not establish an asymptotic statement.")


if __name__ == "__main__":
    main()
