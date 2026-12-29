#!/usr/bin/env python3
"""Exact comparison for eight coupons. Run python3 -IB verify.py.

Draws are independent. Coupons 1 and 2 are central. The proposed family
puts total mass x on six equal spokes and splits 1-x between two anchors.
Relabeling the coupons preserves the completion time of every draw sequence.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd


class VerificationError(Exception):
    """A failed check, including when Python runs with optimization."""


def require(condition, message):
    if not condition:
        raise VerificationError(message)


CENTER = frozenset((1, 2))
ANCHORS = (frozenset((3, 4, 5)), frozenset((6, 7, 8)))
COUPONS = frozenset(range(1, 9))
LABELS = ANCHORS + tuple(CENTER | {j} for j in range(3, 9))
SUBSETS = tuple(frozenset(s) for n in range(1, 9)
                for s in combinations(sorted(COUPONS), n))


def proposed(x):
    require(isinstance(x, F) and 0 <= x <= 1, f"invalid spoke mass {x}")
    return ((1 - x) / 2,) * 2 + (x / 6,) * 6


def validate(masses):
    require(len(masses) == len(LABELS) and sum(masses) == 1
            and all(isinstance(p, F) and p >= 0 for p in masses),
            f"invalid probability vector {masses}")


def hit(s, masses):
    return sum((p for label, p in zip(LABELS, masses) if label & s), F(0))


def mean(masses, name):
    """Solve first-step equations and check inclusion-exclusion at every state."""
    validate(masses)
    times = {frozenset(): F(0)}
    signed = {}
    for s in SUBSETS:  # Every proper subset has already been solved.
        rate = hit(s, masses)
        require(rate > 0, f"{name}: unreachable coupons {sorted(s)}")
        # Move draws missing s (self-loops) to the left of the equation.
        cost = 1 + sum(p * times[s - label] for label, p in zip(LABELS, masses)
                       if label & s)
        times[s] = cost / rate

        # A nonempty set u remains entirely unseen after n draws with
        # probability (1-hit(u))**n. Sum inclusion-exclusion for P(T_s > n)
        # over n >= 0. Each of the finitely many geometric sums is 1/hit(u).
        signed[s] = (1 if len(s) % 2 else -1) / rate
        total = sum(value for u, value in signed.items() if u <= s)
        require(times[s] == total, f"{name}: means disagree for {sorted(s)}")
    return times[COUPONS]


def partial_fractions():
    """Return weights w for terms w / (a*(1-x) + b*x), keyed by (a,b)."""
    left, right = proposed(F(0)), proposed(F(1))
    validate(left)
    validate(right)
    require(hit(CENTER, left) == 0, "x=0 must leave both centers unseen")
    weights = defaultdict(F)
    for s in SUBSETS:
        # Rates are affine by construction. In sixths, their endpoints
        # count three units per hitting anchor and one per hitting spoke.
        u, v = 6 * hit(s, left), 6 * hit(s, right)
        require(u.denominator == v.denominator == 1 and u >= 0 and v > 0,
                f"invalid hit endpoints for {sorted(s)}")
        scale = gcd(int(u), int(v))
        a, b = int(u) // scale, int(v) // scale
        # Every factor is strictly positive for 0 < x <= 1, even if a=0.
        weights[a, b] += F(6 if len(s) % 2 else -6, scale)
    require(weights == {(0, 1): 1, (3, 1): 9, (3, 2): -81, (1, 1): 4,
                        (1, 2): -4, (2, 1): 36, (6, 5): 36},
            f"unexpected partial fractions {dict(weights)}")
    return weights


# Polynomials use ascending powers. Keep the full coefficient vector,
# including zeros, so degree bounds and endpoint checks remain explicit.
def multiply(p, q):
    result = [F(0)] * (len(p) + len(q) - 1)
    for i, c in enumerate(p):
        for j, d in enumerate(q):
            result[i + j] += c * d
    return result


def product(factors):
    result = [F(1)]
    for factor in factors:
        result = multiply(result, factor)
    return result


def evaluate(p, x):
    return sum(c * x**i for i, c in enumerate(p))


def clear_denominators(weights):
    """Derive N and D with E[T] = N/D. No interpolation or division at x=0."""
    factors = {(a, b): (a, b - a) for a, b in weights if a != b}
    denominator = product(factors.values())
    numerator = [F(0)] * len(denominator)
    for key, weight in weights.items():
        # The constant term (1,1) omits nothing. Each other term cancels
        # exactly its own factor from the common denominator.
        rest = product(f for k, f in factors.items() if k != key)
        a, b = key
        require((rest if a == b else multiply(rest, (a, b - a))) == denominator,
                f"failed cancellation for {key}")
        for i, c in enumerate(rest):
            numerator[i] += weight * c
    return numerator, denominator


def positive_on(p, lo, hi):
    """Certify positivity over [lo,hi] by a rational change of variable."""
    # For t >= 0, x=(lo+hi*t)/(1+t) covers [lo,hi). Expand (1+t)^d P(x).
    # Its constant and leading coefficients are P(lo) and P(hi). Strictly
    # positive coefficients suffice, including at the excluded endpoint hi.
    degree = len(p) - 1
    transformed = [F(0)] * (degree + 1)
    for i, c in enumerate(p):
        term = product([(lo, hi)] * i + [(1, 1)] * (degree - i))
        for j, value in enumerate(term):
            transformed[j] += c * value
    for x, endpoint in ((lo, transformed[0]), (hi, transformed[-1])):
        require(endpoint == evaluate(p, x), f"endpoint mismatch at {x}")
        require(endpoint > 0, f"lower bound fails at x={x}: P(x)={endpoint}")
    for j, c in enumerate(transformed):
        require(c > 0, f"positivity uncertified on [{lo},{hi}] at power {j}")


def verify(bad):
    require(len(set(LABELS)) == 8 and all(len(s) == 3 and s <= COUPONS for s in LABELS),
            "expected eight distinct triples")
    require(len(set(SUBSETS)) == len(SUBSETS) == 255, "incomplete subset enumeration")
    # Both anchors have mass 1/3. Only spokes meeting the first have mass 1/9.
    witness = (F(1, 3),) * 2 + tuple(F(1, 9) if s & ANCHORS[0] else F(0)
                                     for s in LABELS[2:])
    value = mean(witness, "witness")
    require(value == F(1503, 280), f"unexpected witness mean {value}")

    target = F(27, 5)
    require(value < target and target - value == F(9, 280), "unexpected separation margin")

    weights = partial_fractions()
    n, d = clear_denominators(weights)
    for i in range(1, 8):  # Independent spot checks, including anchors of mass zero.
        x = F(i, 7)
        actual = mean(proposed(x), f"x={x}")
        require(evaluate(d, x) > 0 and actual * evaluate(d, x) == evaluate(n, x),
                f"rational function mismatch at x={x}")

    # Negative control changes only the claimed bound. The same certificate
    # must reject it, with a concrete counterexample at the split point.
    bound = F(11, 2) if bad else target
    p = [bound.denominator * a - bound.numerator * b for a, b in zip(n, d)]
    split = F(7, 20)
    positive_on(p, F(0), split)
    positive_on(p, split, F(1))
    print("Checked 255 subsets for the witness and seven proposed laws.")
    print("Cleared polynomial coefficients (ascending):", *p)
    print(f"Eight coupons: {value} < {bound} < each proposed mean (infinite at x=0).")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bad", action="store_true",
                        help="test rejection of the false lower bound 11/2")
    try:
        verify(parser.parse_args().bad)
    except VerificationError as error:
        parser.exit(1, f"Verification failed: {error}\n")
