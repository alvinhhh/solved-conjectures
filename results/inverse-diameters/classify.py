"""Exact maximizing diameters for the inverse connective eccentricity index.

For a tree T the index is sum(eccentricity(v) / degree(v)).  The canonical
caterpillar reduction gives the score used here.  The quadratic envelope
restricts the optimum to two adjacent blocks; each block contributes at most
five leaf counts, with at most nine distinct candidates overall.  Searches use integer signs, and only final candidates are
evaluated with Fraction.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class Candidate:
    extra_leaves: int
    diameter: int
    score: Fraction


@dataclass(frozen=True)
class BlockSearch:
    block: int
    width: int
    peak_step: int | None
    last_nonnegative_step: int | None
    comparisons: int


@dataclass(frozen=True)
class Classification:
    n: int
    maximum_degree: int
    leaf_cap: int
    anchor: int
    candidates: tuple[Candidate, ...]
    maximizers: tuple[Candidate, ...]
    searches: tuple[BlockSearch, ...]

    @property
    def diameters(self) -> tuple[int, ...]:
        return tuple(sorted(candidate.diameter for candidate in self.maximizers))

    @property
    def maximum_score(self) -> Fraction:
        return self.maximizers[0].score

    @property
    def score_evaluations(self) -> int:
        return len(self.candidates)

    @property
    def search_comparisons(self) -> int:
        return sum(search.comparisons for search in self.searches)


def _validate(n: int, maximum_degree: int) -> None:
    if type(n) is not int or type(maximum_degree) is not int:
        raise TypeError("n and maximum_degree must be integers")
    if not (n >= 5 and 4 <= maximum_degree < n):
        raise ValueError("expected n >= 5 and 4 <= maximum_degree < n")


def _gain(k: int) -> Fraction:
    return Fraction(k * (2 * k + 3), 2 * (k + 2))


def _score(order_minus_one: int, capacity: int, extra_leaves: int) -> Fraction:
    q, r = divmod(extra_leaves, capacity)
    diameter = order_minus_one - extra_leaves
    path = Fraction(3 * diameter * diameter + 12 * diameter + diameter % 2, 8)
    return (
        path
        + extra_leaves
        + _gain(capacity) * (q * diameter - (q + 1) ** 2 // 4)
        + _gain(r) * (diameter - (q // 2 + 1))
    )


def canonical_score(n: int, maximum_degree: int, diameter: int) -> Fraction:
    """Evaluate Proposition 5.1 at a feasible canonical caterpillar."""
    _validate(n, maximum_degree)
    if type(diameter) is not int:
        raise TypeError("diameter must be an integer")
    capacity = maximum_degree - 2
    extra_leaves = n - 1 - diameter
    cap = capacity * (n - 2) // (capacity + 1)
    if not capacity <= extra_leaves <= cap:
        raise ValueError("diameter is not feasible")
    return _score(n - 1, capacity, extra_leaves)


def _last_good_step(
    order_minus_one: int, capacity: int, block: int, width: int
) -> BlockSearch:
    """Find the last r with B(r + 2) - B(r) >= 0, without a scan.

    Write M=N-qc, s=floor(q/2)+1, and
        f(r) = L - 5r/2 - T/((r+2)(r+4)),
        L = M/2 - 5/2 - 2s - 2q A(c), T = 2(M-s+2).
    This is exactly the two-step score difference.  T>0 on these blocks,
    so f is strictly concave.  Its adjacent differences are strictly
    decreasing, with sign equal to
        -5(r+2)(r+3)(r+4)(r+5) + 2T(2r+7).
    First locate the rightmost discrete peak, then binary-search the
    nonnegative interval to its right.  No canonical scores are evaluated.
    """
    if width < 2:
        return BlockSearch(block, width, None, None, 0)
    m = order_minus_one - block * capacity
    slot = block // 2 + 1
    t = 2 * (m - slot + 2)
    if t <= 0:
        raise ArithmeticError("block does not satisfy the concavity condition")
    scale = capacity + 2
    l_numerator = (m - 5 - 4 * slot) * scale - 2 * block * capacity * (2 * capacity + 3)
    comparisons = 0

    def nonnegative(r: int) -> bool:
        nonlocal comparisons
        comparisons += 1
        return (l_numerator - 5 * scale * r) * (r + 2) * (r + 4) >= 2 * scale * t

    def increasing(r: int) -> bool:
        nonlocal comparisons
        comparisons += 1
        return 2 * t * (2 * r + 7) >= 5 * (r + 2) * (r + 3) * (r + 4) * (r + 5)

    last = width - 2
    lo, hi = 0, last
    while lo < hi:
        mid = (lo + hi) // 2
        if increasing(mid):
            lo = mid + 1
        else:
            hi = mid
    peak = lo
    if not nonnegative(peak):
        return BlockSearch(block, width, peak, None, comparisons)

    lo, hi = peak, last
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if nonnegative(mid):
            lo = mid
        else:
            hi = mid - 1
    return BlockSearch(block, width, peak, lo, comparisons)


def classify(n: int, maximum_degree: int) -> Classification:
    """Return all maximizing diameters and every final candidate with its score.

    At most nine distinct canonical scores are evaluated.  The two integer searches
    per block use O(log(maximum_degree)) comparisons.  Integer arithmetic
    has its usual bit cost; this is not a constant-bit complexity claim.
    """
    _validate(n, maximum_degree)
    order_minus_one = n - 1
    capacity = maximum_degree - 2
    cap = capacity * (order_minus_one - 1) // (capacity + 1)

    # floor(linear / (4*c*curvature)), with the natural-number floor at zero.
    numerator = capacity * order_minus_one - 4 * capacity - 7
    denominator = 2 * (5 * capacity * capacity + 8 * capacity + 3)
    anchor = min(cap // (2 * capacity), max(0, numerator // denominator))

    leaf_counts: set[int] = set()
    searches: list[BlockSearch] = []
    for block in (2 * anchor, 2 * anchor + 1):
        base = block * capacity
        if base > cap:
            continue
        width = min(capacity, cap - base)
        search = _last_good_step(order_minus_one, capacity, block, width)
        searches.append(search)
        j = search.last_nonnegative_step
        j = 0 if j is None else j
        for remainder in {0, 1, j, j + 1, j + 2}:
            extra_leaves = base + remainder
            if remainder <= width and capacity <= extra_leaves <= cap:
                leaf_counts.add(extra_leaves)

    candidates = tuple(
        Candidate(k, order_minus_one - k, _score(order_minus_one, capacity, k))
        for k in sorted(leaf_counts)
    )
    if not candidates:
        raise ArithmeticError("candidate set is empty")
    maximum = max(candidate.score for candidate in candidates)
    maximizers = tuple(candidate for candidate in candidates if candidate.score == maximum)
    return Classification(n, maximum_degree, cap, anchor, candidates, maximizers, tuple(searches))


def maximizing_diameters(n: int, maximum_degree: int) -> tuple[int, ...]:
    """Return the complete increasing tuple of maximizing diameters."""
    return classify(n, maximum_degree).diameters


def _as_json(result: Classification) -> dict[str, object]:
    return {
        "n": result.n,
        "maximum_degree": result.maximum_degree,
        "leaf_cap": result.leaf_cap,
        "anchor": result.anchor,
        "candidates": [
            {
                "extra_leaves": candidate.extra_leaves,
                "diameter": candidate.diameter,
                "score": str(candidate.score),
            }
            for candidate in result.candidates
        ],
        "maximizing_diameters": result.diameters,
        "maximum_score": str(result.maximum_score),
        "score_evaluations": result.score_evaluations,
        "search_comparisons": result.search_comparisons,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("maximum_degree", type=int)
    args = parser.parse_args()
    try:
        result = classify(args.n, args.maximum_degree)
    except (TypeError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps(_as_json(result), indent=2))


if __name__ == "__main__":
    main()
