"""Reproducible independent checks for classify.py, using exact arithmetic."""

from __future__ import annotations

import argparse
import json
import platform
import time
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

import classify as classifier


def direct_caterpillar_score(n: int, maximum_degree: int, diameter: int) -> Fraction:
    """Sum ecc(v)/deg(v) vertex by vertex, without Proposition 5.1."""
    capacity = maximum_degree - 2
    remaining = n - 1 - diameter
    attachments = [0] * (diameter + 1)
    positions = sorted(range(1, diameter), key=lambda i: (-max(i, diameter - i), i))
    for position in positions:
        attachments[position] = min(capacity, remaining)
        remaining -= attachments[position]
    assert remaining == 0
    # Collect vertex numerators by degree before doing the rational divisions.
    totals = {1: 2 * diameter}
    for position in range(1, diameter):
        eccentricity = max(position, diameter - position)
        count = attachments[position]
        totals[count + 2] = totals.get(count + 2, 0) + eccentricity
        totals[1] += count * (eccentricity + 1)
    return sum((Fraction(value, degree) for degree, value in totals.items()), Fraction())


def literal_block_score(n_minus_one: int, capacity: int, block: int, r: int) -> Fraction:
    """Unsimplified rational expression, including duplicated block boundaries."""
    k = block * capacity + r
    d = n_minus_one - k
    def a(x: int) -> Fraction:
        return Fraction(x) + Fraction(1, x + 2) - Fraction(1, 2)

    path = 3 * Fraction(d * d, 8) + 3 * Fraction(d, 2) + Fraction(d % 2, 8)
    return (
        path
        + k
        + a(capacity) * (block * d - (block + 1) ** 2 // 4)
        + a(r) * (d - ((block + 2) // 2))
    )


def literal_step(n_minus_one: int, capacity: int, block: int, r: int) -> Fraction:
    return literal_block_score(n_minus_one, capacity, block, r + 2) - literal_block_score(
        n_minus_one, capacity, block, r
    )


def check_anchor(result: classifier.Classification) -> None:
    c = result.maximum_degree - 2
    n_minus_one = result.n - 1
    slope = 1 - Fraction(1, 2 * (c + 2))
    curvature = slope * (1 + Fraction(1, 4 * c)) - Fraction(3, 8)
    linear = slope * (n_minus_one - Fraction(1, 2)) - Fraction(3 * n_minus_one, 4) - Fraction(1, 2)
    vertex = linear / (4 * c * curvature)
    natural_floor = max(0, vertex.numerator // vertex.denominator)
    assert result.anchor == min(result.leaf_cap // (2 * c), natural_floor)


def check_search_certificates(result: classifier.Classification) -> int:
    """Check search answers using actual rational block-score differences."""
    check_anchor(result)
    n_minus_one = result.n - 1
    c = result.maximum_degree - 2
    checks = 0
    for search in result.searches:
        width, q = search.width, search.block
        if width < 2:
            assert search.peak_step is None and search.last_nonnegative_step is None
            continue
        peak = search.peak_step
        assert peak is not None and 0 <= peak <= width - 2
        value = literal_step(n_minus_one, c, q, peak)
        checks += 1
        if peak > 0:
            assert literal_step(n_minus_one, c, q, peak - 1) <= value
            checks += 1
        if peak < width - 2:
            # The peak is the rightmost one, even when two peak values tie.
            assert literal_step(n_minus_one, c, q, peak + 1) < value
            checks += 1
        last = search.last_nonnegative_step
        if last is None:
            assert value < 0
        else:
            assert peak <= last <= width - 2
            assert literal_step(n_minus_one, c, q, last) >= 0
            checks += 1
            if last < width - 2:
                assert literal_step(n_minus_one, c, q, last + 1) < 0
                checks += 1
    assert result.score_evaluations <= 9
    assert result.search_comparisons <= 4 * c.bit_length() + 2
    return checks


def check_small(maximum_order: int) -> dict[str, object]:
    cases = 0
    diameters_checked = 0
    block_steps_checked = 0
    zero_step_ties = 0
    ties: list[dict[str, object]] = []
    maximum_candidates = 0
    for n in range(5, maximum_order + 1):
        for maximum_degree in range(4, n):
            result = classifier.classify(n, maximum_degree)
            check_search_certificates(result)
            c = maximum_degree - 2
            scores: dict[int, Fraction] = {}
            for d in range(2, n - maximum_degree + 2):
                k = n - 1 - d
                if c <= k <= c * (d - 1):
                    direct = direct_caterpillar_score(n, maximum_degree, d)
                    assert classifier.canonical_score(n, maximum_degree, d) == direct
                    scores[k] = direct
                    diameters_checked += 1
            best = max(scores.values())
            expected = tuple(sorted(n - 1 - k for k, value in scores.items() if value == best))
            assert result.diameters == expected, (n, maximum_degree, result.diameters, expected)
            assert result.maximum_score == best
            for candidate in result.candidates:
                assert scores[candidate.extra_leaves] == candidate.score

            def direct_k(k: int) -> Fraction:
                if k not in scores:
                    scores[k] = direct_caterpillar_score(n, maximum_degree, n - 1 - k)
                return scores[k]

            for search in result.searches:
                good = []
                for r in range(search.width - 1):
                    k = search.block * c + r
                    difference = direct_k(k + 2) - direct_k(k)
                    assert difference == literal_step(n - 1, c, search.block, r)
                    block_steps_checked += 1
                    zero_step_ties += difference == 0
                    if difference >= 0:
                        good.append(r)
                assert search.last_nonnegative_step == (max(good) if good else None)
            if len(expected) > 1:
                ties.append({"n": n, "maximum_degree": maximum_degree, "diameters": expected, "score": str(best)})
            cases += 1
            maximum_candidates = max(maximum_candidates, result.score_evaluations)
    return {
        "maximum_order": maximum_order,
        "parameter_cases": cases,
        "canonical_diameters": diameters_checked,
        "block_steps": block_steps_checked,
        "zero_step_ties": zero_step_ties,
        "maximum_final_candidates": maximum_candidates,
        "global_ties": ties,
    }


def check_tie_fixtures() -> list[dict[str, object]]:
    fixtures = (
        (36, 4, (31, 33), Fraction(516)),
        (59, 4, (52, 54), Fraction(1364)),
        (75, 4, (66, 68), Fraction(2192)),
        (80, 6, (67, 71), Fraction(7555, 3)),
        (98, 4, (87, 89), Fraction(7449, 2)),
        (106, 6, (89, 93), Fraction(13210, 3)),
        (114, 4, (101, 103), Fraction(10057, 2)),
        (128, 10, (103, 111), Fraction(6475)),
        (137, 20, (110, 118), Fraction(149397, 20)),
        (174, 10, (141, 149), Fraction(59699, 5)),
    )
    checked = []
    for n, maximum_degree, diameters, score in fixtures:
        c = maximum_degree - 2
        values = {
            d: direct_caterpillar_score(n, maximum_degree, d)
            for d in range(2, n - maximum_degree + 2)
            if c <= n - 1 - d <= c * (d - 1)
        }
        assert max(values.values()) == score
        assert tuple(sorted(d for d, value in values.items() if value == score)) == diameters
        result = classifier.classify(n, maximum_degree)
        assert result.diameters == diameters and result.maximum_score == score
        checked.append({"n": n, "maximum_degree": maximum_degree, "diameters": diameters, "score": str(score)})
    return checked


def check_unlabeled_trees(maximum_order: int) -> dict[str, object]:
    try:
        import networkx as nx
    except ImportError as error:
        raise SystemExit("Install NetworkX to run the tree checks.") from error
    counts: dict[int, int] = {}
    eligible_counts: dict[int, int] = {}
    parameter_cases = 0
    noncanonical_diameters = 0
    for n in range(2, maximum_order + 1):
        counts[n] = 0
        eligible_counts[n] = 0
        best: dict[int, Fraction] = {}
        diameters: dict[int, set[int]] = {}
        for tree in nx.nonisomorphic_trees(n):
            counts[n] += 1
            degrees = dict(tree.degree())
            maximum_degree = max(degrees.values())
            if maximum_degree < 4:
                continue
            eligible_counts[n] += 1
            eccentricities = nx.eccentricity(tree)
            value = sum((Fraction(eccentricities[v], degrees[v]) for v in tree), Fraction())
            d = max(eccentricities.values())
            c = maximum_degree - 2
            if not c <= n - 1 - d <= c * (d - 1):
                noncanonical_diameters += 1
            if maximum_degree not in best or value > best[maximum_degree]:
                best[maximum_degree] = value
                diameters[maximum_degree] = {d}
            elif value == best[maximum_degree]:
                diameters[maximum_degree].add(d)
        assert counts[n] == (0, 0, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551)[n]
        assert set(best) == set(range(4, n))
        for maximum_degree, value in best.items():
            result = classifier.classify(n, maximum_degree)
            assert result.maximum_score == value
            assert result.diameters == tuple(sorted(diameters[maximum_degree]))
            parameter_cases += 1
    return {
        "status": "passed",
        "networkx_version": nx.__version__,
        "minimum_order": 2,
        "maximum_order": maximum_order,
        "unlabeled_trees_by_order": counts,
        "eligible_trees_by_order": eligible_counts,
        "unlabeled_trees": sum(counts.values()),
        "eligible_trees": sum(eligible_counts.values()),
        "parameter_cases": parameter_cases,
        "trees_with_noncanonical_feasible_diameter": noncanonical_diameters,
    }


def check_large_integers() -> dict[str, object]:
    cases: set[tuple[int, int]] = set()
    for c in (2, 3, 4, 17, 255, 2**53 + 1, 10**100 + 37):
        divisor = 2 * (5 * c * c + 8 * c + 3)
        for target in (0, 1, 2, 11):
            near_boundary = (target * divisor + 4 * c + 7) // c
            for offset in (-1, 0, 1, 2):
                n_minus_one = max(c + 2, near_boundary + offset)
                cases.add((n_minus_one + 1, c + 2))
    for c in (2, 3, 4, 17):
        for n in (2**53 - 1, 2**53 + 1, 10**100 + 39):
            cases.add((n, c + 2))

    certificate_checks = 0
    small_capacity_reference_cases = 0
    maximum_comparisons = 0
    for n, maximum_degree in sorted(cases):
        with patch.object(classifier, "_score", wraps=classifier._score) as score_calls:
            result = classifier.classify(n, maximum_degree)
            assert score_calls.call_count == result.score_evaluations <= 9
        certificate_checks += check_search_certificates(result)
        c = maximum_degree - 2
        if c <= 255:
            # Independently enumerate every remainder in the two-block window.
            values = {}
            for search in result.searches:
                for r in range(search.width + 1):
                    k = search.block * c + r
                    if c <= k <= result.leaf_cap:
                        values[k] = literal_block_score(n - 1, c, search.block, r)
            best = max(values.values())
            assert result.maximum_score == best
            assert result.diameters == tuple(sorted(n - 1 - k for k, value in values.items() if value == best))
            small_capacity_reference_cases += 1
        maximum_comparisons = max(maximum_comparisons, result.search_comparisons)

    # More than 600 decimal digits of degree: a remainder scan is impractical.
    giant_capacity = 2**2048 + 981
    giant_n = 7 * giant_capacity + 53
    started = time.perf_counter()
    with patch.object(classifier, "_score", wraps=classifier._score) as score_calls:
        giant = classifier.classify(giant_n, giant_capacity + 2)
        assert score_calls.call_count == giant.score_evaluations <= 9
    giant_elapsed = time.perf_counter() - started
    certificate_checks += check_search_certificates(giant)
    assert giant.search_comparisons <= 4 * giant_capacity.bit_length() + 2
    return {
        "boundary_and_large_integer_cases": len(cases),
        "window_exhaustions_with_capacity_at_most_255": small_capacity_reference_cases,
        "rational_search_certificate_checks": certificate_checks,
        "maximum_comparisons_before_giant_case": maximum_comparisons,
        "giant_case": {
            "order_bit_length": giant_n.bit_length(),
            "degree_bit_length": (giant_capacity + 2).bit_length(),
            "score_evaluations": giant.score_evaluations,
            "search_comparisons": giant.search_comparisons,
            "comparison_bound": 4 * giant_capacity.bit_length() + 2,
            "maximizer_count": len(giant.maximizers),
            "elapsed_seconds": round(giant_elapsed, 6),
        },
    }


def check_validation() -> int:
    invalid = ((4, 4), (5, 3), (5, 5), (-1, 4), (True, 4), (5.0, 4), (5, "4"))
    for n, maximum_degree in invalid:
        try:
            classifier.classify(n, maximum_degree)
        except (ValueError, TypeError):
            pass
        else:
            raise AssertionError((n, maximum_degree))
    for diameter in (-1, 0, 1, 3, 2.0):
        try:
            classifier.canonical_score(5, 4, diameter)
        except (ValueError, TypeError):
            pass
        else:
            raise AssertionError(diameter)
    assert classifier.classify(5, 4).diameters == (2,)
    full = classifier.classify(94, 6)
    assert tuple(k.extra_leaves for k in full.candidates) == tuple(range(8, 17))
    assert full.diameters == (81,) and full.maximum_score == Fraction(10411, 3)
    return len(invalid) + 6


def main() -> None:
    if not __debug__:
        raise SystemExit("Checks require Python assertions. Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--small-max", type=int, default=96)
    parser.add_argument("--trees-max", type=int, default=12)
    parser.add_argument("--output", type=Path, help="also write the successful report to this file")
    args = parser.parse_args()
    if args.small_max < 5 or not 2 <= args.trees_max <= 12:
        parser.error("expected small-max >= 5 and 2 <= trees-max <= 12")
    started = time.perf_counter()
    trees = check_unlabeled_trees(args.trees_max)
    receipt = {
        "status": "passed",
        "python_version": platform.python_version(),
        "arithmetic": "integers and fractions.Fraction; no floating point in classifications or comparisons",
        "validation_cases": check_validation(),
        "small_exhaustion": check_small(args.small_max),
        "explicit_tie_fixtures": check_tie_fixtures(),
        "unlabeled_trees": trees,
        "large_integers": check_large_integers(),
        "limitations": [
            "Finite checks do not replace the general structural reduction or the envelope and concavity proofs.",
            "Large-integer reference exhaustions use the proved two-block window, rather than enumerating every feasible diameter.",
            "The giant-degree case checks rational peak/root certificates and the logarithmic comparison bound; it does not enumerate its remainder range.",
            "The tree enumeration is limited to the orders recorded here and requires NetworkX.",
            "O(log degree) counts exact comparisons; integer bit complexity grows with the input size.",
        ],
    }
    receipt["elapsed_seconds"] = round(time.perf_counter() - started, 6)
    if args.output is not None:
        args.output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
