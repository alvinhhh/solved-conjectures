#!/usr/bin/env python3
"""Exact finite verification of two inverse power-index conjectures.

Requires Python 3.10 or later and only the standard library. Run
    python3 -B verify.py
or use --json for the same results in a machine-readable form.

For every labelled simple game on n = 2, 3, 4, 5 players this program checks
the following inequalities, with t = (3/4, 1/4, 0, ..., 0):

* Kurz, On the inverse power index problem, arXiv:1211.6353v1,
  Conjecture 1: ||SSI(v)-t||_1 >= 1/3 and ||BZ(v)-t||_1 >= k_m/l_m,
  where m = ceil(n/2), (k_1,l_1) = (1,2), (k_2,l_2) = (2,5),
  and for m >= 3 the recurrence is (8k-1,8l-2) when m is odd,
  and (2k,2l+3) when m is even.
  https://arxiv.org/abs/1211.6353
* Kurz, Ready for the design of voting rules?, arXiv:1405.0823,
  Conjecture 13: ||SSI(v)-t||_1 >= 1/3 and ||BZ(v)-t||_1 >= 14/37.
  https://arxiv.org/abs/1405.0823

A coalition is a bit mask; its membership in the winning family is one
bit of a truth-table integer. Players retain their labels throughout.
No quotient by isomorphism, sorting of powers, or weighting assumption
is used. BZ denotes the normalized Banzhaf index: each player's number
of swings divided by the sum of all players' swing counts. Its raw flip
probability instead has denominator 2**(n-1).

Coverage proof. A monotone Boolean function on n variables has unique
restrictions f_0,f_1 on its last variable. Both are monotone and satisfy
f_0 <= f_1 pointwise. Conversely, every such ordered pair determines one
monotone function. Starting with the two constants on zero variables,
monotone_tables applies exactly this bijection, without pruning. Only
the two constants fail the simple-game endpoints v(empty)=0,v(N)=1.
Thus the numbers of labelled games checked are 4, 18, 166, and 7579.
The known total counts are checked, together with uniqueness, endpoint
exclusion, and a separate edge-by-edge monotonicity test of every game.

For each game, SSI is computed twice: first by following all n! labelled
permutations and counting the unique pivot, then by enumerating swings
with coefficient |S|! (n-1-|S|)!. The integer numerators must agree for
every player. Every inequality uses exact integer cross multiplication;
Fractions are used for distances, powers, and reported minima. Endpoint
fixtures include both constants (rejected), every dictator, unanimity,
the nonempty-coalition game, and the tight three-player SSI example with
dummy extensions. Checks use explicit exceptions and remain active
under python -O.

A separate coefficient calculation verifies the quota-466 example in
Table 12. The checks are finite and leave the general proof to the text.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations
import json
from math import factorial
import sys


class VerificationError(Exception):
    """An exact check failed."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise VerificationError(message)


def monotone_tables(n: int) -> tuple[int, ...]:
    """Enumerate all labelled monotone truth tables, including constants."""
    require(type(n) is int and 0 <= n <= 5, "enumeration requires 0 <= n <= 5")
    tables = (0, 1)
    for dimension in range(1, n + 1):
        shift = 1 << (dimension - 1)
        tables = tuple(
            low | (high << shift)
            for low in tables
            for high in tables
            if low & ~high == 0
        )
    return tables


def validate_game(n: int, table: int) -> None:
    """Check representation, endpoints, and every Boolean-lattice edge."""
    require(type(n) is int and 2 <= n <= 5, "game requires 2 <= n <= 5")
    size = 1 << n
    require(type(table) is int and 0 <= table < (1 << size), "invalid truth table")
    require(table & 1 == 0, "empty coalition must lose")
    require((table >> (size - 1)) & 1 == 1, "grand coalition must win")
    for coalition in range(size):
        if (table >> coalition) & 1:
            for player in range(n):
                larger = coalition | (1 << player)
                require((table >> larger) & 1 == 1, "nonmonotone truth table")


def labelled_paths(n: int) -> tuple[tuple[tuple[int, int], ...], ...]:
    """List all labelled orders as (player, coalition-after-entry) paths."""
    paths = []
    for order in permutations(range(n)):
        coalition = 0
        path = []
        for player in order:
            coalition |= 1 << player
            path.append((player, coalition))
        paths.append(tuple(path))
    require(len(paths) == factorial(n), "wrong labelled permutation count")
    require(len(set(paths)) == len(paths), "repeated labelled permutation")
    return tuple(paths)


def permutation_pivots(
    n: int, table: int, paths: tuple[tuple[tuple[int, int], ...], ...]
) -> tuple[int, ...]:
    """Count first winning entries along all orders, without swing weights."""
    pivots = [0] * n
    for path in paths:
        for player, coalition in path:
            if (table >> coalition) & 1:
                pivots[player] += 1
                break
        else:
            raise VerificationError("permutation has no pivot")
    require(sum(pivots) == factorial(n), "pivot counts do not sum to n!")
    return tuple(pivots)


def swing_counts(n: int, table: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Return unweighted swings and factorial-weighted swing numerators."""
    swings = [0] * n
    weighted = [0] * n
    weights = tuple(factorial(k) * factorial(n - 1 - k) for k in range(n))
    for player in range(n):
        bit = 1 << player
        for coalition in range(1 << n):
            if coalition & bit == 0:
                if ((table >> coalition) & 1) == 0 and (
                    (table >> (coalition | bit)) & 1
                ) == 1:
                    swings[player] += 1
                    weighted[player] += weights[coalition.bit_count()]
    return tuple(swings), tuple(weighted)


def target_distance_numerator(counts: tuple[int, ...], denominator: int) -> int:
    """L1 distance from t, represented over the common denominator 4D."""
    require(len(counts) >= 2, "power vector needs at least two coordinates")
    require(type(denominator) is int and denominator > 0, "invalid denominator")
    require(all(type(c) is int and c >= 0 for c in counts), "invalid power counts")
    require(sum(counts) == denominator, "power counts are not normalized")
    return (
        abs(4 * counts[0] - 3 * denominator)
        + abs(4 * counts[1] - denominator)
        + 4 * sum(counts[2:])
    )


def banzhaf_bound(n: int) -> Fraction:
    """The n-dependent bound in the 2012 Conjecture 1."""
    require(type(n) is int and n >= 2, "bound requires n >= 2")
    m = (n + 1) // 2
    if m == 1:
        return Fraction(1, 2)
    k, ell = 2, 5
    for stage in range(3, m + 1):
        if stage % 2:
            k, ell = 8 * k - 1, 8 * ell - 2
        else:
            k, ell = 2 * k, 2 * ell + 3
    return Fraction(k, ell)


@dataclass(frozen=True, slots=True)
class Powers:
    """Exact common-denominator representations of the two indices."""

    ssi: tuple[int, ...]
    ssi_denominator: int
    swings: tuple[int, ...]

    @property
    def bz_denominator(self) -> int:
        return sum(self.swings)


def compute_powers(
    n: int, table: int, paths: tuple[tuple[tuple[int, int], ...], ...]
) -> Powers:
    validate_game(n, table)
    pivots = permutation_pivots(n, table, paths)
    swings, weighted = swing_counts(n, table)
    require(pivots == weighted, f"permutation/factorial mismatch: n={n}, table={table:#x}")
    require(sum(swings) > 0, "zero total swing count")
    return Powers(pivots, factorial(n), swings)


def check_inequality(numerator: int, denominator: int, bound: Fraction, name: str) -> None:
    """Compare exact rational numbers without division or tolerances."""
    require(denominator > 0, "nonpositive distance denominator")
    require(
        numerator * bound.denominator >= denominator * bound.numerator,
        f"{name} failed: {Fraction(numerator, denominator)} < {bound}",
    )


def check_bounds(n: int, table: int, powers: Powers) -> tuple[Fraction, Fraction]:
    ssi_num = target_distance_numerator(powers.ssi, powers.ssi_denominator)
    bz_num = target_distance_numerator(powers.swings, powers.bz_denominator)
    ssi_den = 4 * powers.ssi_denominator
    bz_den = 4 * powers.bz_denominator
    context = f"n={n}, table={table:#x}"
    check_inequality(ssi_num, ssi_den, Fraction(1, 3), f"2012 SSI ({context})")
    check_inequality(bz_num, bz_den, banzhaf_bound(n), f"2012 BZ ({context})")
    check_inequality(ssi_num, ssi_den, Fraction(1, 3), f"2014 SSI ({context})")
    check_inequality(bz_num, bz_den, Fraction(14, 37), f"2014 BZ ({context})")
    return Fraction(ssi_num, ssi_den), Fraction(bz_num, bz_den)


def vector_strings(counts: tuple[int, ...], denominator: int) -> list[str]:
    return [str(Fraction(c, denominator)) for c in counts]


def witness(n: int, table: int, powers: Powers) -> dict:
    """A reproducible truth table and its labelled exact power vectors."""
    winning = [s for s in range(1 << n) if (table >> s) & 1]
    minimal = [
        s for s in winning
        if all(((table >> (s ^ (1 << i))) & 1) == 0 for i in range(n) if s & (1 << i))
    ]
    return {
        "truth_table_hex": hex(table),
        "minimal_winning_coalition_masks": minimal,
        "ssi": vector_strings(powers.ssi, powers.ssi_denominator),
        "swing_counts": list(powers.swings),
        "raw_banzhaf": vector_strings(powers.swings, 1 << (n - 1)),
        "normalized_banzhaf": vector_strings(powers.swings, powers.bz_denominator),
    }


def check_fixtures() -> int:
    """Explicit boundary values, dummy invariance, and rejection checks."""
    checked = 0
    for n in range(2, 6):
        paths = labelled_paths(n)
        full = (1 << (1 << n)) - 1
        for constant in (0, full):
            try:
                validate_game(n, constant)
            except VerificationError:
                checked += 1
            else:
                raise VerificationError("constant accepted as a simple game")
        for player in range(n):
            table = sum(1 << s for s in range(1 << n) if s & (1 << player))
            powers = compute_powers(n, table, paths)
            expected = tuple(Fraction(int(i == player)) for i in range(n))
            require(tuple(Fraction(c, factorial(n)) for c in powers.ssi) == expected,
                    "dictator SSI boundary failed")
            require(tuple(Fraction(c, powers.bz_denominator) for c in powers.swings) == expected,
                    "dictator BZ boundary failed")
            require(powers.swings[player] == 1 << (n - 1), "dictator raw swing count failed")
            checked += 1
        for table in (1 << ((1 << n) - 1), full ^ 1):
            powers = compute_powers(n, table, paths)
            require(powers.ssi == (factorial(n - 1),) * n, "symmetric SSI boundary failed")
            require(powers.swings == (1,) * n, "symmetric swing boundary failed")
            checked += 1
        if n >= 3:
            table = sum(
                1 << s for s in range(1 << n)
                if 2 * bool(s & 1) + bool(s & 2) + bool(s & 4) >= 3
            )
            powers = compute_powers(n, table, paths)
            expected_ssi = (Fraction(2, 3), Fraction(1, 6), Fraction(1, 6)) + (Fraction(0),) * (n - 3)
            require(tuple(Fraction(c, factorial(n)) for c in powers.ssi) == expected_ssi,
                    "tight SSI example or dummy invariance failed")
            require(powers.swings == (3 * 2 ** (n - 3),) + (2 ** (n - 3),) * 2 + (0,) * (n - 3),
                    "dummy swing scaling failed")
            distances = check_bounds(n, table, powers)
            require(distances == (Fraction(1, 3), Fraction(2, 5)), "tight example distances failed")
            checked += 1
    require(tuple(banzhaf_bound(n) for n in range(2, 6)) ==
            (Fraction(1, 2), Fraction(2, 5), Fraction(2, 5), Fraction(15, 38)),
            "2012 recurrence boundary values failed")
    return checked + 1


def table_12_distance() -> str:
    """Compute the coefficients below quota for the 15-voter example."""
    weights = (367, 99, 99, 99, 70, 29, 29, 12, 12, 5, 5, 2, 2, 1, 1)
    quota = 466
    counts = []
    for i, weight in enumerate(weights):
        coeff = [1] + [0] * (quota - 1)
        for j, other in enumerate(weights):
            if i != j:
                for degree in range(quota - 1, other - 1, -1):
                    coeff[degree] += coeff[degree - other]
        counts.append(sum(coeff[quota - weight:]))
    require(counts == [15155, 1229, 1229, 1229, 819, 205, 205, 51, 51, 13, 13, 3, 3, 1, 1],
            "Table 12 swing counts disagree")
    distance = sum(abs(Fraction(c, sum(counts)) - target) for c, target in
                   zip(counts, [Fraction(3, 4), Fraction(1, 4)] + [0] * 13))
    require(distance == banzhaf_bound(len(weights)) == Fraction(7646, 20207),
            "Table 12 distance disagrees with the recurrence")
    return str(distance)


def verify_all() -> dict:
    fixture_checks = check_fixtures()
    expected_totals = {0: 2, 1: 3, 2: 6, 3: 20, 4: 168, 5: 7581}
    rows = []
    permutations_checked = 0
    for n, expected in expected_totals.items():
        tables = monotone_tables(n)
        require(len(tables) == expected, f"incorrect monotone function count for n={n}")
        require(len(set(tables)) == expected, f"duplicate truth tables for n={n}")
        full = (1 << (1 << n)) - 1
        require(0 in tables and full in tables, "missing constant endpoints")
        if n < 2:
            continue
        paths = labelled_paths(n)
        minima: list[Fraction | None] = [None, None]
        minimizers = [0, 0]
        examples: list[dict | None] = [None, None]
        games = 0
        for table in tables:
            if table in (0, full):
                continue
            powers = compute_powers(n, table, paths)
            distances = check_bounds(n, table, powers)
            games += 1
            permutations_checked += len(paths)
            for index, distance in enumerate(distances):
                if minima[index] is None or distance < minima[index]:
                    minima[index] = distance
                    minimizers[index] = 1
                    examples[index] = witness(n, table, powers)
                elif distance == minima[index]:
                    minimizers[index] += 1
        require(games == expected - 2, f"incorrect simple-game count for n={n}")
        rows.append({
            "n": n,
            "monotone_functions_including_constants": expected,
            "labelled_simple_games": games,
            "minimum_ssi_distance": str(minima[0]),
            "minimum_banzhaf_distance": str(minima[1]),
            "2012_ssi_bound": "1/3",
            "2012_banzhaf_bound": str(banzhaf_bound(n)),
            "2014_ssi_bound": "1/3",
            "2014_banzhaf_bound": "14/37",
            "ssi_minimizer_count": minimizers[0],
            "banzhaf_minimizer_count": minimizers[1],
            "ssi_minimum_witness": examples[0],
            "banzhaf_minimum_witness": examples[1],
        })
    total = sum(row["labelled_simple_games"] for row in rows)
    require(total == 7767, "incorrect overall game count")
    return {
        "status": "PASS",
        "table_12_distance": table_12_distance(),
        "scope": "all labelled simple games on n=2,3,4,5; no all-n conclusion",
        "target": ["3/4", "1/4", "0", "..."],
        "banzhaf_normalization": "swing count / total swing count",
        "games_checked": total,
        "conjecture_inequalities_checked": 4 * total,
        "labelled_permutations_checked": permutations_checked,
        "endpoint_fixture_checks": fixture_checks,
        "results": rows,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--json", action="store_true", help="print exact results as JSON")
    arguments = parser.parse_args()
    try:
        report = verify_all()
    except VerificationError as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    if arguments.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print("PASS: exact exhaustive verification of both Kurz conjectures for n=2,3,4,5")
        print(" n  labelled games  min SSI L1  min normalized BZ L1  2012 BZ bound")
        for row in report["results"]:
            print(f" {row['n']}  {row['labelled_simple_games']:14}  "
                  f"{row['minimum_ssi_distance']:>10}  {row['minimum_banzhaf_distance']:>20}  "
                  f"{row['2012_banzhaf_bound']:>13}")
        print(f"Games: {report['games_checked']}; inequalities: {report['conjecture_inequalities_checked']}; "
              f"labelled permutations: {report['labelled_permutations_checked']}")
        print(f"Endpoint fixture checks: {report['endpoint_fixture_checks']}")
        print(f"Table 12 quota 466 distance: {report['table_12_distance']}")
        print("These finite checks do not establish the general bounds.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
