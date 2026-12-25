#!/usr/bin/env python3
"""Exact check of the 66-candidate, 65-seat election of PROOF.md.

Run:  python3 -IB verify.py        (also valid with -O; standard library only)

A ballot is a bit mask of candidates and a profile maps ballots to positive
integer voter counts.  Paper masses are multiplied by M = 35 * 935 = 32725 in
the ten base profiles and by 105 = 3 * M / 935 in every auxiliary election, so
no fraction is ever formed.

What is checked, for all 10 index pairs and all 4 omitted pairs (x, y):

1. Each base profile Q_h has exactly the two laminar proportional committees
   omitting one member of X, and each barred profile those omitting one of Y.
2. Each of the 935 auxiliary elections has the single laminar proportional
   committee omitting x, and its image under sigma the one omitting y.
3. The two decompositions have identical ballot counts, equal to the table.
4. The voter labels, fixed before any winner is known, embed both
   decompositions in one labelled election.

Nothing is assumed about how the rule reacts to renaming: every profile on
which a winner is used is built and analysed explicitly.
"""

import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

M = 35 * 935        # voters per unit of mass in a base profile
AUX = 3 * M // 935  # voters per unit of mass in an auxiliary election
SEATS = 65


class CheckFailed(Exception):
    """A claim of the proof does not hold."""


class NotLaminar(Exception):
    """The profile admits no laminar recursion with positive seat counts."""


def require(condition, message):
    if not condition:
        raise CheckFailed(message)


def voters(scale, numerator, denominator=1):
    """The integer scale * numerator / denominator, which must be exact."""
    count, remainder = divmod(scale * numerator, denominator)
    require(remainder == 0 and count > 0, "a voter count is not a positive integer")
    return count


def block(first, size):
    return [1 << c for c in range(first, first + size)]


U, V, X, Y, D, F = (block(0, 16), block(16, 16), block(32, 2),
                    block(34, 2), block(36, 19), block(55, 11))
UU, VV, XX, YY = sum(U), sum(V), sum(X), sum(Y)
ALL = (1 << 66) - 1


# Laminar proportionality ---------------------------------------------------

def components(items):
    """Connected components of the ballot intersection graph."""
    parts = []
    for ballot, count in items:
        mask, group, apart = ballot, [(ballot, count)], []
        for other, members in parts:
            if other & ballot:
                mask |= other
                group += members
            else:
                apart.append((other, members))
        apart.append((mask, group))
        parts = apart
    return [tuple(group) for _, group in parts]


def committees(items, seats):
    """All laminar proportional committees of a profile, or NotLaminar.

    Returns (forced, options): the committees are exactly `forced` together
    with any `take` candidates from each (pool, take) in `options`.

    The recursion is forced.  A unanimous profile is a leaf.  Otherwise, while
    a common candidate exists the ballots pairwise intersect, so no disjoint
    split is possible and every common candidate must be removed and elected.
    Once none is left, only splits remain; a split cannot separate two
    intersecting ballots, so its parts are unions of components, and equal
    voter-to-seat ratios give each component seats * mass / total seats.  An
    empty ballot can only end in a unanimous leaf with no candidate for its
    seat, so it is rejected.
    """
    common, union = -1, 0
    for ballot, count in items:
        if ballot == 0 or count < 1:
            raise NotLaminar
        common &= ballot
        union |= ballot
    if seats < 1:
        raise NotLaminar
    if common == union:
        spare = union.bit_count() - seats
        if spare < 0:
            raise NotLaminar
        return (union, ()) if spare == 0 else (0, ((union, seats),))
    if common:
        rest = tuple((ballot ^ common, count) for ballot, count in items)
        forced, options = committees(rest, seats - common.bit_count())
        return forced | common, options
    parts = components(items)
    if len(parts) < 2:
        raise NotLaminar
    total = sum(count for _, count in items)
    forced, options = 0, ()
    for part in parts:
        share, remainder = divmod(seats * sum(count for _, count in part), total)
        if remainder:
            raise NotLaminar
        chosen, free = component_committees(part, share)
        forced |= chosen
        options += free
    return forced, options


component_committees = lru_cache(maxsize=None)(committees)


def solve(profile, seats=SEATS):
    return committees(tuple(profile.items()), seats)


def expand(forced, options):
    """The explicit set of committees described by (forced, options)."""
    found = [forced]
    for pool, take in options:
        bits = [1 << c for c in range(pool.bit_length()) if pool >> c & 1]
        found = [w | sum(pick) for w in found for pick in combinations(bits, take)]
    return set(found)


def fails(check, *arguments):
    try:
        check(*arguments)
    except (CheckFailed, NotLaminar):
        return True
    return False


# The elections ------------------------------------------------------------

def base(h, top, pair, other_top, other_pair):
    """Q_h for (U, X, V, Y) and the barred profile for (V, Y, U, X)."""
    profile = {top | pair: voters(M, 9), top | D[h]: voters(M, 9),
               other_top | other_pair: voters(M, 18, 5)}
    profile.update({other_top | d: voters(M, 9, 5) for d in D if d != D[h]})
    profile.update({f: M for f in F})
    return profile


def rotations(i, j, repeats=3):
    """The choices (L, K, J) of the auxiliary elections for the pair (i, j)."""
    S = (D[i], D[j])
    G = [d for d in D if d not in S]
    for s, t in product(range(11), range(17)):
        L = {F[(s + r) % 11] for r in range(4)}
        K = {G[(t + r) % 17] for r in range(12)}
        g = G[(t + 12) % 17]
        for J in [S] * repeats + [(D[i], g), (D[j], g)]:
            yield L, K, J


UNDER_Y, BESIDE_Y, UNDER_X, BESIDE_X = (voters(AUX, 18, 5), voters(AUX, 3),
                                        voters(AUX, 72, 35), voters(AUX, 9, 5))


def auxiliary(L, K, J, x, y):
    """The auxiliary election of the choice (L, K, J) omitting x."""
    profile = {VV | YY: UNDER_Y}
    for f in F:
        if f in L:
            profile[VV | (YY ^ y) | f] = UNDER_Y
        else:
            profile[UU | (XX ^ x) | f] = UNDER_X
    for d in D:
        if d in J:
            profile[VV | d] = BESIDE_Y
        elif d in K:
            profile[UU | d] = BESIDE_X
        else:
            profile[d] = AUX
    return profile


def renaming(x, y):
    """sigma as a map on ballots: U <-> V, x <-> y, x' <-> y', D and F fixed."""
    image, cache = {}, {}
    for a, b in list(zip(U, V)) + [(x, y), (XX ^ x, YY ^ y)]:
        image[a], image[b] = b, a

    def rename(ballot):
        if ballot not in cache:
            cache[ballot] = sum(image.get(1 << c, 1 << c)
                                for c in range(66) if ballot >> c & 1)
        return cache[ballot]

    return rename


def auxiliary_sums(i, j, x, y, repeats=3):
    """Summed auxiliary ballots of both decompositions, winners verified."""
    sigma = renaming(x, y)
    sums, number = (Counter(), Counter()), 0
    for L, K, J in rotations(i, j, repeats):
        direct = auxiliary(L, K, J, x, y)
        mirrored = {sigma(ballot): count for ballot, count in direct.items()}
        require(len(mirrored) == len(direct) == 31, "auxiliary ballots are not distinct")
        require(sum(direct.values()) == SEATS * AUX, "auxiliary electorate size")
        for profile, omitted, total in ((direct, x, sums[0]), (mirrored, y, sums[1])):
            require(solve(profile) == (ALL ^ omitted, ()), "auxiliary winner is not forced")
            total.update(profile)
        number += 1
    return number, sums[0], sums[1]


def table(i, j, x, y):
    """Ballot counts of T from the balance table, with the singletons."""
    S = (D[i], D[j])
    T = {UU | XX: voters(M, 18), VV | YY: voters(M, 18)}
    for d in D:
        T[UU | d] = T[VV | d] = voters(M, 9) if d in S else voters(M, 324, 85)
        T[d] = voters(M, 3, 5) if d in S else voters(M, 69, 85)
    for f in F:
        T[UU | (XX ^ x) | f] = T[VV | (YY ^ y) | f] = voters(M, 216, 55)
        T[f] = voters(M, 2)
    return T


# Voter labels -------------------------------------------------------------

def layout(barred_shift=0):
    """Voter labels of the ten base profiles, fixed before any winner is known.

    A voter is a pair (ballot, number).  For each of its ballots a profile
    receives the half-open interval of numbers given here, so two profiles can
    share a voter only on an identical ballot.
    """
    plain, barred = [{} for _ in range(5)], [{} for _ in range(5)]
    big, small, fifth = voters(M, 9), voters(M, 18, 5), voters(M, 9, 5)
    for mine, other, top, pair in ((plain, barred, UU, XX), (barred, plain, VV, YY)):
        for h in range(5):
            mine[h][top | pair] = (big * h, big * h + big)
            other[h][top | pair] = (big * h, big * h + small)
            mine[h][top | D[h]] = (0, big)
            for t, d in enumerate(D):
                if t != h:
                    other[h][top | d] = (fifth * h, fifth * h + fifth)
    for h in range(5):
        for f in F:
            plain[h][f] = barred[h][f] = (M * h, M * h + M)
    if barred_shift:
        barred = [{ballot: (lo + barred_shift, hi + barred_shift)
                   for ballot, (lo, hi) in spans.items()} for spans in barred]
    return plain, barred


def check_layout(family, profiles):
    """Each labelled profile has its counts; a family is pairwise disjoint."""
    for spans, profile in zip(family, profiles):
        require(spans.keys() == profile.keys(), "labelled ballots differ")
        require(all(hi - lo == profile[ballot] for ballot, (lo, hi) in spans.items()),
                "labelled counts differ")
    for one, two in combinations(family, 2):
        for ballot in one.keys() & two.keys():
            require(one[ballot][1] <= two[ballot][0] or two[ballot][1] <= one[ballot][0],
                    "two electorates of one family share a voter")


def fit(i, j, total, first, second, plain, barred):
    """Embed both decompositions of the pair (i, j) in one labelled election.

    The numbers of a ballot are cut into atoms at all interval ends.  The
    labels of T are the atoms used by the four base profiles plus fresh ones.
    In each decomposition the labels outside its two base profiles must equal
    in number the summed auxiliary demand, so they can be dealt out freely.
    Returns the number of labels used by the four base profiles per ballot.
    """
    used = {}
    for ballot, count in total.items():
        spans = [family[h].get(ballot) for family in (plain, barred) for h in (i, j)]
        cuts = sorted({end for span in spans if span for end in span})
        size = [0] * 16
        for lo, hi in zip(cuts, cuts[1:]):
            tag = sum(1 << n for n, span in enumerate(spans)
                      if span and span[0] <= lo and hi <= span[1])
            size[tag] += hi - lo
        require(not any(size[tag] for tag in range(16) if tag & 3 == 3 or tag & 12 == 12),
                "two electorates of one decomposition share a voter")
        used[ballot] = sum(size[1:])
        fresh = count - used[ballot]
        require(fresh >= 0, "the fixed labels exceed the count of a ballot")
        for mask, demand in ((3, first), (12, second)):
            spare = fresh + sum(size[tag] for tag in range(1, 16) if not tag & mask)
            require(spare == demand[ballot], "labels left for the auxiliaries")
    return used


# Main ---------------------------------------------------------------------

def main():
    require(M == 32725 and AUX == 105 and AUX * 935 == 3 * M, "units")
    require(UU | VV | XX | YY | sum(D) | sum(F) == ALL
            and UU + VV + XX + YY + sum(D) + sum(F) == ALL, "candidate blocks")

    plain_profiles = [base(h, UU, XX, VV, YY) for h in range(5)]
    barred_profiles = [base(h, VV, YY, UU, XX) for h in range(5)]
    for profiles, pair in ((plain_profiles, X), (barred_profiles, Y)):
        for profile in profiles:
            require(sum(profile.values()) == SEATS * M, "base electorate size")
            require(expand(*solve(profile)) == {ALL ^ c for c in pair},
                    "base profile committees")
    for x, y in product(X, Y):
        sigma = renaming(x, y)
        for profile, barred in zip(plain_profiles, barred_profiles):
            require({sigma(b): n for b, n in profile.items()} == barred, "sigma Q_h")
    require(all(len(set(choice)) < 5 for choice in product(product(X, Y), repeat=5)),
            "pigeonhole")

    plain, barred = layout()
    check_layout(plain, plain_profiles)
    check_layout(barred, barred_profiles)

    cases = elections = 0
    totals = {}
    for (i, j), (x, y) in product(combinations(range(5), 2), product(X, Y)):
        number, first, second = auxiliary_sums(i, j, x, y)
        require(number == 935, "number of auxiliary elections")
        T = table(i, j, x, y)
        require(first + Counter(plain_profiles[i]) + Counter(plain_profiles[j]) == T,
                "first decomposition differs from the table")
        require(second + Counter(barred_profiles[i]) + Counter(barred_profiles[j]) == T,
                "second decomposition differs from the table")
        require(sum(T.values()) == 5 * SEATS * M, "size of T")
        used = fit(i, j, T, first, second, plain, barred)
        S = (D[i], D[j])
        expected = {UU | XX: voters(M, 18), VV | YY: voters(M, 18)}
        for d in D:
            expected[UU | d] = expected[VV | d] = voters(M, 9 if d in S else 18, 1 if d in S else 5)
        expected.update({f: voters(M, 2) for f in F})
        require({b: n for b, n in used.items() if n} == expected, "label unions")
        require(ALL ^ x != ALL ^ y, "the two forced winners coincide")
        totals[i, j, x, y] = T
        cases += 1
        elections += 2 * number

    # Negative controls.
    moved = dict(plain_profiles[0])
    moved[UU | XX] += 1
    moved[UU | D[0]] -= 1
    require(fails(solve, moved), "control: one moved voter stays laminar")
    require(fails(solve, plain_profiles[0], SEATS - 1), "control: 64 seats stay laminar")
    require(expand(*solve({3: 3, 5: 3, 24: 2}, 4)) == {15, 23}, "control: small tie")
    require(totals[0, 1, X[0], Y[0]] != totals[0, 1, X[0], Y[1]],
            "control: different omitted pairs balance")
    _, first, second = auxiliary_sums(0, 1, X[0], Y[0], repeats=1)
    require(first + Counter(plain_profiles[0]) + Counter(plain_profiles[1])
            != second + Counter(barred_profiles[0]) + Counter(barred_profiles[1]),
            "control: unrepeated S balances")
    _, first, second = auxiliary_sums(0, 1, X[0], Y[0])
    apart = layout(barred_shift=45 * M)
    check_layout(apart[1], barred_profiles)
    require(fails(fit, 0, 1, totals[0, 1, X[0], Y[0]], first, second, *apart),
            "control: disjoint labels for the two families fit")

    print(f"candidates 66, seats {SEATS}, M = {M}, auxiliary multiplier {AUX}")
    print("base profiles: 10 analysed, two laminar proportional committees each")
    print(f"cases: {cases} = 10 index pairs x 4 omitted pairs, 935 rotations each")
    print(f"auxiliary elections analysed: {elections}, every winner forced")
    print(f"ballot counts: both decompositions equal the table, {5 * SEATS * M} voters")
    print("voter labels: fixed layout fits both decompositions in every case")
    print("negative controls: 6 behaved as expected")
    print("PASS")


if __name__ == "__main__":
    try:
        main()
    except CheckFailed as error:
        print(f"FAIL: {error}")
        sys.exit(1)
