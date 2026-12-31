#!/usr/bin/env python3
"""Exact finite examples for prefix-JR and a fractional improvement bound.

Run with Python 3.10+; only the standard library is used.  All mathematical
quantities are fractions.  The sorted-score dual certificate bounds every
fractional committee, without sampling fractional committees.  Passing these
examples is not a proof for all approval profiles.
"""

from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction as Q
import re
import sys


DELTA = Q(9, 182)
EPSILON = Q(44, 45)
GAMMA = Q(295, 13104)
ZERO = Q(0)
ONE = Q(1)


class CheckError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise CheckError(message)


def total(values):
    return sum(values, ZERO)


def rational(value):
    """Accept integers and integer fractions; reject floats and expressions."""
    if type(value) is int:
        return Q(value)
    require(isinstance(value, str), "rational: expected an integer or fraction string")
    require(re.fullmatch(r"[+-]?\d+(?:/[+-]?\d+)?", value) is not None,
            "rational: invalid fraction syntax")
    parts = value.split("/")
    try:
        return Q(int(parts[0]), int(parts[1]) if len(parts) == 2 else 1)
    except (ValueError, ZeroDivisionError) as error:
        raise CheckError("rational: invalid numerator or denominator") from error


@dataclass(frozen=True)
class Profile:
    name: str
    candidates: tuple
    approvals: tuple
    q: tuple | None
    rho: tuple | None

    @property
    def n(self):
        return len(self.approvals)

    @property
    def m(self):
        return len(self.candidates)


def load_profile(record):
    name = record.get("name")
    require(isinstance(name, str) and bool(name), "profile: missing name")
    names = record.get("candidates")
    require(isinstance(names, (list, tuple)), "profile: invalid candidate list")
    require(all(isinstance(c, str) and c for c in names), "profile: invalid candidate name")
    require(len(set(names)) == len(names), "profile: duplicate candidate name")
    index = {c: j for j, c in enumerate(names)}
    ballots = record.get("approvals")
    require(isinstance(ballots, (list, tuple)) and bool(ballots), "profile: empty electorate")
    approvals = []
    for ballot in ballots:
        require(isinstance(ballot, (list, tuple)), "profile: invalid ballot")
        require(all(isinstance(c, str) and c in index for c in ballot),
                "profile: unknown approval")
        require(len(set(ballot)) == len(ballot), "profile: repeated approval")
        approvals.append(frozenset(index[c] for c in ballot))
    empty_voter = any(not ballot for ballot in approvals)
    q = record.get("q")
    rho = record.get("rho")
    if empty_voter:
        require(q is None and rho is None, "profile: empty-approval branch has no positive-b certificate")
    else:
        require(isinstance(q, (list, tuple)) and len(q) == len(names), "profile: q length")
        require(isinstance(rho, (list, tuple)) and len(rho) == len(approvals), "profile: rho length")
        q = tuple(rational(x) for x in q)
        rho = tuple(rational(x) for x in rho)
    return Profile(name, tuple(names), tuple(approvals), q, rho)


@dataclass(frozen=True)
class Certificate:
    mu: Q
    p: tuple
    b: Q
    L: Q
    v: tuple
    F: Q
    w: tuple
    H: Q
    scores: tuple
    ordered: tuple


def check_certificate(profile):
    q, rho = profile.q, profile.rho
    require(q is not None and rho is not None, "certificate: missing q or rho")
    require(all(x >= 0 for x in q) and total(q) == 1, "certificate: q is not a probability vector")
    require(all(x >= 0 for x in rho) and total(rho) == 1,
            "certificate: rho is not a probability vector")
    mu = Q(1, profile.n)
    p = tuple(total(q[c] for c in ballot) for ballot in profile.approvals)
    b = min(p)
    require(b > 0, "certificate: zero minimum coverage")
    require(all(p[i] == b or rho[i] == 0 for i in range(profile.n)),
            "certificate: rho has support outside the minimum-coverage voters")
    L = ONE / b
    v = tuple(L * value for value in p)
    w = tuple((1 - DELTA) * rho[i] / b + DELTA * mu / p[i]
              for i in range(profile.n))
    scores = tuple(total(w[i] for i, ballot in enumerate(profile.approvals) if c in ballot)
                   for c in range(profile.m))
    require(all(score <= 1 for score in scores), "certificate: candidate score exceeds one")
    require(total(q[c] * scores[c] for c in range(profile.m)) == 1,
            "certificate: lottery score identity")
    require(all(q[c] == 0 or scores[c] == 1 for c in range(profile.m)),
            "certificate: positive lottery support does not score one")
    require(all(value >= 1 for value in v) and all(value > 0 for value in w),
            "certificate: v or weight positivity")
    F = total(mu / value for value in v)
    H = total(w)
    require(0 < F <= 1, "(2): F range")
    require(H == L * (1 - DELTA + DELTA * F) and H <= L, "(2): H identity or bound")
    return Certificate(mu, p, b, L, v, F, w, H, scores,
                       tuple(sorted(scores, reverse=True)))


def gains(profile, unrepresented):
    return tuple(total(Q(1, profile.n) for i in unrepresented if c in profile.approvals[i])
                 for c in range(profile.m))


def construct_ranking(profile, certificate):
    remaining = set(range(profile.m))
    unrepresented = set(range(profile.n))
    ranking, modes = [], []
    while remaining:
        available = gains(profile, unrepresented)
        j = len(ranking)
        r = ONE - Q(len(unrepresented), profile.n)
        t = max(available[c] for c in remaining)
        if certificate is None:
            mode = "greedy"
            chosen = max(remaining, key=lambda c: (available[c], -c))
        elif j * t > r:
            mode = "coverage"
            chosen = max(remaining, key=lambda c: (available[c], -c))
        else:
            mode = "score"
            chosen = max(remaining, key=lambda c: (certificate.scores[c], available[c], -c))
        ranking.append(chosen)
        modes.append(mode)
        remaining.remove(chosen)
        unrepresented = {i for i in unrepresented if chosen not in profile.approvals[i]}
    return tuple(ranking), tuple(modes)


def check_jr(profile, prefix):
    require(bool(prefix), "JR: prefix must be nonempty")
    unrepresented = {i for i, ballot in enumerate(profile.approvals) if not ballot.intersection(prefix)}
    available = gains(profile, unrepresented)
    require(all(len(prefix) * gain < 1 for gain in available),
            "JR: an unrepresented common-approval group reaches the threshold")
    return max(available, default=ZERO)


def check_score_dual(scores, k, threshold, excess, objective):
    """Validate sigma.x <= k*threshold + sum(excess) for 0<=x<=1, sum x=k."""
    require(1 <= k <= len(scores), "dual: invalid committee size")
    require(len(excess) == len(scores), "dual: multiplier length")
    require(all(value >= 0 for value in excess), "dual: negative box multiplier")
    require(all(scores[c] <= threshold + excess[c] for c in range(len(scores))),
            "dual: a candidate score is not dominated")
    require(objective == k * threshold + total(excess), "dual: incorrect objective")


def sorted_score_bound(certificate, k):
    threshold = certificate.ordered[k - 1]
    excess = tuple(max(score - threshold, ZERO) for score in certificate.scores)
    objective = k * threshold + total(excess)
    check_score_dual(certificate.scores, k, threshold, excess, objective)
    require(objective == total(certificate.ordered[:k]), "dual: sorted-score equality")
    return objective


@dataclass(frozen=True)
class Step:
    candidate: int
    mode: str
    r: Q
    t: Q
    h: Q
    delta_G: Q


@dataclass(frozen=True)
class Prefix:
    k: int
    C: int
    e: int
    r: Q
    G: Q
    F_U: Q
    d: Q
    upper: Q
    proof_upper: Q


def check_prefix_estimates(profile, certificate, steps, prefixes, coverage_voters,
                           score_steps, represented, selected_score):
    z = certificate
    k = len(steps)
    C = sum(step.mode == "coverage" for step in steps)
    e = k - C
    r = Q(len(represented), profile.n)
    G = (z.L + e) * r - k
    F_U = total(z.mu / z.v[i] for i in coverage_voters)
    d = ONE - Q(C) / z.L
    require(d >= 0 and r >= Q(C) / z.L, "(6): coverage count or represented mass")
    require(all(0 <= state.G <= G for state in prefixes) and 0 <= G <= z.L * d,
            "(6): prefix G bounds")

    first = next((state for state in prefixes if state.r >= Q(1, 9)), None)
    if first is None and r >= Q(1, 9):
        first_j, first_r = k, r
    elif first is not None:
        first_j, first_r = first.k, first.r
    else:
        first_j, first_r = None, None
    if first_j is None:
        require(Q(C) / z.L <= r < Q(1, 9), "(7): unreached threshold case")
    else:
        require(all(z.L * step.h >= Q(64, 81) / z.F for step in steps[:first_j]),
                "(7): early gain lower bound")
        require(first_j <= Q(81, 64) * z.F * z.L * first_r, "(7): first hitting time")
        coefficient = ONE - Q(81, 64) * z.F
        require(z.L * d >= z.L * first_r - first_j >= z.L * first_r * coefficient,
                "(7): first hitting time G comparison")
        if coefficient >= 0:
            require(z.L * d >= z.L * coefficient / 9, "(7): threshold substitution")
        else:
            require(z.F >= Q(64, 81), "(7): negative coefficient case")
    require(z.F >= Q(64, 81) * (1 - 9 * d), "(7): F lower bound")

    weighted_u = total(i * u for i, (u, h, change) in enumerate(score_steps, 1))
    require(weighted_u <= z.L * z.L * d, "(8): weighted score-step unrepresented mass")
    positive_parts = ZERO
    for i, (u, h, change) in enumerate(score_steps, 1):
        positive = max(ONE - 4 * i / z.L, ZERO)
        require(u <= 4 * i * u / z.L + positive, "(8): individual positive-part bound")
        require(z.L * h - u <= change, "(8): score gain excess")
        positive_parts += positive
    require(positive_parts <= z.L / 8, "(8): positive-part sum versus integral")
    sum_u = total(u for u, h, change in score_steps)
    gained_score = total(h for u, h, change in score_steps)
    require(sum_u / z.L <= 4 * d + Q(1, 8), "(8): score-step mass sum")
    require(total(change for u, h, change in score_steps) <= G,
            "(8): score-step G increments")
    require(gained_score <= sum_u / z.L + d, "(8): score-step gains")
    require(1 - r <= d, "(8): final unrepresented mass")
    outside_U = ONE - Q(len(coverage_voters), profile.n)
    require(outside_U == gained_score + 1 - r, "(8): voter partition")
    require(z.F - F_U <= outside_U <= 6 * d + Q(1, 8), "(8): F minus F_U")

    top = sorted_score_bound(z, k)
    loss = top - selected_score
    charge = total(1 - z.scores[step.candidate] for step in steps if step.mode == "coverage")
    new_weights = total(z.w[i] for i in coverage_voters)
    B = Q(C) - DELTA * z.L * F_U
    require(0 <= loss <= charge <= C - new_weights <= B,
            "(4): sorted-score loss and coverage charges")
    gap = (z.H - B) / z.L
    require(gap == d + DELTA * (z.F + F_U - 1), "constant: gap identity")
    relaxed = d + DELTA * (Q(128, 81) - Q(128, 9) * d - 6 * d - Q(1, 8) - 1)
    require(gap >= relaxed == GAMMA > Q(1, 45), "constant: cancellation or strict margin")
    require(loss / z.H <= B / z.H <= 1 - GAMMA < EPSILON,
            "fractional weak Pareto: weighted-average improvement bound")
    return Prefix(k, C, e, r, G, F_U, d, loss / z.H, B / z.H)


def verify_ranking(profile, certificate, ranking, modes):
    require(len(ranking) == profile.m and all(type(c) is int for c in ranking)
            and set(ranking) == set(range(profile.m)), "ranking: not a candidate permutation")
    require(len(modes) == profile.m, "ranking: mode length")
    remaining = set(range(profile.m))
    unrepresented = set(range(profile.n))
    coverage_voters = set()
    steps, prefixes, score_steps = [], [], []
    selected_score = ZERO
    previous_G = ZERO
    e = 0
    for j, (chosen, mode) in enumerate(zip(ranking, modes)):
        require(chosen in remaining, "ranking: repeated selection")
        available = gains(profile, unrepresented)
        r = ONE - Q(len(unrepresented), profile.n)
        t = max(available[c] for c in remaining)
        newly = {i for i in unrepresented if chosen in profile.approvals[i]}
        h = Q(len(newly), profile.n)
        require(t <= 1 - r, "step: available gain exceeds unrepresented mass")
        if certificate is None:
            require(mode == "greedy" and h == t, "empty-approval branch: non-greedy step")
            require(any(not ballot for ballot in profile.approvals), "empty-approval branch: no witness")
            delta_G = ZERO
        else:
            z = certificate
            eligible = j * t > r
            require(mode == ("coverage" if eligible else "score"), "step: strict eligibility mismatch")
            require(r > (j - 1) * t and j * t < 1, "JR induction: pre-step invariant")
            if eligible:
                require(j > 0 and h == t, "coverage step: wrong candidate or initial step")
                require(z.ordered[j] <= 1, "(4): ordered coverage score")
                coverage_voters.update(newly)
            else:
                best_score = max(z.scores[c] for c in remaining)
                require(z.scores[chosen] == best_score, "score step: does not maximize score")
                require(h == max(available[c] for c in remaining if z.scores[c] == best_score),
                        "score step: new-coverage tie-break violated")
                require(z.scores[chosen] >= z.ordered[j], "(4): score-step ordered-score bound")
            require(z.scores[chosen] >= total(z.w[i] for i in newly), "(4): newly represented weights")
            require(all(available[c] == 0 for c in range(profile.m) if c not in remaining),
                    "(3): a selected candidate still has a new gain")
            mean_gain = total(profile.q[c] * available[c] for c in range(profile.m))
            middle = total(z.mu * z.v[i] for i in unrepresented)
            require(z.L * mean_gain == middle, "(3): lottery mean identity")
            require(h >= mean_gain and z.L * h >= middle >= 1 - r, "(3): step inequalities")
            require(z.L * h * z.F >= (1 - r) ** 2, "(7): Cauchy-Schwarz gain bound")
            if r < Q(1, 9):
                require(z.L * h >= Q(64, 81) / z.F, "(7): pre-threshold gain")
            if mode == "score":
                e += 1
            next_G = (z.L + e) * (r + h) - (j + 1)
            delta_G = next_G - previous_G
            if mode == "score":
                require(delta_G == (z.L + e) * h - (1 - r)
                        and delta_G >= e * (1 - r) / z.L, "(5): score-step increment")
                score_steps.append((1 - r, h, delta_G))
            else:
                require((z.L + e) * r >= j, "(6): coverage precondition G")
                require(delta_G == (z.L + e) * h - 1 and delta_G > 0,
                        "(6): strict coverage increment")
            require(next_G >= previous_G >= 0, "(6): monotone nonnegative G")
            previous_G = next_G
            selected_score += z.scores[chosen]
        remaining.remove(chosen)
        unrepresented.difference_update(newly)
        after = gains(profile, unrepresented)
        next_t = max((after[c] for c in remaining), default=ZERO)
        require(next_t <= t, "step: maximum new gain increased")
        if certificate is not None:
            require(r + h > j * t and (j + 1) * next_t < 1, "JR induction: post-step invariant")
        else:
            require(all(step.h >= next_t for step in steps) and h >= next_t,
                    "empty-approval branch: decreasing greedy gains")
        check_jr(profile, ranking[:j + 1])
        step = Step(chosen, mode, r, t, h, delta_G)
        steps.append(step)
        if certificate is not None:
            prefix = check_prefix_estimates(profile, certificate, steps, prefixes, coverage_voters,
                                            score_steps, set(range(profile.n)) - unrepresented,
                                            selected_score)
        else:
            # An empty ballot has improvement exactly zero for every x.
            prefix = Prefix(j + 1, 0, j + 1, r + h, ZERO, ZERO, ONE, ZERO, ZERO)
        prefixes.append(prefix)
    require(not remaining, "ranking: finite supply not exhausted")
    return tuple(steps), tuple(prefixes)


# Voters 0,4,8 are distinguished within three four-voter groups.  Voter 12
# approves all three group candidates and their duplicated support where present.
FIXTURES = (
    {
        "name": "mixed_overlap", "candidates": ["a", "b", "d", "a_copy", "c", "c_copy"],
        "approvals": [
            ["a", "a_copy"],
            ["a", "a_copy", "c", "c_copy"],
            ["a", "a_copy", "c", "c_copy"],
            ["a", "a_copy", "c", "c_copy"],
            ["b"], ["b", "c", "c_copy"], ["b", "c", "c_copy"], ["b", "c", "c_copy"],
            ["d"], ["d", "c", "c_copy"], ["d", "c", "c_copy"], ["d", "c", "c_copy"],
            ["a", "b", "d", "a_copy"],
        ],
        "q": ["1/3", "1/3", "1/3", 0, 0, 0],
        "rho": ["1/3", 0, 0, 0, "1/3", 0, 0, 0, "1/3", 0, 0, 0, 0],
        "ranking": ["a", "c", "b", "d", "a_copy", "c_copy"],
        "modes": ["score", "coverage", "score", "score", "score", "score"],
    },
    {
        "name": "disjoint_boundary", "candidates": ["a", "b", "c", "a_copy"],
        "approvals": [["a", "a_copy"], ["b"], ["c"]],
        "q": ["1/3", "1/3", "1/3", 0], "rho": ["1/3", "1/3", "1/3"],
        "ranking": ["a", "b", "c", "a_copy"], "modes": ["score"] * 4,
    },
    {
        "name": "crossing_cycle", "candidates": ["a", "b", "c"],
        "approvals": [["a", "b"], ["b", "c"], ["a", "c"]],
        "q": ["1/3", "1/3", "1/3"], "rho": ["1/3", "1/3", "1/3"],
        "ranking": ["a", "b", "c"], "modes": ["score"] * 3,
    },
    {
        "name": "one_voter_zero_support", "candidates": ["a", "z"], "approvals": [["a"]],
        "q": [1, 0], "rho": [1], "ranking": ["a", "z"], "modes": ["score", "score"],
    },
    {
        "name": "empty_approval", "candidates": ["a", "b", "a_copy"],
        "approvals": [["a", "a_copy"], ["b"], []], "q": None, "rho": None,
        "ranking": ["a", "b", "a_copy"], "modes": ["greedy"] * 3,
    },
    {
        "name": "empty_candidate_supply", "candidates": [], "approvals": [[]],
        "q": None, "rho": None, "ranking": [], "modes": [],
    },
)


def expect_rejected(label, operation):
    try:
        operation()
    except CheckError:
        return label
    raise CheckError("negative control was accepted: " + label)


def negative_controls():
    rejected = []

    def bad_fixture(label, base, key, value):
        record = deepcopy(FIXTURES[base])
        record[key] = value

        def operation():
            profile = load_profile(record)
            if profile.q is not None:
                check_certificate(profile)

        rejected.append(expect_rejected(label, operation))

    bad_fixture("q normalization", 0, "q", [0, "1/3", "1/3", 0, 0, 0])
    bad_fixture("negative q", 0, "q", ["-1/3", "2/3", "2/3", 0, 0, 0])
    bad_fixture("zero minimum coverage", 0, "q", [1, 0, 0, 0, 0, 0])
    bad_fixture("q length", 0, "q", [1])
    bad_fixture("rho normalization", 0, "rho", [0] * 13)
    bad_fixture("rho minimum support", 0, "rho", [0, 0, 0, 0, "1/3", 0, 0, 0, "1/3", 0, 0, 0, "1/3"])
    bad_fixture("candidate score above one", 0, "rho", [1] + [0] * 12)
    bad_fixture("duplicate candidate name", 1, "candidates", ["a", "b", "c", "a"])
    bad_fixture("unknown approval", 1, "approvals", [["a"], ["b"], ["missing"]])
    bad_fixture("repeated approval", 1, "approvals", [["a", "a"], ["b"], ["c"]])
    bad_fixture("empty electorate", 1, "approvals", [])
    bad_fixture("float input", 0, "q", [0.5, "1/3", "1/3", 0, 0, 0])
    for label, value in (("boolean input", True), ("zero denominator", "1/0"),
                         ("expression input", "1 + 1"), ("decimal input", "0.5")):
        rejected.append(expect_rejected(label, lambda value=value: rational(value)))

    mixed = load_profile(FIXTURES[0])
    z = check_certificate(mixed)
    ranking, modes = construct_ranking(mixed, z)
    rejected.append(expect_rejected("score preference", lambda: verify_ranking(
        mixed, z, (4, 0, 1, 2, 3, 5), modes)))
    rejected.append(expect_rejected("coverage maximum", lambda: verify_ranking(
        mixed, z, (0, 1, 4, 2, 3, 5), modes)))
    rejected.append(expect_rejected("ranking permutation", lambda: verify_ranking(
        mixed, z, ranking[:-1] + (ranking[-2],), modes)))
    disjoint = load_profile(FIXTURES[1])
    dz = check_certificate(disjoint)
    dr, dm = construct_ranking(disjoint, dz)
    rejected.append(expect_rejected("score coverage tie-break", lambda: verify_ranking(
        disjoint, dz, (0, 3, 1, 2), dm)))
    rejected.append(expect_rejected("strict eligibility at equality", lambda: verify_ranking(
        disjoint, dz, dr, ("score", "coverage", "score", "score"))))
    rejected.append(expect_rejected("JR at exact threshold", lambda: check_jr(disjoint, (0, 3, 1))))
    rejected.append(expect_rejected("false fractional dual", lambda: check_score_dual(
        z.scores, 2, ZERO, (ZERO,) * mixed.m, ZERO)))
    rejected.append(expect_rejected("negative dual multiplier", lambda: check_score_dual(
        z.scores, 2, ONE, (-ONE,) + (ZERO,) * (mixed.m - 1), ONE)))
    return tuple(rejected)


def show(profile, certificate, steps, prefixes):
    print(f"{profile.name}: voters={profile.n} candidates={profile.m}")
    if certificate is None:
        print("  empty ballot: improvement <= 0; greedy coverage; no positive-b certificate")
    else:
        z = certificate
        q_text = ", ".join(f"{profile.candidates[c]}:{value}" for c, value in enumerate(profile.q) if value)
        rho_text = ", ".join(f"{i}:{value}" for i, value in enumerate(profile.rho) if value)
        print(f"  q=({q_text}); rho, zero-based voters=({rho_text})")
        print(f"  b={z.b} L={z.L} F={z.F} H={z.H}; scores="
              + ",".join(str(value) for value in z.scores))
    for step, prefix in zip(steps, prefixes):
        relation = ">" if (prefix.k - 1) * step.t > step.r else "<="
        condition = f"{(prefix.k - 1) * step.t}{relation}{step.r}"
        print(f"  k={prefix.k} {profile.candidates[step.candidate]} {step.mode}: "
              f"jt{relation}r ({condition}); t={step.t} h={step.h}; "
              f"JR=ok; fractional improvement <= {prefix.upper}")
    if not prefixes:
        print("  no nonempty prefixes; JR and fractional requirements are vacuous")


def main():
    require(ONE - DELTA * (Q(128, 9) + 6) == 0, "constant: coefficient of d")
    require(DELTA * (Q(128, 81) - Q(1, 8) - 1) == GAMMA > Q(1, 45),
            "constant: exact margin")
    count = 0
    print(f"Exact checks: delta={DELTA}; epsilon={EPSILON}; margin={GAMMA}")
    for record in FIXTURES:
        profile = load_profile(record)
        z = check_certificate(profile) if profile.q is not None else None
        ranking, modes = construct_ranking(profile, z)
        require(tuple(profile.candidates[c] for c in ranking) == tuple(record["ranking"]),
                "fixture: unexpected ranking")
        require(modes == tuple(record["modes"]), "fixture: unexpected modes")
        steps, prefixes = verify_ranking(profile, z, ranking, modes)
        show(profile, z, steps, prefixes)
        count += len(prefixes)
    controls = negative_controls()
    print(f"Rejected {len(controls)} negative controls: " + "; ".join(controls))
    print(f"PASS: {len(FIXTURES)} profiles, {count} nonempty prefixes")
    print("Scope: these profiles and certificates only; no universal theorem or logarithmic optimizer was verified.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckError as error:
        print("FAIL: " + str(error), file=sys.stderr)
        sys.exit(1)
