#!/usr/bin/env python3
"""Exact finite checks for prescribed and hidden matching sizes with appearance caps.

Rows offer zero, one, or two distinct labels. A policy takes a free label
immediately or skips. Inputs are fixed independently of its random choices.
The comparison may skip rows and need not use every label. All probabilities
and potential inequalities below use integers or fractions.Fraction.

Run with python3 -IB joint_check.py. The same checks run under -IBO.
The enumeration covers the finite cases listed in the output.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import prod


class CheckFailure(Exception):
    """An exact equality, inequality, or input requirement failed."""


def require(condition, message):
    if not condition:
        raise CheckFailure(message)


def rejects(operation, message):
    try:
        operation()
    except CheckFailure:
        return
    raise CheckFailure("rejection control accepted: " + message)


def validate_tape(tape, universe, cap):
    require(type(universe) is int and universe >= 0, "invalid universe")
    require(type(cap) is int and cap in (2, 3), "invalid appearance cap")
    counts = [0] * universe
    for row in tape:
        require(len(row) <= 2 and len(set(row)) == len(row), "invalid row")
        for label in row:
            require(type(label) is int and 0 <= label < universe, "invalid label")
            counts[label] += 1
            require(counts[label] <= cap, "appearance cap exceeded")


def loss(cap, n):
    require(type(cap) is int and cap in (2, 3) and type(n) is int and n >= 0, "invalid parameters")
    if cap == 2:
        return F(n // 2, 2)
    h, r = divmod(n, 4)
    return F(9 * h, 8) + (F(9, 56) if r == 1 and h else
                           F(1, 2) if r == 2 else F(3, 4) if r == 3 else F(0))


def excess(policy, n):
    if policy == "ordinary" and n >= 5 and n % 4 == 1:
        return F(3, 112)
    if policy == "exceptional" and n % 4 == 3:
        return F(1, 28)
    return F(0)


def potential(policy, a, b, c):
    """Potential in units of 1/112. T labels carry no potential."""
    if policy == "cap2":
        return 56 * (a // 2)
    u, e = a // 2 + b, a % 2
    if policy == "ordinary":
        return 56 * (a // 2) + 14 * (u // 2) + 7 * ((c + u % 2) // 2) + (21 + 7 * (u % 2)) * e
    require(policy == "exceptional", "unknown policy")
    return 56 * (a // 2) + 14 * (u // 2) + e * (18 if u % 2 == 0 else 32) + 8 * c


def advance_metadata(row, counts, types):
    new_counts, new_types = list(counts), list(types)
    for label in row:
        new_counts[label] += 1
        if counts[label] == 0:
            partner = next((j for j in row if j != label), None)
            new_types[label] = 2 if partner is not None and counts[partner] == 1 else 1
        else:
            new_types[label] = 3
    return tuple(new_counts), tuple(new_types)


def coin(policy, row, counts, types, cap):
    """Probability numerator/denominator of taking the first endpoint if both free."""
    if len(row) != 2:
        return 1, 1
    i, j = row
    last_i, last_j = counts[i] == cap - 1, counts[j] == cap - 1
    if last_i != last_j:
        return (1 if last_i else 0), 1
    if policy == "exceptional" and {types[i], types[j]} == {0, 1}:
        return (4 if types[i] == 1 else 3), 7
    return 1, 2


def step(policy, row, counts, types, distribution, denominator, cap):
    numerator, factor = coin(policy, row, counts, types, cap)
    result = {}
    for occupied, weight in distribution.items():
        free = [i for i in row if not occupied & (1 << i)]
        if len(free) < 2:
            target = occupied | (1 << free[0]) if free else occupied
            result[target] = result.get(target, 0) + weight * factor
        else:
            for label, share in zip(row, (numerator, factor - numerator)):
                if share:
                    target = occupied | (1 << label)
                    result[target] = result.get(target, 0) + weight * share
    return result, denominator * factor, factor


def marginals(distribution, universe):
    return tuple(sum(w for occupied, w in distribution.items() if not occupied & (1 << i))
                 for i in range(universe))


def mask_potentials(policy, types):
    values = []
    for mask in range(1 << len(types)):
        a = b = c = 0
        for i, kind in enumerate(types):
            if mask & (1 << i):
                a += kind == 0
                b += kind == 1
                c += kind == 2
        values.append(potential(policy, a, b, c))
    return values


def check_lattice(box=10):
    checks = 0
    for policy in ("cap2", "ordinary", "exceptional"):
        for a, b, c in product(range(box + 1), repeat=3):
            old = potential(policy, a, b, c)

            def drop(da, db, dc, numerator=0, denominator=1):
                nonlocal checks
                if a + da < 0 or b + db < 0 or c + dc < 0:
                    return
                new = potential(policy, a + da, b + db, c + dc)
                require((old - new) * denominator >= 112 * numerator,
                        ("potential drop", policy, (a, b, c), (da, db, dc), numerator, denominator))
                checks += 1

            require(old >= 0, "negative potential")
            if policy == "cap2":
                # Last-appearance priority makes every other merger charge zero.
                drop(-1, 0, 0)
                drop(-1, 1, 0)
                drop(-1, 0, 1)
                drop(0, -1, 0)
                drop(0, 0, -1)
                drop(-2, 1, 0, 1, 2)
                continue
            exceptional = policy == "exceptional"
            drop(-1, 0, 0, 9 if exceptional else 3, 56 if exceptional else 16)
            drop(-1, 1, 0, 0 if exceptional else 1, 1 if exceptional else 8)
            drop(-1, 0, 1, 5 if exceptional else 2, 56 if exceptional else 16)
            drop(0, -1, 0)
            drop(0, 0, -1)
            drop(-2, 1, 0, 1, 2)              # A+A, surviving P.
            drop(0, -2, 0, 1, 8)             # P+P, surviving T.
            drop(0, -1, -1, 1, 14 if exceptional else 16)
            drop(0, 0, -2, 2 if exceptional else 1, 49 if exceptional else 32)
            drop(-1, 0, 0, 1, 7 if exceptional else 8)  # A+C, surviving C.
            drop(-1, 0, -1, 1, 7 if exceptional else 8) # A+C, surviving T.
            drop(-1, -1, 1, 3 if exceptional else 1, 14 if exceptional else 4)
            drop(-1, -1, 0, 2 if exceptional else 1, 7 if exceptional else 4)
        for n in range(2, 130):
            target = loss(2 if policy == "cap2" else 3, n) + excess(policy, n)
            require(F(potential(policy, n, 0, 0), 112) == target, ("initial potential", policy, n))
            checks += 1
        require(potential(policy, 0, 0, 0) == 0, "terminal potential")
    return checks


def check_histories():
    prefixes = transitions = events = bounds = 0
    coverage = {"empty": 0, "comparison_skip": 0, "extra_label": 0, "last_priority": 0}
    for policy in ("cap2", "ordinary", "exceptional"):
        cap = 2 if policy == "cap2" else 3
        for universe, horizon in ((3, 4), (4, 3)):
            allmask = (1 << universe) - 1
            rows = ((),) + tuple((i,) for i in range(universe)) + tuple(combinations(range(universe), 2))
            masks = range(1 << universe)

            def visit(history, counts, types, distribution, denominator, matchings):
                nonlocal prefixes, transitions, events, bounds
                prefixes += 1
                require(sum(distribution.values()) == denominator and min(distribution.values()) > 0,
                        "invalid probability law")
                q = marginals(distribution, universe)
                h = mask_potentials(policy, types)
                for i in range(universe):
                    if counts[i]:
                        require(2 * q[i] <= denominator, ("seen marginal", policy, history, i))
                    if cap == 3 and types[i] == 2:
                        require(q[i] * (7 if policy == "exceptional" else 4)
                                <= denominator * (2 if policy == "exceptional" else 1),
                                ("C marginal", policy, history, i))
                for mask in masks:
                    joint = sum(w for occupied, w in distribution.items() if not occupied & mask)
                    if joint and mask:
                        labels = [i for i in range(universe) if mask & (1 << i)]
                        require(joint * denominator ** (len(labels) - 1) == prod(q[i] for i in labels),
                                ("positive joint identity", policy, history, mask))
                    events += 1
                expected_numerator = sum(w * occupied.bit_count() for occupied, w in distribution.items())
                for n in {mask.bit_count() for mask in matchings}:
                    target = n - loss(cap, n) - excess(policy, n)
                    require(expected_numerator * target.denominator >= denominator * target.numerator,
                            ("policy bound", policy, history, n))
                    bounds += 1
                if len(history) == horizon:
                    return
                for row in rows:
                    if any(counts[i] == cap for i in row):
                        continue
                    new_counts, new_types = advance_metadata(row, counts, types)
                    new_dist, new_den, factor = step(policy, row, counts, types, distribution, denominator, cap)
                    new_q = marginals(new_dist, universe)
                    new_h = mask_potentials(policy, new_types)
                    exhausted = sum(1 << i for i in range(universe) if new_counts[i] == cap)
                    before_exhausted = sum(1 << i for i in range(universe) if counts[i] == cap)
                    gain = [q[i] * factor - new_q[i] for i in range(universe)]
                    require(min(gain) >= 0, "occupancy decreased")
                    for s in masks:
                        if s & before_exhausted:
                            continue
                        outside_gain = sum(gain[i] for i in range(universe) if not s & (1 << i))
                        for used in (None,) + row:
                            if used is not None and not s & (1 << used):
                                continue
                            after = s if used is None else s ^ (1 << used)
                            if after & exhausted:
                                continue
                            delta_b = -outside_gain + (new_q[used] if used is not None else 0)
                            require(delta_b * 112 <= (h[s] - new_h[after]) * new_den,
                                    ("local deficit potential", policy, history + (row,), s, used))
                            transitions += 1
                            coverage["comparison_skip"] += used is None
                            coverage["extra_label"] += bool(sum(1 << i for i in row) & (allmask ^ s))
                    coverage["empty"] += not row
                    coverage["last_priority"] += len(row) == 2 and ((counts[row[0]] == cap - 1) !=
                                                                  (counts[row[1]] == cap - 1))
                    new_matchings = set(matchings)
                    for mask in matchings:
                        for i in row:
                            if not mask & (1 << i):
                                new_matchings.add(mask | (1 << i))
                    visit(history + (row,), new_counts, new_types, new_dist, new_den, new_matchings)

            visit((), (0,) * universe, (0,) * universe, {0: 1}, 1, {0})
    require(all(coverage.values()), "missing history coverage")
    return prefixes, transitions, events, bounds, coverage


def tournament(tree):
    """List (pair rows, surviving label, probability) before the final singleton."""
    if type(tree) is int:
        return [((), tree, F(1))]
    result = []
    for left_rows, left, lp in tournament(tree[0]):
        for right_rows, right, rp in tournament(tree[1]):
            rows = left_rows + right_rows + (tuple(sorted((left, right))),)
            for survivor in (left, right):
                result.append((rows, survivor, lp * rp / 2))
    return result


def tournament_tapes(tree):
    return [(rows + ((survivor,),), weight) for rows, survivor, weight in tournament(tree)]


def mixed_tapes():
    result = []
    for a, b in product((0, 1), (2, 3)):
        prefix = ((0, 1), (2, 3), (a, 4))
        result.append((prefix + ((a,), (b,)), F(3, 28)))
        for survivor in (b, 4):
            result.append((prefix + (tuple(sorted((b, 4))), (survivor,)), F(1, 14)))
    return result


def matching_masks(tape):
    matchings = {0}
    for row in tape:
        matchings |= {mask | (1 << i) for mask in matchings for i in row if not mask & (1 << i)}
    return matchings


def optimal_causal(tapes, allow_skips=True):
    """Bayesian optimal policy on an observation trie, with occupied set as state.

    Each node records only the rows already observed. Conditional next-row
    weights retain every compatible hidden input. No hidden discard is observed
    early. The input distribution is independent of all policy actions, so this
    state also suffices for policies with private memory or correlated coins.
    """
    require(tapes and sum(weight for _, weight in tapes) == 1, "input weights must sum to one")
    require(all(weight > 0 for _, weight in tapes), "nonpositive input weight")
    require(len({len(tape) for tape, _ in tapes}) == 1, "mixed horizons")
    children, masses, rows = [{}], [F(0)], [None]
    for tape, weight in tapes:
        node = 0
        masses[node] += weight
        for row in tape:
            if row not in children[node]:
                children[node][row] = len(children)
                children.append({})
                masses.append(F(0))
                rows.append(row)
            node = children[node][row]
            masses[node] += weight

    @lru_cache(None)
    def value(node, occupied):
        if node == 0:
            return sum(masses[child] * value(child, occupied) for child in children[node].values())
        free = [i for i in rows[node] if not occupied & (1 << i)]
        actions = ([None] if allow_skips or not free else []) + free
        best = None
        for used in actions:
            after = occupied if used is None else occupied | (1 << used)
            candidate = F(used is not None) + sum(masses[child] * value(child, after) / masses[node]
                                                 for child in children[node].values())
            if best is None or candidate > best:
                best = candidate
        require(best is not None, "missing legal action")
        return best

    return value(0, 0), value.cache_info().currsize


def direct_expected(policy, cap, universe, tapes):
    total = F(0)
    for tape, weight in tapes:
        validate_tape(tape, universe, cap)
        counts, types, distribution, denominator = (0,) * universe, (0,) * universe, {0: 1}, 1
        for row in tape:
            distribution, denominator, _ = step(policy, row, counts, types, distribution, denominator, cap)
            counts, types = advance_metadata(row, counts, types)
        total += weight * F(sum(w * mask.bit_count() for mask, w in distribution.items()), denominator)
    return total


def check_sharpness():
    cases = [("singleton", 2, 1, [( ((0,),), F(1))]),
             ("pair", 2, 2, tournament_tapes((0, 1))),
             ("triple", 3, 3, tournament_tapes(((0, 1), 2))),
             ("four", 3, 4, tournament_tapes(((0, 1), (2, 3)))),
             ("mixed-five", 3, 5, mixed_tapes())]
    result = []
    for name, cap, n, tapes in cases:
        require(sum(weight for _, weight in tapes) == 1, "unnormalized sharp construction")
        for tape, _ in tapes:
            validate_tape(tape, n, cap)
            require(len(tape) == n and any(mask.bit_count() == n for mask in matching_masks(tape)),
                    ("construction not perfect", name, tape))
        optimum, states = optimal_causal(tapes)
        no_skips, _ = optimal_causal(tapes, False)
        policy = "cap2" if cap == 2 else "exceptional" if n % 4 == 1 else "ordinary"
        expected = direct_expected(policy, cap, n, tapes)
        target = n - loss(cap, n)
        require(optimum == no_skips == expected == target, ("sharpness", name, optimum, expected, target))
        result.append((name, optimum, states))

    mixed = mixed_tapes()
    padded = [(((),) + tuple(tuple(2 * i + 1 for i in row) for row in tape) + ((),), weight)
              for tape, weight in reversed(mixed)]
    padded_optimum, padded_states = optimal_causal(padded)
    require(padded_optimum == F(26, 7) == direct_expected("exceptional", 3, 12, padded),
            "padding or label permutation changed performance")
    # Averaging perfect hindsight matchings gives five, a deliberate information leak control.
    clairvoyant = sum(weight * max(mask.bit_count() for mask in matching_masks(tape)) for tape, weight in mixed)
    require(clairvoyant == 5 and clairvoyant > padded_optimum, "missing information gap")
    rejects(lambda: require(padded_optimum == clairvoyant, "future input revealed"), "clairvoyant policy")
    rejects(lambda: require(5 - padded_optimum <= F(9, 8), "incorrect five-label loss"), "four-plus-singleton formula")
    rejects(lambda: require(5 - padded_optimum <= F(5, 4), "incorrect partition loss"), "three-plus-two formula")
    # Disjoint blocks have independent hidden choices; each block can condition on
    # earlier observations without improving its causal optimum. Check the exact sums.
    for cap in (2, 3):
        for n in range(1, 130):
            if cap == 2:
                block_loss = (n // 2) * F(1, 2)
            else:
                h, r = divmod(n, 4)
                block_loss = ((h - 1) * F(9, 8) + F(9, 7) if r == 1 and h else
                              h * F(9, 8) + (F(1, 2) if r == 2 else F(3, 4) if r == 3 else F(0)))
            require(block_loss == loss(cap, n), ("block formula", cap, n))
    return result, padded_states, direct_expected("ordinary", 3, 5, mixed)


def check_rejections():
    bad = [((((0, 0),), 1, 2), "duplicate endpoint"),
           ((((0, 1, 2),), 3, 3), "three endpoints"),
           ((((0,), (0,), (0,)), 1, 2), "appearance overflow"),
           ((((-1,),), 1, 3), "negative label"),
           ((((1,),), 1, 3), "out-of-universe label")]
    for arguments, name in bad:
        rejects(lambda arguments=arguments: validate_tape(*arguments), name)
    rejects(lambda: potential("unknown", 0, 0, 0), "unknown policy")
    rejects(lambda: loss(4, 5), "unsupported cap")
    rejects(lambda: optimal_causal([(((0,),), F(1, 2))]), "unnormalized hidden input")
    rejects(lambda: require(potential("ordinary", 0, 0, 0) - potential("ordinary", 2, 0, 0) >= 56,
                            "reversed potential inequality"), "reversed drop")
    rejects(lambda: require(0 >= 112 * F(1, 2), "AA charge unpaid"), "zero potential")
    # A concrete once-seen P endpoint and a fresh A endpoint. The comparison
    # uses P, leaving A in its future test. Fairness fails the exceptional
    # potential, and fairness without last-appearance priority fails cap two.
    counts, types = (0, 1, 1), (0, 1, 1)
    distribution, denominator = {2: 1, 4: 1}, 2
    ordinary, new_den, _ = step("ordinary", (0, 1), counts, types, distribution, denominator, 3)
    q = marginals(ordinary, 3)
    for policy in ("cap2", "exceptional"):
        drop = potential(policy, 1, 1, 0) - potential(policy, 0, 0, 1)
        rejects(lambda drop=drop: require(q[1] * 112 <= drop * new_den, "incorrect A+P coin"),
                "fair coin substituted for " + policy)
    # Reversing the bias similarly exceeds the charge paid for removing P.
    rejects(lambda: require(F(4, 7) * F(1, 2) <= F(3, 14), "reversed bias charge"), "reversed bias")
    return len(bad) + 8 + 3


def check_hidden():
    """A mixture of two possible optimum sizes with the same first two offers."""
    short, long = [], []
    for survivor in (0, 1):
        prefix = ((0, 1), (survivor, 2))
        short.append((prefix + ((survivor,), (), ()), F(1, 2)))
        for j in (3, 4):
            for last in (2, j):
                long.append((prefix + ((3, 4), (2, j), (last,)), F(1, 8)))
    for n, tapes in ((3, short), (5, long)):
        for tape, _ in tapes:
            validate_tape(tape, 5, 3)
            require(len(tape) == 5 and max(z.bit_count() for z in matching_masks(tape)) == n,
                    ("wrong padded optimum", tape))
        for policy in ("ordinary", "exceptional"):
            for tape, _ in tapes:
                result = direct_expected(policy, 3, 5, [(tape, F(1))])
                require(n - result == loss(3, n) + excess(policy, n),
                        ("tradeoff equality", n, tape, policy, result))

    # The 3:4 weights correspond to prices 3/4 and 1 on excess matches.
    mixed = [(tape, w * F(3, 7)) for tape, w in short] + [(tape, w * F(4, 7)) for tape, w in long]
    best, states = optimal_causal(mixed)
    require(best == optimal_causal(mixed, False)[0] == F(43, 14), "hidden-size optimum")
    benchmark = F(3, 7)*(3-loss(3, 3)) + F(4, 7)*(5-loss(3, 5))
    require(benchmark - best == F(3, 196), "minimax excess matches")
    # For ratios, use the same unnormalized payoff after multiplying the
    # mixing probabilities by their respective sizes and normalizing.
    require((benchmark - best) / (F(3, 7)*3 + F(4, 7)*5) == F(3, 812), "minimax excess ratio")
    for t in [F(j, 64) for j in range(65)] + [F(3, 7), F(9, 29)]:
        a, b = t / 28, (1-t)*F(3, 112)
        require(F(3, 4)*a + b == F(3, 112), "tradeoff")
        require(max(a, b) >= F(3, 196) and max(a/3, b/5) >= F(3, 812), "lower bounds")
        require((a == b) == (t == F(3, 7)) and (a/3 == b/5) == (t == F(9, 29)),
                "balancing probabilities")
    # Revealing the size in this specific Bayesian experiment yields a
    # separate oracle value. It can exceed the prescribed-size guarantees.
    short_oracle = optimal_causal(short)[0]
    long_oracle = optimal_causal(long)[0]
    oracle = F(3, 7)*short_oracle + F(4, 7)*long_oracle
    require((short_oracle, long_oracle, oracle) == (F(5, 2), F(31, 8), F(23, 7)),
            "revealed-size optimum")
    require(oracle > benchmark == F(605, 196), "minimax benchmark")
    rejects(lambda: require(best == oracle, "size leak"), "size revealed")
    return states


def main():
    lattice = check_lattice()
    histories = check_histories()
    sharp, padded_states, fair_mixed = check_sharpness()
    hidden_states = check_hidden()
    rejections = check_rejections() + 1
    print("PASS exact prescribed-OPT checks, K=2,3")
    print("potential inequalities:", lattice, "on 0..10 in each of a,b,c; initial values through n=129")
    print("history prefixes: %d; local comparison transitions: %d; joint events: %d; size bounds: %d" % histories[:4])
    print("history boxes: 3 labels/4 rows and 4 labels/3 rows, every cap-valid ordered row sequence")
    print("coverage:", histories[4])
    for name, expectation, states in sharp:
        print("sharp %s: expected=%s, causal DP states=%d, skips allowed" % (name, expectation, states))
    print("padded mixed-five: expected=26/7, causal DP states=%d; fair policy expected=%s" % (padded_states, fair_mixed))
    print("hidden size: causal DP optimum=43/14, states=%d, benchmark=605/196, oracle=23/7, excess=3/196, ratio gap=3/812" % hidden_states)
    print("rejection controls:", rejections)
    print("These checks cover the finite instances above.")


if __name__ == "__main__":
    try:
        main()
    except CheckFailure as error:
        raise SystemExit("FAIL " + str(error)) from None
